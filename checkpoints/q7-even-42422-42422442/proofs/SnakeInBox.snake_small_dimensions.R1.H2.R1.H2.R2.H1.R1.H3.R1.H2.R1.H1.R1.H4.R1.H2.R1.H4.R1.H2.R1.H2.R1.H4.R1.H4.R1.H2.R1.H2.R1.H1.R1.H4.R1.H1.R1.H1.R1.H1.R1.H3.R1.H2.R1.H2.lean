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
private def s36781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 9445795905419894161444) (lf 57349)) (node (lf 122606218043535) (lf 1144006674530418712) (lf 122606218043535) (lf 122606218043535)) (node (lf 55531042086981) (lf 9371909858729212428340) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 1130511270421233712) (lf 7852630117) (lf 7852630117))) (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053936882281627786) (lf 7822239228152575868956) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 614411) (lf 1130481580922486792) (lf 614411) (lf 614411)) (node (lf 130307833233580) (lf 1130537662458789992) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11879424137) (lf 11274666019) (lf 11879424137) (lf 11879424137)) (node (lf 31339638579237) (lf 1376302) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653250196) (lf 1130500273023090702) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16510779624) (lf 135249326424076) (lf 16510779624) (lf 16510779624))) (node (node (lf 100615582834835) (lf 963870381587324982) (lf 100615582834835) (lf 100615582834835)) (node (lf 1400987) (lf 1144008871808434220) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 16845766704) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 107763280150566) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1062958370958917688) (lf 1204363)) (node (lf 10773348927599370608674) (lf 98966247473176) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023060679) (lf 7896161326730020814902) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 114359611818040) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325701) (lf 734172511369134104) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915728511141) (lf 139648446742556) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747527) (lf 1130531058946473992) (lf 7449747527) (lf 7449747527)) (node (lf 1990771) (lf 9445408580458776805384) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 139651064332414) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675319574692) (lf 12886278208) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951382) (lf 9932333076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14093889002892771967038) (lf 127552879132686) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 7896026202252887867526) (lf 13423370312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559213) (lf 954863182198259758) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 15973179502) (lf 17114603743) (lf 17114603743)) (node (lf 3522847) (lf 140749300564016) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9445831951809099235396) (lf 9463472261)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 116561118134336) (lf 4899528713) (lf 4899528713)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 10939990040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 1144001175226794014) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 747682759690207244) (lf 15101206729) (lf 15101206729)) (node (lf 16443662549) (lf 1062924286098341896) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516071190675) (lf 13087637548) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 810742494416715820) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549285556453179416) (lf 1044920335634071572) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 17248821441) (lf 127553281785876) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122707067016) (lf 14227767363) (lf 84122707067016) (lf 84122707067016)) (node (lf 8523341855) (lf 116553870311470) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668560) (lf 1130511269615927332) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506477) (lf 135253084520516) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 6641602571436743295004) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 1144030862041055308) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241449) (lf 1130537660177088582) (lf 15638241449) (lf 15638241449))) (node (node (lf 25840603750411) (lf 774706001822973982) (lf 25840603750411) (lf 25840603750411)) (node (lf 167130062790702) (lf 123155906297886) (lf 167130062790702) (lf 167130062790702)) (node (lf 64327135158293) (lf 1130534357749841932) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 8707908112678497615880) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822122132367603810436) (lf 819754099167117364) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516147) (lf 100067101294636) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1130512368188047382) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 1107967979624529942) (lf 3211529) (lf 3211529))) (node (node (lf 10478164980977407000588) (lf 17047249022) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624304816) (lf 7896071253637961613364) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925351) (lf 891803996086911014) (lf 1925351) (lf 1925351)) (node (lf 3211577) (lf 134155988795496) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 1071953475719856176) (lf 286739)) (node (lf 999903581552459918) (lf 774702703892070424) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681079912863791333380) (lf 864791189114060854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1130517867491098672) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188989884648439812) (lf 3416479) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 59926672416811) (lf 7896071240443822080028) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710733) (lf 10402988040) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906668716) (lf 1130534364192292972) (lf 15906668716) (lf 15906668716))) (node (node (lf 96766553849992) (lf 100066833752118) (lf 96766553849992) (lf 96766553849992)) (node (lf 64324987412501) (lf 954862088324022324) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986667591) (lf 1130511268139532302) (lf 7986667591) (lf 7986667591)) (node (lf 2056435) (lf 1062926485121597452) (lf 2056435) (lf 2056435))) (node (node (lf 118208171548823) (lf 1144014369366499382) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 117659287601196) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 13154607172) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 130853024677926) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 1062963868517138488) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 7896026202248525037592) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 123157516910646) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 138004547862584) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490135177) (lf 83565971005464) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577741) (lf 900812295054622750) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862215) (lf 1130537656016338952) (lf 7449862215) (lf 7449862215)) (node (lf 7986896947) (lf 108860778528776) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 107213926809644) (lf 1220629) (lf 1220629)) (node (lf 1098981675319459988) (lf 963880282695057480) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510272597) (lf 1130493676355878932) (lf 6510272597) (lf 6510272597)) (node (lf 9445881521099734106302) (lf 8781388847497343172622) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 13745439023113) (lf 116561319460940) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 105558217064494) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 16509747227) (lf 17114587295) (lf 17114587295)) (node (lf 3260709) (lf 15570108472) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 9445669823322025230406) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 711654506118758428) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 123158187999296) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1130537660042870852) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 1143997876692082712) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049810471) (lf 9371765731446508404766) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704933395) (lf 85221546852364) (lf 5704933395) (lf 5704933395)) (node (lf 16443416757) (lf 7305793433487435923464) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136283283) (lf 98966985670702) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161174) (lf 11543101484) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 1130534358286712852) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 140747421515796) (lf 3195139) (lf 3195139))) (node (node (lf 10268885128) (lf 14362632278) (lf 10268885128) (lf 10268885128)) (node (lf 12819292319) (lf 963886874261880878) (lf 12819292319) (lf 12819292319)) (node (lf 827459) (lf 1062939682415673380) (lf 827459) (lf 827459)) (node (lf 3506479) (lf 129755660517446) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3342701) (lf 4764917767) (lf 4764917767)) (node (lf 128104984289417) (lf 7895981168451274506268) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 17046683724) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1044949473161969744) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080497671) (lf 864777994370547742) (lf 2080497671) (lf 2080497671)) (node (lf 105564995944616) (lf 810742502201393196) (lf 105564995944616) (lf 105564995944616)) (node (lf 64327135043605) (lf 1130538755796418572) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 9445831918823750402056) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309060) (lf 963869282075697204) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564861) (lf 7896071249239915102252) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1130531059885998102) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 9445669796933746163734) (lf 3326217) (lf 3326217))) (node (node (lf 846763051944411276) (lf 85772107743256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441922736) (lf 900818886621462580) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990891) (lf 1044926383417786406) (lf 1990891) (lf 1990891)) (node (lf 3473723) (lf 134156257230956) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 9445615768031868780592) (lf 1138821)) (node (lf 352291) (lf 810731499300438040) (lf 352291) (lf 352291)) (node (lf 1026937276696404162) (lf 105565330604086) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241477) (lf 1130533260654116912) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778631) (lf 3539325) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416805) (lf 963856087936237596) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 792718755695558664) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291503) (lf 1130538762373087342) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114361021612168) (lf 11275624524) (lf 114361021612168) (lf 114361021612168)) (node (lf 64325255864341) (lf 100066833039414) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003799) (lf 1130517865209397262) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711438234930479196) (lf 8781713105571002810380) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 100615985488019) (lf 963875879145463872) (lf 100615985488019) (lf 100615985488019)) (node (lf 532541) (lf 819754091852234798) (lf 532541) (lf 532541)) (node (lf 6510338079) (lf 16845946950) (lf 6510338079) (lf 6510338079)) (node (lf 3473693) (lf 107763951239216) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 7674737355146901635140) (lf 2483101701)) (node (lf 125906229469349) (lf 7896071238244798824472) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 109964048269376) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 138005219033144) (lf 7986798663) (lf 7986798663))) (node (node (lf 1138699) (lf 864780748853870616) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 94568603549726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920488879407054862) (lf 1130481581190922252) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577880275) (lf 130851011411976) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 900814494413422636) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638441930791) (lf 123156577386572) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510272537) (lf 1130500273425743892) (lf 6510272537) (lf 6510272537)) (node (lf 2105473) (lf 8781713106670514438158) (lf 2105473) (lf 2105473))) (node (node (lf 1677910025) (lf 622659) (lf 1677910025) (lf 1677910025)) (node (lf 4362592303) (lf 12885426222) (lf 4362592303) (lf 4362592303)) (node (lf 8657838161) (lf 17181925504) (lf 8657838161) (lf 8657838161)) (node (lf 3211559) (lf 16509747256) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 9445831952908610863174) (lf 13221666949)) (node (lf 1035927981128999074) (lf 92369446092828) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7047094345) (lf 13422395464) (lf 7047094345) (lf 7047094345)) (node (lf 197919140266084) (lf 936857584546742342) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11610988683) (lf 107212853067804) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943850287122169894) (lf 900806791993557022) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 891797947766325260) (lf 14295916691) (lf 14295916691)) (node (lf 65428660084791) (lf 9445615746041636225032) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99516071190661) (lf 5100650531) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 7822230229749414133804) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 738675561106538518) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 114359276273686) (lf 3293443) (lf 3293443))) (node (node (lf 253979) (lf 1144031961552699459) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 1144031961552699438) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1098968479434702884) (lf 942187) (lf 942187)) (node (lf 3244337) (lf 140750776959046) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3195253) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 85767007617052) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560226109437932765320) (lf 139652204838996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 1071971070926241872) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480967) (lf 963857187447791646) (lf 10671480967) (lf 10671480967)) (node (lf 92487031301390908245950482) (lf 11544100908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 1130485979371716622) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 96766418878476) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836387863) (lf 12080144436) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056381) (lf 7822320301741961707564) (lf 2056381) (lf 2056381)) (node (lf 794717) (lf 1130537656955863062) (lf 794717) (lf 794717)) (node (lf 3244301) (lf 114360215797796) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 7822131139562495524888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 109963242962996) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1130533259983028262) (lf 1990819) (lf 1990819)) (node (lf 3375425) (lf 140753461313646) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 9445804919216218685488) (lf 1138823)) (node (lf 1400995) (lf 954846689523777560) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 109963377180726) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 107762541953080) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238059478307651596) (lf 9371900838335818137628) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 1130511267736879112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040935654) (lf 82472499068936) (lf 16040935654) (lf 16040935654))) (node (node (lf 5570207763) (lf 117660831776854) (lf 5570207763) (lf 5570207763)) (node (lf 99517816152213) (lf 900825489865244736) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1130533258372415502) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711431637323710524) (lf 96766553096206) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118209782210711) (lf 1144019866924638272) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 1144013269854748718) (lf 4094009373) (lf 4094009373)) (node (lf 1040479) (lf 16846225512) (lf 1040479) (lf 1040479)) (node (lf 3408159) (lf 129754184122416) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 8707800059272789360708) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 10201169944) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436416071) (lf 12885524544) (lf 5436416071) (lf 5436416071)) (node (lf 16577798375) (lf 1130517868833275972) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 963853888912908312) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 954849988058660894) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223437) (lf 1130485979237498892) (lf 6510223437) (lf 6510223437)) (node (lf 7852679253) (lf 9002749773083725561864) (lf 7852679253) (lf 7852679253))) (node (node (lf 83417800140907063963435012) (lf 107213927055404) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424633159703) (lf 1144030864859971668) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704851481) (lf 891797948303196180) (lf 5704851481) (lf 5704851481)) (node (lf 8657838145) (lf 9932570644) (lf 8657838145) (lf 8657838145))) (node (node (lf 3825410069) (lf 963886881576763476) (lf 3825410069) (lf 3825410069)) (node (lf 4228309023) (lf 963880277192015918) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 1130500274499485732) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326247) (lf 127556503011396) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 954855490448949276) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 9371909869724328706120) (lf 114912455614661) (lf 114912455614661)) (node (lf 197919140249672) (lf 1062958374113345606) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 11611119757) (lf 10940022812) (lf 11611119757) (lf 11611119757)) (node (lf 91277957943849737030778894) (lf 10603823134) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 1130531059214909452) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390102) (lf 9445624753240890982408) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525670533) (lf 376867) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405154423445291032) (lf 7379517379178834346028) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827027) (lf 792718756635082774) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 7305658333195195957270) (lf 3482023) (lf 3482023))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 11806492703664705601592) (lf 7379517383576880857140) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925349) (lf 792724804284579878) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 135253889826896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 3154485291) (lf 7822230220953321111580) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 1062977065811017832) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026924173) (lf 1144003926154002462) (lf 14026924173) (lf 14026924173)) (node (lf 12282388627) (lf 11274911790) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 1130493675953225742) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001705) (lf 114358605185036) (lf 17249001705) (lf 17249001705))) (node (node (lf 47832447049751) (lf 900819985864613942) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 954857684640301100) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 16845668388) (lf 6241820701) (lf 6241820701)) (node (lf 3522835) (lf 134151425392676) (lf 3522835) (lf 3522835))) (node (node (lf 10551960982613777399830) (lf 900812294651969560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 12080218164) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1130538757541249062) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 1153011673150717988) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 1062940778772758566) (lf 155653)) (node (lf 855771350710796430) (lf 774702701878804504) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 46734412128261) (lf 123157382692916) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 891809493645049904) (lf 7315693637) (lf 7315693637))) (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 7896026204447548293148) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 698139315229851656) (lf 15772246155) (lf 15772246155)) (node (lf 130307833233580) (lf 1108013062084804712) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14026907785) (lf 11275624494) (lf 14026907785) (lf 14026907785)) (node (lf 31339638579221) (lf 139649252048942) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 85221681070094) (lf 1761367) (lf 1761367)) (node (lf 17181884648) (lf 140746884644876) (lf 17181884648) (lf 17181884648))) (node (node (lf 118207768879251) (lf 12215148598) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 7896161321232462676012) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 458779) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 108862791794726) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3162451) (lf 1071965570347876408) (lf 1335435)) (node (lf 10773348923200854310916) (lf 9371756720948718764056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497927) (lf 116560447045686) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 138002668585016) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370117) (lf 711652308504789016) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390243469) (lf 92369580310558) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436399631) (lf 1062934733338279944) (lf 5436399631) (lf 5436399631)) (node (lf 7986913395) (lf 96766150443016) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 94561087356963) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574676) (lf 1144019869743693888) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108003719927611542) (lf 10403086356) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884494345342271550) (lf 129751902421006) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7896026205551489900678) (lf 1144024264971190339) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559197) (lf 963870381587218478) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 16846274670) (lf 15101321375) (lf 15101321375)) (node (lf 3178789) (lf 13153894456) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8560226107782356140102) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 123155503644696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259986953) (lf 9371900858127027437632) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1071964473856475204) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 10201096216) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 8264952079822667284510) (lf 61026184060967) (lf 61026184060967)) (node (lf 15034097864) (lf 1130494775330652172) (lf 15034097864) (lf 15034097864)) (node (lf 16443662517) (lf 1071931485487300616) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108257235091) (lf 1144008871808360492) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 819749693805674540) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054145536024) (lf 1130531059751780372) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 141304291655872) (lf 129752305074196) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 84122707067016) (lf 14228676692) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575607) (lf 123151745384494) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652176) (lf 891802896575283236) (lf 140752589652176) (lf 140752589652176)) (node (lf 3522861) (lf 140750642741316) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 97318121808009) (lf 6715389547731715719196) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 14362001484) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 1107994370387132486) (lf 15638012073) (lf 15638012073))) (node (node (lf 2080497675) (lf 878296495940796446) (lf 2080497675) (lf 2080497675)) (node (lf 11879686313) (lf 9371954882630858309662) (lf 11879686313) (lf 11879686313)) (node (lf 7852433477) (lf 1098963530625744908) (lf 7852433477) (lf 7852433477)) (node (lf 17114783975) (lf 9445777875628221857800) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230220957885309074) (lf 864790095440904244) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516139) (lf 9371765739143089799212) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 936833944711200790) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 9445615753738217619478) (lf 3227913) (lf 3227913))) (node (node (lf 10478164998020038606868) (lf 6346382606463792283672) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231151792) (lf 8265006135112823734324) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990887) (lf 1130512369261789222) (lf 1990887) (lf 1990887)) (node (lf 3277113) (lf 135255500439656) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 1153018270220484656) (lf 548883)) (node (lf 8191210140077751713934) (lf 7895981166252251250712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1044931880975925296) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205143286557491204) (lf 3441021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 105563585773596) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 16845438984) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 114358739894408) (lf 105564391891008) (lf 114358739894408) (lf 114358739894408)) (node (lf 33538930286629) (lf 1008905283852566580) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839052823) (lf 891797947900542990) (lf 5839052823) (lf 5839052823)) (node (lf 2056427) (lf 1071933684510556172) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834823) (lf 900825483422752832) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575925) (lf 9371909854331165917228) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 16845930564) (lf 6510338135) (lf 6510338135)) (node (lf 3375389) (lf 135251071254566) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1071971067906097208) (lf 1089541)) (node (lf 95119098552453) (lf 100065759117336) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466154191170060422) (lf 139650191573046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 130852286480440) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490266249) (lf 810737553325326360) (lf 13490266249) (lf 13490266249)) (node (lf 130303739076749) (lf 11275583518) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449665551) (lf 1130538755527983112) (lf 7449665551) (lf 7449665551)) (node (lf 16577896691) (lf 114358336749576) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 810742501865848876) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 13423149128) (lf 1499191) (lf 1499191)) (node (lf 5839167561) (lf 747682760227078164) (lf 5839167561) (lf 5839167561)) (node (lf 9445881521099733975230) (lf 9445615749340171108366) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31337759301653) (lf 117653516156995) (lf 31337759301653) (lf 31337759301653)) (node (lf 864795044384964764) (lf 954868679756480558) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843297) (lf 16510050422) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 15838576696) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 8707908146763358076998) (lf 11074117765)) (node (lf 100616656707719) (lf 7379409283991684235292) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047028805) (lf 9371954901322555981888) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266164902) (lf 1130538759554515012) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797112474035109892) (lf 92369916755996) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 34637770711055) (lf 864777994974527518) (lf 34637770711055) (lf 34637770711055)) (node (lf 102158438002440724053245970) (lf 137998104985612) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 134705544077493) (lf 7674728314962298044424) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86321931657349) (lf 100066497314862) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986125593821334) (lf 1144008871808188460) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 1130537656821645332) (lf 761883) (lf 761883)) (node (lf 3219847) (lf 96767089967126) (lf 3219847) (lf 3219847))) (node (node (lf 10268868744) (lf 14362001475) (lf 10268868744) (lf 10268868744)) (node (lf 17114325175) (lf 14227767342) (lf 17114325175) (lf 17114325175)) (node (lf 827427) (lf 1130533259848810532) (lf 827427) (lf 827427)) (node (lf 3522863) (lf 130855172161606) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 792726454291169416) (lf 94568469331996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035209) (lf 117661971955796) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1130531063778312272) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154370575) (lf 900806791725080606) (lf 3154370575) (lf 3154370575)) (node (lf 1466419) (lf 900814494748966956) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 1153006726154289164) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 78074720927756) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1008905283517022260) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 8265006130714777223212) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1130533258909286422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457291) (lf 96768029491236) (lf 3457291) (lf 3457291))) (node (node (lf 990878240020267148) (lf 9371648634557661675544) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441906352) (lf 7822320306140008218676) (lf 140750441906352) (lf 140750441906352)) (node (lf 1925315) (lf 1130531060959739942) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 135255768875116) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 8707755012281399296048) (lf 1204357)) (node (lf 417827) (lf 819738698689396760) (lf 417827) (lf 417827)) (node (lf 954873085387358340) (lf 9371810780636921724982) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241445) (lf 1071953478740197424) (lf 15638241445) (lf 15638241445))) (node (node (lf 11342520455) (lf 3359103) (lf 11342520455) (lf 11342520455)) (node (lf 59926672416781) (lf 10469605404) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 1130500272620437512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735087) (lf 1153059509289091182) (lf 8523735087) (lf 8523735087))) (node (node (lf 114361021595784) (lf 13087604812) (lf 114361021595784) (lf 114361021595784)) (node (lf 64324987297813) (lf 954863187835650102) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1044920335231418382) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711438234930479164) (lf 9445408583757311688718) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 118208171532435) (lf 12886237248) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 98961147199534) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 13959913552) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 108863462883376) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 8707755023276515573828) (lf 4630585349)) (node (lf 99517413499013) (lf 105563317338136) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528773) (lf 954868679756578880) (lf 4899528773) (lf 4899528773)) (node (lf 7986798631) (lf 891820488761327684) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 864774695835664408) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 810734797835321374) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879004368910) (lf 698139315498287116) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16577880243) (lf 135249057988616) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 900814488306475052) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 1376332) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839069209) (lf 137998641856532) (lf 5839069209) (lf 5839069209)) (node (lf 8658083937) (lf 82473304375316) (lf 8658083937) (lf 8658083937))) (node (node (lf 3825410071) (lf 1597516) (lf 3825410071) (lf 3825410071)) (node (lf 4362592287) (lf 1144019866924613678) (lf 4362592287) (lf 4362592287)) (node (lf 12987084341976450695248) (lf 747687708499165220) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3227943) (lf 17180917816) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3260771) (lf 8781695128555888640080) (lf 13221798021)) (node (lf 1035920284480454790) (lf 819747501627588636) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416009) (lf 116561655005256) (lf 5436416009) (lf 5436416009)) (node (lf 1621353597059760200) (lf 1130517868967493702) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293049483) (lf 819744752848519196) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957880799342247591950) (lf 7822320294045380313118) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309215443) (lf 1130512367516958732) (lf 16309215443) (lf 16309215443)) (node (lf 69826975162455) (lf 7674737322161552801800) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117108257235077) (lf 10939367470) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813337) (lf 8264952087519248678956) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 1130493676490096662) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 129752439291926) (lf 3326211) (lf 3326211))) (node (node (lf 221203) (lf 15033172003) (lf 221203) (lf 221203)) (node (lf 70922862534705) (lf 15033172014) (lf 70922862534705) (lf 70922862534705)) (node (lf 942147) (lf 1130537657895387172) (lf 942147) (lf 942147)) (node (lf 3195187) (lf 127557308317776) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 13355786375) (lf 13355786375)) (node (lf 1044931881915957384) (lf 963856087935991836) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1044945627757707400) (lf 123159664394326) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 1130534362313244752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86871016292486) (lf 10940039198) (lf 86871016292486) (lf 86871016292486)) (node (lf 12282405043) (lf 100066832859182) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 10403037198) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372058511608756486326) (lf 9395699724) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447000599) (lf 1144013269854871604) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564851) (lf 7896107278036934131756) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 1107970730551590934) (lf 6510321693) (lf 6510321693)) (node (lf 3326221) (lf 127554355527716) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 7895918115857467949080) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 9371846808334429126708) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 1071947981182058534) (lf 1597603) (lf 1597603)) (node (lf 3408193) (lf 135256305746036) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1062957271447273528) (lf 1204359)) (node (lf 1466531) (lf 963853888912736280) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 9371846809433940754486) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 138001863180344) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778629) (lf 3473791) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238057828838834188) (lf 117658213859356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 1130512367248523272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17047609578) (lf 6124994647185017716744) (lf 17047609578) (lf 17047609578))) (node (node (lf 82814444134824463330082835) (lf 1376419) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 954868685393788992) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 1071941932995690510) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 107761669537806) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 109964249628744) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499757) (lf 864791188308672558) (lf 499757) (lf 499757)) (node (lf 778271) (lf 15838961772) (lf 778271) (lf 778271)) (node (lf 3440927) (lf 130853695766576) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 8781587035567761784900) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 1143997876692156440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 1144019866924712000) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1044942876092203076) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 963877532842246168) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 963857187447619614) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510223433) (lf 10403020812) (lf 6510223433) (lf 6510223433)) (node (lf 7852564565) (lf 9445471630853560107016) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980732527781374738436) (lf 1008900885470511148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93694038668630720082395158) (lf 14362673238) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510157849) (lf 1130512368053829652) (lf 6510157849) (lf 6510157849)) (node (lf 17249067233) (lf 107762072190996) (lf 17249067233) (lf 17249067233))) (node (node (lf 3825410057) (lf 1008922877850550356) (lf 3825410057) (lf 3825410057)) (node (lf 8523341879) (lf 1008916274136809518) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 90170355810340) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375405) (lf 129755526299716) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3228009) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402149) (lf 963862689703706652) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 123158724870216) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 1130533262130511942) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293049477) (lf 10469531676) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 116558836432926) (lf 1450033) (lf 1450033)) (node (lf 5704933445) (lf 1062934733606715404) (lf 5704933445) (lf 5704933445)) (node (lf 13798700558169410289718) (lf 8560226073697495678984) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117110136348821) (lf 1335342) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937314840) (lf 819749695282135084) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827019) (lf 137998776074262) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 9445525681745670045718) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 1144037461594194016) (lf 1269907) (lf 1269907)) (node (lf 11806492703664705601584) (lf 8264961099116549947444) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1990885) (lf 137999849816102) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 140751448047696) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3277175) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 7896017197248293535772) (lf 11611234443) (lf 11611234443)) (node (lf 630859) (lf 138004682096667) (lf 630859) (lf 630859)) (node (lf 7315497005) (lf 1130533264412213352) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879440521) (lf 1144001175226966046) (lf 11879440521) (lf 11879440521)) (node (lf 16308953267) (lf 116559507521582) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364884) (lf 747682759824424974) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248985321) (lf 127552744914956) (lf 17248985321) (lf 17248985321))) (node (node (lf 84022336846697872777953286) (lf 900827140072210486) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466539) (lf 963864884029259820) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 11141341222) (lf 761933) (lf 761933)) (node (lf 3178773) (lf 135250937036836) (lf 3178773) (lf 3178773))) (node (node (lf 10551960982613777399822) (lf 92369177903128) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 1144013269854945332) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 96767425577008) (lf 7852597349) (lf 7852597349)) (node (lf 3195205) (lf 9445615761434799013924) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 8560172046994641551398) (lf 548869)) (node (lf 999886538786652302) (lf 6715389545532692463640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115943860034904130) (lf 139650057355316) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 1130512369932877872) (lf 7315693605) (lf 7315693605))) (node (node (lf 1188963496369373188) (lf 3375485) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941055131685) (lf 100066027552796) (lf 26941055131685) (lf 26941055131685)) (node (lf 128656485138570) (lf 1130484879457419272) (lf 128656485138570) (lf 128656485138570)) (node (lf 15906717868) (lf 1130538761970434152) (lf 15906717868) (lf 15906717868))) (node (node (lf 14027202701) (lf 13087604782) (lf 14027202701) (lf 14027202701)) (node (lf 29140480991253) (lf 819754099502661684) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151175) (lf 137998239203342) (lf 5839151175) (lf 5839151175)) (node (lf 17181868264) (lf 7305649320498383061004) (lf 17181868264) (lf 17181868264))) (node (node (lf 87421443301511) (lf 12214362166) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056347) (lf 116559775957036) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 2056248) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 114360350015526) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3293523) (lf 1098987168514752568) (lf 1335443)) (node (lf 10773348927598900822020) (lf 819738700165857304) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575462789314) (lf 9371900852629469298742) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986815079) (lf 138004279394360) (lf 7986815079) (lf 7986815079))) (node (node (lf 110512261111941) (lf 92369916723224) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577765) (lf 819747501761806366) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747471) (lf 1130533257969762312) (lf 7449747471) (lf 7449747471)) (node (lf 7852679251) (lf 9127264264) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 94568939110444) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 109962437689416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553853078) (lf 16845537300) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358953199) (lf 130851414065166) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7896026205551422750854) (lf 1144024269602144328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 12214255662) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 16375513115) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 13288128568) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 8707800060372300988486) (lf 11074084997)) (node (lf 10847144912193109418018) (lf 139648178307096) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436416069) (lf 117660629778496) (lf 5436416069) (lf 5436416069)) (node (lf 16577781959) (lf 1130534361507938372) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932939) (lf 13087473688) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060943) (lf 98966650126366) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728595) (lf 792718755963994124) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 1098953083654176776) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339626131) (lf 1144021519279570988) (lf 99516339626131) (lf 99516339626131)) (node (lf 855784546461073558) (lf 94563100639276) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549291054011318296) (lf 1130533258775068692) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3162371) (lf 134150351650836) (lf 3162371) (lf 3162371))) (node (node (lf 10268885140) (lf 1144030864524427348) (lf 10268885140) (lf 10268885140)) (node (lf 12953575583) (lf 622638) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1130512369127571492) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 114362497499206) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289445) (lf 774704902915325980) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035269) (lf 1144031961552699468) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 1130538759688732742) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3154239499) (lf 86865915265054) (lf 3154239499) (lf 3154239499)) (node (lf 12953460909) (lf 139648580960286) (lf 12953460909) (lf 12953460909)) (node (lf 5704818709) (lf 1130537656284774412) (lf 5704818709) (lf 5704818709)) (node (lf 17114783959) (lf 8781713103371979554824) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230218758660702340) (lf 900818892459933748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417835) (lf 7379562415175108132908) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1130517865746268182) (lf 1728667) (lf 1728667)) (node (lf 3260681) (lf 8707754997987748134934) (lf 3260681) (lf 3260681))) (node (node (lf 10478164998020038606860) (lf 702645107840745496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441922748) (lf 105565196386356) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 936839992360697894) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 140753058660456) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 8560172052492199690288) (lf 77978150488493595035746308)) (node (lf 303139) (lf 94568200896536) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 7896071254737473241142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1130531061630828592) (lf 15906709733) (lf 15906709733))) (node (node (lf 1188989885655097350) (lf 3473789) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 59926403964941) (lf 9371810766343270563868) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 1130493675550572552) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735147) (lf 1153051255569743899) (lf 8523735147) (lf 8523735147))) (node (node (lf 936845489046913160) (lf 109962438402120) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 31339638464533) (lf 12080971828) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667543) (lf 1130512367651176462) (lf 7986667543) (lf 7986667543)) (node (lf 8658002029) (lf 8707754992490189996044) (lf 8658002029) (lf 8658002029))) (node (node (lf 118207768879239) (lf 900827140743299136) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 13288128539) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 140748629475366) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3178841) (lf 1062977062656868408) (lf 872488965)) (node (lf 125905692598437) (lf 9371765728147973521432) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 900825483691229248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 138004682096696) (lf 7449927751) (lf 7449927751))) (node (node (lf 110512261243017) (lf 819744752580083736) (lf 110512261243017) (lf 110512261243017)) (node (lf 6936768500368374268044) (lf 1144006674933071902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920488879407054918) (lf 1153059502443986952) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662547) (lf 127552476479496) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190509587) (lf 810742495423397932) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796967) (lf 1144024267790205000) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167513) (lf 1130494775867523092) (lf 5839167513) (lf 5839167513)) (node (lf 9445881521099197104318) (lf 8707754993589701623822) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1677910037) (lf 117660831105100) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 963875879145439278) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 16846340214) (lf 6510338129) (lf 6510338129)) (node (lf 3326245) (lf 15972810808) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 8781695123058330501190) (lf 13221601413)) (node (lf 127005875314855) (lf 8264852999531353325596) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899512329) (lf 139650862661696) (lf 4899512329) (lf 4899512329)) (node (lf 1908841) (lf 1153029267149291588) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 774708756574732316) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 7896071241543333707806) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 882790748511567884) (lf 14430150867) (lf 14430150867)) (node (lf 1103514964915290292) (lf 8560172030501967134728) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339658901) (lf 109962102112302) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220062870) (lf 7379508371979579588652) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765570287955020955674) (lf 1130538756333289492) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3260675) (lf 10066788374) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 1144030862041055278) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 1071946881670430756) (lf 942183) (lf 942183)) (node (lf 3178801) (lf 134153707094086) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 1044931881915957412) (lf 810733698323693596) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044949476249747652) (lf 9371909876321398472788) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 1062963871671484496) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961448981879698046982) (lf 86866519416862) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3691421747) (lf 94569274900524) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 698139315632504846) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 8707502790911056789516) (lf 16577650871) (lf 16577650871))) (node (node (lf 17044108140563) (lf 12080021539) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548459) (lf 105564659515436) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1071941933532561430) (lf 1810525) (lf 1810525)) (node (lf 3522827) (lf 11006312484) (lf 3522827) (lf 3522827))) (node (node (lf 990895282651873428) (lf 711652307095502872) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 7896107282434980642868) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1062940778772611099) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 140753327095916) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 8781541988576371720240) (lf 1335429)) (node (lf 1351843) (lf 864774695634190360) (lf 1351843) (lf 1351843)) (node (lf 1026930679425286276) (lf 7896107283534492270646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 1130534360165761072) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004103) (lf 3383707) (lf 13490004103) (lf 13490004103)) (node (lf 59926403915789) (lf 1144000075715411996) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 137997836550152) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017663206) (lf 1130538762775740532) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1204243) (lf 116559508168788) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 963870387090407478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038389123694614) (lf 1130531059349127182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711438234930348092) (lf 90169483231246) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 100615985488007) (lf 12885450816) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 1008905279020367918) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 16846028880) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 114361021104176) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 9445624786226239815748) (lf 1409392645)) (node (lf 125906229502117) (lf 109961363914776) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 963875879145537600) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1130512371275055172) (lf 6912794663) (lf 6912794663))) (node (node (lf 80396297311661228071944203) (lf 83567984533528) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707709974640019669132) (lf 900806791724908574) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1130484879725854732) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 140746616209416) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 900827139401121836) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 139649252048972) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510256201) (lf 882790749048438804) (lf 6510256201) (lf 6510256201)) (node (lf 8658083905) (lf 90169885884436) (lf 8658083905) (lf 8658083905))) (node (node (lf 31337759285257) (lf 139646433067075) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523358271) (lf 109956263641134) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490641) (lf 1130494776941264932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 108864805060676) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 8781713142954398154832) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 864783497901375516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 9371900862525073948744) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760200) (lf 1044943975603830854) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10537246853) (lf 954852741669879836) (lf 10537246853) (lf 10537246853)) (node (lf 91277957943850287122169870) (lf 109961766567966) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 936833944040112140) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162423) (lf 8560181037701221892104) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 117110136316053) (lf 5100822574) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558553) (lf 98967589650476) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 747682760361295894) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 130851950936086) (lf 3350935) (lf 3350935))) (node (node (lf 221195) (lf 15033720928) (lf 221195) (lf 221195)) (node (lf 11806208975238779568176) (lf 1144037459110920238) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 1130538757407031332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 129756331606096) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3162487) (lf 10134610055) (lf 10134610055)) (node (lf 1044931881915941000) (lf 10469359644) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1044949476249747592) (lf 9371954913417183887446) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 1130537660848177232) (lf 1941613) (lf 1941613))) (node (node (lf 9597722761) (lf 10603749406) (lf 9597722761) (lf 9597722761)) (node (lf 12148170899) (lf 105564391079982) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 16845488142) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001717) (lf 107761535320076) (lf 17249001717) (lf 17249001717))) (node (node (lf 30238650327059) (lf 864791194952532022) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564843) (lf 8265042159511796252716) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1130538756467507222) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 129753378816036) (lf 3162383) (lf 3162383))) (node (node (lf 10551816850382935736334) (lf 86871619387416) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1614019) (lf 954862082686812212) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1130534359494672422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 140753998184566) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1098986069003108408) (lf 1335431)) (node (lf 1351717) (lf 10200924184) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 963870381587398710) (lf 5839069255) (lf 5839069255)) (node (lf 16443547813) (lf 108862053597240) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520453) (lf 3506559) (lf 11342520453) (lf 11342520453)) (node (lf 97318390292645) (lf 9371909845535072895004) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 936833943771676680) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17047609574) (lf 7305586267904576503816) (lf 17047609574) (lf 17047609574))) (node (node (lf 10134659219) (lf 1597608) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 963875884648546368) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 1130534357884059662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14093889002893308969054) (lf 108861181181966) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 7895918115861830975622) (lf 963880284506996808) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499741) (lf 900819985864507438) (lf 499741) (lf 499741)) (node (lf 8523603999) (lf 16846258284) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 134152230699056) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 9445669822222513602628) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 116558433779736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 7896161332227578953792) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1130531062973005892) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 1008895936929988632) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060971) (lf 1008893184392413214) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750395977) (lf 738675560435449868) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852433461) (lf 7305658325498614562824) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 11544059948) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 15033761888) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054145634376) (lf 936833944576983060) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17249067201) (lf 108861583835156) (lf 17249067201) (lf 17249067201))) (node (node (lf 10330428896601853558792) (lf 14227767331) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228243487) (lf 13422362670) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 137999715598372) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391789) (lf 130855037943876) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3260777) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824393) (lf 11275567132) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 139651399532616) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257833) (lf 1071965573368102982) (lf 15638257833) (lf 15638257833))) (node (node (lf 774704907278172292) (lf 13087506460) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622125) (lf 117658348077086) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852433491) (lf 1130533258238197772) (lf 7852433491) (lf 7852433491)) (node (lf 17114783987) (lf 8707800026287440527368) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136283269) (lf 548910) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 7822239236948668891180) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 1130511268676403222) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 891795194289520662) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 17046986878) (lf 1269899) (lf 1269899)) (node (lf 11806492703664705568816) (lf 100067638165556) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876163) (lf 882796796832153638) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 129757942218856) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3342711) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 98966515908636) (lf 15772000427) (lf 15772000427)) (node (lf 5167996939) (lf 698134917183275016) (lf 5167996939) (lf 5167996939)) (node (lf 13429720636300764741676) (lf 1071984265065775208) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14026924169) (lf 94569275613228) (lf 14026924169) (lf 14026924169)) (node (lf 8929043885775664726162) (lf 117659019165742) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 1130494775464869902) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753999134952) (lf 129751768203276) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 84023517546404981246148614) (lf 100060658950198) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 1008900880974053420) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 16845684774) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 140748495257636) (lf 3195157) (lf 3195157))) (node (node (lf 86441664369572064459407374) (lf 963862689435271192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 116560312827956) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 138000520904752) (lf 7047258181) (lf 7047258181)) (node (lf 3227973) (lf 8707755005684329529380) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 9445615762534310641702) (lf 155655)) (node (lf 999903581552459926) (lf 7084324427007554584600) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926090784102505085681668) (lf 7379562420672666271798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 936845489918836784) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205143286557491204) (lf 3391869) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131661) (lf 9371765730346996776988) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1130485978969063432) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307833233580) (lf 1071986464089030764) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14027202697) (lf 98967322124340) (lf 14027202697) (lf 14027202697)) (node (lf 64324987412517) (lf 900818892795478068) (lf 64324987412517) (lf 64324987412517)) (node (lf 6376054855) (lf 882790748645785614) (lf 6376054855) (lf 6376054855)) (node (lf 2089211) (lf 7305703363693911605260) (lf 2089211) (lf 2089211))) (node (node (lf 100615985504407) (lf 13087719478) (lf 100615985504407) (lf 100615985504407)) (node (lf 9224227824150015983770) (lf 9371900847131911159852) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123160135106716) (lf 13153894427) (lf 123160135106716) (lf 123160135106716)) (node (lf 3408153) (lf 129753513033766) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3342675) (lf 1153030364848504888) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 7822239225953552613400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963880284776317062) (lf 117659958689846) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 129749620293659) (lf 7047274567) (lf 7047274567))) (node (node (lf 11342651529) (lf 774708756306296856) (lf 11342651529) (lf 11342651529)) (node (lf 130304812916909) (lf 864783498035593246) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449698319) (lf 1130534357481406472) (lf 7449698319) (lf 7449698319)) (node (lf 7986896979) (lf 107761266884616) (lf 7986896979) (lf 7986896979))) (node (node (lf 7748434236364146507923) (lf 94562496659500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 954873083440300104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 738675560972320788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106334) (lf 135249460641806) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1253401) (lf 116553870311491) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 1144014369366392878) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 16846323828) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 13959299128) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 8781587036667273412678) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 756691609286066204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 9371909865326282195008) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1098986071620747332) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217674757) (lf 1144003925751349272) (lf 42334217674757) (lf 42334217674757)) (node (lf 25841409253391) (lf 100066161770526) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 1152996279987929096) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525670547) (lf 98959536537635) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161190) (lf 963864884029014060) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778333) (lf 1071941933398343700) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 135249863294996) (lf 3187075) (lf 3187075))) (node (node (lf 84122707067016) (lf 1008923977362178134) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114341567) (lf 139646433067054) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 1044925283906158628) (lf 942181) (lf 942181)) (node (lf 3457327) (lf 127556637229126) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (node (lf 128104447385737) (lf 7822194192156302082076) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 15033172044) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1153059506604736582) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750407) (lf 810734798842003486) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953460905) (lf 94569274654764) (lf 12953460905) (lf 12953460905)) (node (lf 7852433429) (lf 1107970729880502284) (lf 7852433429) (lf 7852433429)) (node (lf 17114783927) (lf 9003074032256896827400) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230220957683957892) (lf 900818886352986164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455200006170) (lf 7822284272944942678060) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 1044920335768289302) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 9445624760937472376854) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 702645109854011416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231151792) (lf 9371810779537410097204) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 1130517866820010022) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 130857722298476) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 8781532981377116962864) (lf 1106053)) (node (lf 319523) (lf 9371720692151699734552) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 8265006136212335362102) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1062946279485440048) (lf 16443580645) (lf 16443580645))) (node (node (lf 1188989885655097348) (lf 3506557) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 26941055082509) (lf 109961632350236) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 1130494775062216712) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735143) (lf 1130537662861443182) (lf 8523735143) (lf 8523735143))) (node (node (lf 114361021612172) (lf 109964250382408) (lf 114361021612172) (lf 114361021612172)) (node (lf 64325255864357) (lf 900819992307105846) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 936833944174329870) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852630109) (lf 8707800028486463782924) (lf 7852630109) (lf 7852630109))) (node (node (lf 118209782161559) (lf 954868679756505152) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575901) (lf 139649520484396) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 13288824902) (lf 8523620447) (lf 8523620447)) (node (lf 3440925) (lf 11811618864) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 1153051255569743928) (lf 1409359877)) (node (lf 99517145063557) (lf 864774696439644184) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 8265042170506912530496) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 138005084799032) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793297612932) (lf 819738699561877528) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709976289488486564) (lf 774706000413687838) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322848423588385046542) (lf 698136016963354636) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662515) (lf 129751499767816) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496389) (lf 864785690951942188) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772796951) (lf 116559507521612) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510272585) (lf 792718756500865044) (lf 6510272585) (lf 6510272585)) (node (lf 9408965512754617893054) (lf 9445624756539425865742) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31337759301641) (lf 1335372) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592311) (lf 1008911876090232878) (lf 4362592311) (lf 4362592311)) (node (lf 8657838175) (lf 17180917787) (lf 8657838175) (lf 8657838175)) (node (lf 3162407) (lf 16375513144) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 8781713137456840015942) (lf 11074183301)) (node (lf 819747502366670982) (lf 86871887822876) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259970569) (lf 954873077803089992) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 1153059506470518852) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10537246859) (lf 89620667023388) (lf 10537246859) (lf 10537246859)) (node (lf 91276186993368266130636814) (lf 105563719991326) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309199059) (lf 1130511268005314572) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 8707745983091911983112) (lf 2023543) (lf 2023543))) (node (node (lf 117108525703317) (lf 109964249595950) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 810742496027377708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 16845553686) (lf 1827037) (lf 1827037)) (node (lf 3285391) (lf 108861718052886) (lf 3285391) (lf 3285391))) (node (node (lf 237595) (lf 1144031964036055126) (lf 237595) (lf 237595)) (node (lf 1144019871287656606) (lf 14362001454) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 843843) (lf 1130534359360454692) (lf 843843) (lf 843843)) (node (lf 3211569) (lf 135253218738246) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 819740897712652316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 936859236700815496) (lf 123159530176596) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 1130533262801600592) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480971) (lf 954852741804097566) (lf 10671480971) (lf 10671480971)) (node (lf 3691405331) (lf 954857690277511212) (lf 3691405331) (lf 3691405331)) (node (lf 117112149942421) (lf 698140415144149006) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310421687) (lf 90169349013516) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30238650343447) (lf 12080930868) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548443) (lf 900814488574951468) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 1130534358420930582) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 108862657576996) (lf 3195149) (lf 3195149))) (node (node (lf 990895282651873420) (lf 6641539518842936737816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 8265042163909842763828) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1062940781927301158) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 135255903092846) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 9445624775231123537968) (lf 1597573)) (node (lf 1368227) (lf 83567984361496) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 8265042165009354391606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1130537658700693552) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325703) (lf 3408255) (lf 92919001325703) (lf 92919001325703)) (node (lf 90673421238059478307651620) (lf 116558702215196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827885064449117683724) (lf 882790748243132424) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139654017663206) (lf 81372987424776) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1543675923) (lf 116561320149076) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 12215189558) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 1062934733740933134) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711438234393477180) (lf 91268994875406) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 118208171532423) (lf 13087801408) (lf 118208171532423) (lf 118208171532423)) (node (lf 499765) (lf 12080021550) (lf 499765) (lf 499765)) (node (lf 6376054815) (lf 15570526312) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 127555160834096) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 8560226106682844512324) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 9371846792941266337816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 1008911876090331200) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 936856485035114564) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 954852741401444376) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 86866519244830) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 698140415009931276) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 8707601867903835865096) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 94568939356204) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 14228455508) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510256153) (lf 1130511268542185492) (lf 6510256153) (lf 6510256153)) (node (lf 70927023611969) (lf 96766955749396) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1677893641) (lf 139651063988300) (lf 1677893641) (lf 1677893641)) (node (lf 4228309039) (lf 954873077803057198) (lf 4228309039) (lf 4228309039)) (node (lf 141302345474257) (lf 792723704772952100) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309863) (lf 114362363281476) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3178857) (lf 9445831958406169002064) (lf 1105927)) (node (lf 1035927981061849222) (lf 92369446338588) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028745) (lf 117661166649416) (lf 7047028745) (lf 7047028745)) (node (lf 197919140266056) (lf 1130531063107223622) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 11610988677) (lf 963877533110681628) (lf 11610988677) (lf 11610988677)) (node (lf 91277957943850287122137102) (lf 9371846796239801221150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929188018558074372242) (lf 1044920335097200652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 8707754990291166740488) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626117) (lf 13086851118) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 9371756731943835041836) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 1130494776001740822) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 135249997512726) (lf 3449251) (lf 3449251))) (node (node (lf 1286299) (lf 15033172035) (lf 1286299) (lf 1286299)) (node (lf 96718788228421268288241712) (lf 17046683694) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 1153011674963247140) (lf 1892581) (lf 1892581)) (node (lf 3522869) (lf 130855843250256) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208351879) (lf 3211639) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 1144000075715166236) (lf 1400875) (lf 1400875)) (node (lf 1044949476249731208) (lf 139652339056726) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742797) (lf 1130538760359821392) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879440525) (lf 13087522846) (lf 11879440525) (lf 11879440525)) (node (lf 16308936883) (lf 109962437656622) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364932) (lf 738675560569667598) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896681) (lf 108861046964236) (lf 16577896681) (lf 16577896681))) (node (node (lf 30238650327047) (lf 900819991971561526) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564827) (lf 109962706092076) (lf 1564827) (lf 1564827)) (node (lf 761941) (lf 11007123492) (lf 761941) (lf 761941)) (node (lf 3211535) (lf 130852890460196) (lf 3211535) (lf 3211535))) (node (node (lf 10551960965571011592206) (lf 9371657641756916432920) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 1008905279020564532) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1130537658029604902) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 7305703376888051138596) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 1153029265336860728) (lf 1597575)) (node (lf 10773132750418740527108) (lf 1143997876691910680) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821732469624815622) (lf 12214435894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 138001997414456) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004101) (lf 3539327) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577771) (lf 123155772080156) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436432455) (lf 1130517864806744072) (lf 5436432455) (lf 5436432455)) (node (lf 139654017663206) (lf 8707538817509052563464) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12013707411) (lf 139649252352126) (lf 12013707411) (lf 12013707411)) (node (lf 846776247694688404) (lf 1008911880922333248) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917328870719638) (lf 1130538755930636302) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093889002893308837950) (lf 114358739402766) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 7896026205551489900690) (lf 13422362691) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559221) (lf 100060658843694) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 15972810779) (lf 15101321431) (lf 15101321431)) (node (lf 3490079) (lf 135251742343216) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 8781695121958818873412) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 9371900836136794882072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 8265096213702441074752) (lf 7047028807) (lf 7047028807)) (node (lf 16577847527) (lf 1062957274601717828) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 1008913529116033048) (lf 13624500363) (lf 13624500363)) (node (lf 34637904994343) (lf 10603577374) (lf 34637904994343) (lf 34637904994343)) (node (lf 1513262256791060552) (lf 1130493675819008012) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13724904574675183108148) (lf 8707610875103090622472) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321931657363) (lf 11543273516) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 17047027838) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054145634328) (lf 1130517865612050452) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304358772929) (lf 114359142055956) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 84122774184073) (lf 14228414548) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341871) (lf 1144024264971190318) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942032) (lf 882795697320525860) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457325) (lf 134153572876356) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289447) (lf 774704900902060060) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035271) (lf 14227767372) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 1130534361642156102) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 1144021518205829148) (lf 1171471) (lf 1171471)) (node (lf 167129056133164) (lf 9371909846634584522782) (lf 167129056133164) (lf 167129056133164)) (node (lf 5704933397) (lf 1071941932861472780) (lf 5704933397) (lf 5704933397)) (node (lf 16577880279) (lf 9445669789237164769288) (lf 16577880279) (lf 16577880279))) (node (node (lf 6641530511650192507012) (lf 1597486) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499739) (lf 7896026213243641315372) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 891797948437413910) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 1062931982679736342) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (node (lf 11806492703664571351088) (lf 9371765743541136310324) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1876131) (lf 1130511269750145062) (lf 1876131) (lf 1876131)) (node (lf 3178809) (lf 130857453863016) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 15771984011) (lf 819740899189112860) (lf 15771984011) (lf 15771984011)) (node (lf 876619) (lf 1130480481410842632) (lf 876619) (lf 876619)) (node (lf 15906717924) (lf 1130534363923857512) (lf 15906717924) (lf 15906717924))) (node (node (lf 14027202703) (lf 107213927809068) (lf 14027202703) (lf 14027202703)) (node (lf 1482805) (lf 123156577386542) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 792718756098211854) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17181884660) (lf 130851279847436) (lf 17181884660) (lf 17181884660))) (node (node (lf 87421443301523) (lf 954863187500105782) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056371) (lf 11543347244) (lf 2056371) (lf 2056371)) (node (lf 761885) (lf 11812429872) (lf 761885) (lf 761885)) (node (lf 3277077) (lf 96768163708966) (lf 3277077) (lf 3277077))) (node (node (lf 105014031999119) (lf 11275534360) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 117659824472116) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 882802294390292528) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 9445624768634053771300) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p36781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bca8e4d15110ad471e1618246a2b70fb430384e3081514961fb845d22b5148e29185590a49438603f90e0a38b133429051c389ca102a83fc3f520fd470602d817d0006022a8d8c339236146fe3188513083d46f68cc805f2377217c8dcc08b0ecf210c3b3434d8c8a01cc215434b86960dcc1a65145841a45128d8c20f236146de10783350492459432b51b5801e06728d9c20f048e45bc04551b18c52019c124442587ee10928d7c20f022e06ac199824902fa1ed43c1c86b0f050ca603c8428864b0ca41b58324a35b07442c783c10e3e41b40fc51ab8b0246a62cf85baa19301fc86451a78312169c29051a5829e161427d51a38aaa153c1e5872a834706ec0db8f38833f068c00d819ea3431b9c88c519fa33e3ce40d98f32a33f06e40d68f4ca33b04740af46898b0216ea342c6890bb21a128cdc88d0f7f21b43df47c38ff21f0a8ccc6270ca9465e30f823ea32b13bc2b5420986de0da42d1820884af0f2412b5193823a067283cd07905a921863f788608447083401b82950445464608e81648f5b19541068295006e1eb28c7c15b06454566176836722b22212849c1d9212615aa8c6c64704ad462e3a085c08b870fd42c084188b83170c2a785c0a313227c3f6c3670ff21fb28c3c33d11321f7643f87dc83df075c0f751858b4616ea267c4cf0d69460e4028871910621c2392c7250d29460610c827b005145fe19a8248a2fb00742fa517b87de01ac20f51798f5221ce4358872a2ef0dbc1c082aca2eb01440b05173842e190c2fa5171849245be34e875ea2db02243d2c7a522d7220c3b0485b90b61f4643c87d0a2d3194c8b3c24722cb1a7442b47cd91021f328b1c08922c3200c440875ea2bf38bc1868d4aa2bb222c414c87f1051456e02384168d6317d438486b10ad5456644a87e4a2af0ec41eb5155871e0f628a9c3910e2510261f68408a2a32204401514f82663cea8a6c335161d452e10682228d5b1c24356514987da17f42238408a28f1dc43d346ad8d5a15aa8a2c30d0bfe00ec11251438bfa112c32a514186b21ebc44087dea27f04740b0513d88f615bc24a513b8b520f3439650818792420289cc7070b4a1bc4395513783a20ee40b781f8a26b07441de80eb03f544ce1e387070dba1cf4395510b8762442a898c39b0cf61c5a897c5b307b644b6424884b0fe9081e0ec8206893b16848964497892e152424e512d8e0e1cfc895c3c70e591d5e3ab879aa253155c2a7820887d7312439a8c7882d3073c27381e282c7058c009816887d30fac1b483e8a24f0144209474b8ec21d26006874b0e9144963378484885b01f421651238e0e1b7439585590d6944862d98721112621123c4c87f0f1110b61fb851b0c8a10b288fc61108214476309825b0cc9446e2ff8222a2330f2c394511789da13c42b55115842e18f412f8252a227188c32b51118d921c02887c2f3068d44360288164a2170e441ed5109a1ee1f82883c021033920c644088568e9f1d3c4188540a187075c861472f8e0e1cba3f1c86b0fc544161fa821500a600a2881c4d90a81440622d90f2a1ff185c20c47d7a1f61952003c00700021f5a3bec8830ef943f668e8d1b0ad543ee87b8858a1f3187c02984148fff210c3ff47d7827a1f5c2a050f791061e9287ac45f21e718ec87450f1823e0e1a877c04f063a05923d6c86104461d563aa87ac8183077406050ed90d620c2861c56b06e207c23cbd0c30f2d43ae1fb8426a1d30fdc21450e187ee438286dd0db0f2d439e25790e58eb21e7283dc8450b65206e83d881aa1c71c1c12b86430c8e1cba870c6490851437e10b82568f27160c3c950dd875207b286dc895108943660ac81470051435e0a18153005107b62c281eca1ab0fdc21650d3a18a16ca868c3f70c9210b2867c2170c92095a866c3a307cd43061d083e48ee321e43b850b783ae430240bc895102d1dfe435877e90cb21e443247d7a16e1df23aec75d0fad432e44187faa193192412a50c78f1a211a3acc75910351ef644487bca18b221c42350c3912a22123abc757105543061d181eea17f1ffc42187aaa17b198c23b50bb8a8242e63fd90b7910620ba85ac7d510fe1e3a859c189039142c633187028e531c1c39450af8caa42b63fd888310b142ae3358680a1531f5443f888aa14f18fc34a50a58bd21a52851c5d70bb21a52850c75b111d427e4498884a13b0e841f0509b8432086c1c35087875e421a84cd08d07b1425e3f9878d91121e3284ac229074a0ab2849c125040d42461fc83fb0ad5423e0e7857f03c5423644387f2a1170e9c0a683dca11307bc0f583a702c90d9616a83650679421e176833ca10b15fc38a508382aa072a840c1d9030e081a83fc61b082d41f63d1869d91021eba34dc69b0bc21a72427c89f07ae1fde3ae87f68f971d743e547478e8e213c2ea5079a0f21c8283dc86d1135025e04b818b039141e644d87c790da1f1a3e2c8950f8941de08e8028a0eb07641045073899a13ea443c889110d41c63f8906f912a1e5a836c89d0f3f212c3cf4893912a224a835c0c3056541a61b58346a0cf0e7c1f05065874a0aba831c3db20c3224c44a87f08f270ea40f7475b8eb61e4a1efc58d0b6507b60eb814f03d90f760eb81ec86bb0f7c1ae83dca0bf073c2b9838f03c541760e88591076607e282dc0ad0395416633983810ad5) (ReplayFast.packedGroup 6 0x49be2468408a4db1834332526ba2ca4992934c0b907f148ce0319232a4cf18a412352658bfa194a215c641085541a683483e2a4c712348a452618e0a1aac381525f89463dba92ec5fb0cb1492e30b8414a47b18dc332873b214548a60678028a41b0f248fec5a320e947c63a083e8a39b160c1d381eea37f123401c85fd215e45228dec73b0b8146de19586f2a367160c0f54f298946128479451698c86094a8b3c5f90ca11dfe3bf800ca2831bec1f4513d8c9210aa88dc63b0855438e070874882d315cc0b450898c5246da843c05d2365416622191bc912b075c84448898c5245a2441c62922cd2206314923c90ff01748a0487b80d6473243cc21721c521b6385905890d710fc914485580b248ca429c63724391e1619a8784909701748ec484980ce47f2421c06b23e121061f791be907f01ac906483d841a446a41cc4b92279078e0e781e283eb07440fa41fb83a207ea110c20d0441089e1068226843f083410f4225841a08920f2c1cf03c9079e0e781e683c3073c0f0440587da1012203c3ed080d10361f6840c906f0d4484341fd83a207f20fcc1d103f107de0e881f68487083c121441f87de107a123c20f048d091610782448ff3112c925411b8ff2046a05ac7f901691e863fc87a08f2b1fe43ca47e990961fa240ec84b1091204e425881c8fdf212c40947538fde1d4a3b9c7ef0ee51da63f787688ef3210c3bc475190861d42419c8431065202642188088e9b21b43a6481190da20423eac87f0fa91f9e44487e68ed722243b5480f9112203a3f5c8950fd51f6644a87d8904f21ac43d482190f22082178c88305e11dbe441876e8fa722043e9474591021d122eac8550ba9209642985d48a9b21042a64823907a15323f5c8370a991fa641f854c8fcf20e42a644cb904e132a3e9c82309951de641284ca86cf1fac1b3476d8fd20d9a3b5c7e706cd0bc63e982f082371de408d40b58eda02d23a6c76b016900363a6800c8e8b1d1400647518ea200323a9c7530019480e0eb9202a3d3160c8c251db80d6476a1a6c3f70699465e22091e886530fdc1944257842e095a892c215232d133e38484ce8447181411143f987f2449289ac59b2269449e1fa9126a2530f14894512b8e0e44aa87fc3f521fd447e1fa911ea23b18f488e479383ae1e4a093c1db024d1ad638486b48503086414047278e0e1c9a395c7070e551cb6383872c84a7085c1294251842e0942242c3f9090907a60eb81e883d7075c0f541f183ae07c211fc215047d08f610a823c8473085411c423b842a08ea127c217049d104e1fa841288330fd420c46738e1619ca215c3f708550bf610d82fc89af0fec26b4237842a08da102c1d90409082e0ec820a840707641015085873a421220ac3f5082910461fa8410a3cb19148f2525b80ee445289cc3cb227144ee383913aa19f01fc86750f987ea43e292cc37b06ea0d1a92bc4cd0a3949560bf8028a4a703bc01442b7889642b2124c629041e48ec12442b185620db415b525182520712927c45d21d1490e2a68367248620fa8e1c44b2385493632290e8884f0fdc2818426a49700f48e1524980e6491e32090e8906319ac33f47af8c4e1ebc4189198a48b185c8fc524390961faa920c6430d29200e17f81648f731fbc3dc47af841e0fbc3d788030492107c19585030341459e10791130586459a8b4c20f058645a291fc5fb0c9d42b601e9143215a470a890c58f224148f6047923ba2ca19528e1c3ed0bfa470a91cd09707a9471e1f791c6a1a301fc8685195824215aa279c4f32329102e1f6840aa46f083c12451fb841e18a48fd518d80f6085c1a1918ca46b00bc0db808aa38f142c20f483b841e471a415c54d105621fc41d52338c524762918c0b90ad548be03c90d4a45b17f4915c6230ca548a62fd91988e4b19ac392466d8cda15aa430c76910c2194a913c8610ed148963fd808aa44745bc04252218c7610bc87451e587ee01f428d842aa35f019c8d748518c7610a61fb807308511e1602e863323c9002631586670db621dc43e88830fde21443c285d5001205f290fc6370cc94876134866490c7220c4315141866a4504047477591021dd290dc2930c0612448fa52198f9a0b7a90bc02101e548562d085be8fcb22543f28366a42719842fa51d9841e47628e6c50b2399484630690aaa41f17a434c51cd87de18d48e6920d8666476a905c3f70c76118c21450c9842e43228f2c08f0d461b6c8f287b8a4131bb41a54501837e02ba27ec4fd0aa214028fbc06b23ed481e1d082aca40b1bb4291441787ea105a8e6d1cd083d480e2c281eaa403176434c47cd8f9a1eba3c0c8810f0147fe19b86daa3fb172c2e291fb866609228fcc3f5009a10528fbd1d5239a023e107808ea3eb199c33e51f38bca179c01451f187de0ce48df91db239b473440451ef87ee1834026845b082947b60c781c8a3d71b742fa51e980be47528f3c45b0cc947963f7887ca3c7220c42885d484ab085c12a4875910221d2001c00302f945fe107805d011f18cc8bf408d811a000404751e187da00cc20551df8cd61a628b5c78d0f311fee8b587faa3bb00cc8ad51db841e18d41245171841e06bc1999171011947661608246a3af012489f51d587de18c4284841ea3a7215c32951d1879a473e2d48206a39b210c3db51cb8bf21952852c63f214a)) (q (ReplayFast.packedGroup 6 0x3242c093bf0ab24e623e1c39b0cf615ec23d88132796032424c88150f2a1f0c0f3831305354f2e54283b714e9204e23d88130b464f2c54b93d18e824efa9e5c39b0cf615ec0e780c90932203440a87e50f2a0c240f34813873619ec2bd847b279e204c0648499101a4f2c18387e490274f3c5428aa114ea293c17685990d2603ac1b3881309614f3e0e781d1149d4f362c093bf0ab213da9e5c39b0cf6203440a87c3053603249cf8a8503a20bb43f253c98cf615ec25a8583074607bc0618105093220444469131278f1cc41f453c5860e0a6a9d9c59f0b794e6627b84fb07fa04a49d98496893b0f1c2d0873f0e564edc34284c10dca4efc24e93c09e5b15d41c9867b0d7a1c64446888f10221d6c24993c507fe2a3a24ec4c1078e168439f872b093a18fc21283e901fe0b9c8fe8b2b15562cec9cc867b083a3cb29e2c3930aea03249e1c13703cd4f066288c630a56317a9dfc5810b794ef659993bb85ce0fa29dcc73f078e160c1d181ef020a0f9a9d9d3b303cd4ede57882e723e14ed6851921e8f971f2c40f47878f0e06f29d9c8110f214ec63228428a75f1fbc44753ad8c3a08e29d5c0d903dd1e1e3c68786a7530ab49d3c27d0cfd4e96028924aa7470f0c8334eeb9dd647c29d0c16b0d9e0d229cfcab10192293a9cec69b180a2e5c5aa80eb0d2619ec7984eeb878603fc17391fd155604149cd82e714ba0b9c9cc82e716660b9c1728af1020a03fc0648eeaa737160c85b4eed819219ec776539981d62c027acc58303dd3af603e90ea9d3b0f0c1f24e9b9eb23a7403580691d353a767ac8ebd00ce3a727acc05b00ba017c7ac539780ba110431a808b22c2107a9cac60b26094e4e0df9192a17706e4272803d2176102a9c8c613271f011411d527788c649da8f3c61123cd4e36990830f22114e2e02c8084a71306d498187a501194e1e01f9321217e456a9c2c3310ed941de03a9076a70718d41235381a2da4c129bfc7670119047e08f82fca6fb1d9c42f923ea42f01d490b81a4a6f700c48b6934ca6f3169c103476d85aa1f1c3b653778b421caa9bac079248d4dce3098664a6e300cc0dd9225a44a456a9b7c02f246a1fec8e1529189d24a429b6c03320b14dae258875910454da603b9168a6cf18a432a53658c52450a9b1c50308490b2e2ff80310c5201643b0875f21ee1a7441e822510aa499c91b82ed07260b1c16587bb8fca1eec14c520f8bc6483a871c02f089a4ba20bdc75f0f021a743b0820f26020ccc08b85cf0486438c0bd5361861a087a99dc61f26754d7e3d282249007182c401535d8b4e41d29adc25b04791abe35782fca6b30f4c1ad5357809e187418e823ca6ab12e45215353809a104a9a8c0890ece217c932534f8bfe46629a6c5ff26094d2e30f805308314d2694c808ca68f022494cc76725314d16313844300624d0e2ff9338850319c414053418066022a915c5ff24554cfe016933d80b2022299dc053082d4ce64308088a66f0b34933533583760232999c45923f106a60d4808aa663182c974532f8c2211948fc507f80a241fa996c40b081215d426384991022208a995c25b25c14c36308930c907718bc41d532980fe4402993c62f10954c861879320a64b01f487953238c161022988c63b26214c56317802d26294c863048224a4df182c937531f88ca199298ec2f3069144268848358a63718bc123531986960ccc58753178c5e017498ac2cd262702248b78246a623117c194530f80f64b82986c45b08294c2e3248252a61310ec3295307a15e1022982c037051e452a981c03d061a0892980c067066648da979c03f086a4bcc11252cda59a216242dc2df10b6195a97fc54f0a414bf62eb90e8a5f7060c09352f980e24b8297bc61304754bd68ec916522854bce87b885923314bc6324924ea5df13e4976c5590b754bae01f860b25d20c34400875504494ba6272840aa5cf1b2427e52e5861a4514884835aa5c7142c21c841e8faf1f5c41e52e18c7a094a96fc61f04794b761d083e106ea0aca96dc61f04754b66151823aa5af06b496ad1c70a161d3e3a78806a5a74514968c5ff0fad4b3e87b88590ca14b3687b8224a59701cc90552c986960ccc58a52c786664a52962c5ff0ca9200e01f840b044a1364401526b8c5249aa961c7db06794ab601e92aca583190c86f5253823a494c8c952bf87920d220bdc117035605ea8e3c069238d4af61e183e2a577191c12952b98d921b1c20c52b789ea106295ac5e10cfd4ace37c85c0a56318dc8ef52af89ee05928a4c48b229142e62a290b9080d4ab62728406a4bf0f2c1c34f15a4be3c52955c36d03dd497e92f92ab1e2947ee03391faa55701cc7b884a521aa19047bb52a98fd61e2a953c64121a949ae9359232a52f4a5c91952a583660cdc2868a28a547432c42c8656a5430f3494fc5a920e94a761958248a537215c8cc529990be195a94bc69d0cb14a562fe8248a527432c42c9142a4c700e493152918c0e102a554c9f9165205c4554528f8bfa2222946c0472517184420a528987460f72943c3c504054a1617a8126a507156c2dd425d84ba01c48b4528190421ff293fc7a10a9949f620a84130c3613ea32cc8570caf19642e28656a4f7168c102525fa4be3dc283fc4f520fd49e603990eaa4ef01cc88d52758b52082a939cdc31b8a15aa938c7510f6d) (q (ReplayFast.packedGroup 6 0x179434c548783ba07640795485a2de0222736c23b042a17740144d1786de0e0415981db03ba24f44a0802892730ecc1ec493783b6077449b89390051238e471848f09163332471ccd5092238da404c1d91272238c0758d07092232ba258c1db03ba336c2588029042a3724147880892531bec395480986de0e04159893c89630dbc1c082b3290a37bc66d868b03ba07641fa83f71c7e396401c863500d612c46e4828f0c16452c40487a2896337bc1fb8e5900d618d41fa8e3f007217740ee81d9047612c473c8267194610dc044875f10131a748ec80f31a2d12c66f783f71cb201ac31a83f51c7e00e40e681d7086a17f4a438e6d0ffe2024205840924c6107c2ba8487098e164c3f3881909620b0446880c9125139b631a87b710be48cc9848d1701fa39b2a43c64d04e552160ed81dd042e00a41fa83f70bba521c66d8e3f1cb200e4a428dc90476096412d8ca31cf2113ca45c05f0c4e4d42a42c3f51c7e00e41478935926a39e41fa8e3f0c160a3c01c83f71cb223fc1308ca3086e521249ac3f71cb20fd471f8435107a24d447f87ab01561d9c651948980be0222a43d48305222502a42c05f2701520e2ee83f707ea520c1498940a907076c0eb8ccd19a232f4301823b04b2096c6648c7d19ae00cc227805f0c4e194c42c885f21961d9c205808b09b2069c0da8161196552060ed81dd12522494014547f852232f2a3ec1dd03b644146668045009e31f4659844f0ca6217c3b3808d036a33223a7c5090e9e4752a3dc64900fe094aa3cc0c903c951de0aa81c6a8eb0fec1fb851ea8e7185c30a84f6a8e3169c37681990a4151be2c280bd016e15ac1b881eea5cf15cc9db415d82ba4b9aa36c193032e00a2a35c58f039e15cc3f35469863a515aa0ec56f2839519e1e485a70332081aa32c47708de18ec86a54638792061c10154618b4e0624102545f8b4e0624103545d877e1a4c83c545b879206541015459a06e3b6c21b9042a8a30e3416e9450a8af187411f54558dca16943955453829e480a9f5c3a727d5514613c8298a89f1cc42e0543d8de250f2a26c14f09f1512e0c681c8a8931fdc2a654478b06422aa22d0610e3d510e0a681caa8831af418a543f89aa049a90ac59d07821b5c90a543d831e0d22a1dc3c10b3a1c82a1cc5a10b7950de18087e4a7d705340f447cb8c3208ea16ac2d50f9612c29dcc12927d51cfe2c193b90e7d047e359811ea86b0e7c1f2521582f21c8c83681fc8e7f1cfc90a542fa85e0b52a19c07b049d50c6373872a8fb71dac3ed833aa85f1e7c3e4542d873e3a72182c30503cd50ae2c093b2a8531cf41f4542787460f923e0c7c10eb6079aa12c67b0af61c62a11c5a10e7616f2898c57b2261508635e90a8a83f1874380541d88f61262a0dc0a70395506635b9084a82f0ed438f5415872e1af438a53f7875203640f4813f02964eac2a98091014e00a48c093f701f60302a09c47b0fd550460b59250a81f035c0688028a81b0b8c114826aa8170bcc191540987ae501e8468716a80b11ec249540382aa13ea854c39721521c52a00c7dd0f354ffe30d8414a7f30ea49fc53fd8b4216ea9fdc4d1024d4fe62c193aaa7ef03640f482b3055a052c9fa53e18b364f829fac61904794fce1e383e4a1830f1c39e90c0a7e30e742bf86750e2d4fbe1148320a7db133428f53eb8d6e0c8a9f4c0d903d14f9e24e85c0a7cb11ec25853e382aa0c8a9f0c0eb03f94f7e1e3873d07cd4f7687284b0a7b70f0c1f053d98b4642029ebd19b052d204e36b82ed10254f561e0871f27a741b40fd53cf8c8a109240fc0eb0b361a4c2588819103e1d643f387a1113607f42888722a797206c25653c98b3211ec9cd53c18d261c829dec2e507d13bb677684aca76f04c40f150a9a1520c529cec69316014e6e390881b09614e661bd82aea313133427b512986ea0aba24ec49d05ca47c224ec74109393cb61fe812909f13bb640d87229dd7056c1ee449d893a0e7c7758581098216f42ac83e506e61b2419090f909ed3bae260849d073e4e642c193bd22520fa407f8107020a0b9c1f28685078e3bac34d83730a9e154477681cb2736054497b83210d8e1bdc332863b0a3a2bc479691889ddb4e74776867b16ee2e1429c8a0ca73b2f2c5de853914394e6e260849d096a0e7c9cc8583277a44a41f480ff020a0b9c1f287050d6e1a141e38eeb0d3615b4578867b07361c64446881108f63bb42498bcb07fe2ef2894c3c5225203fc1f3539989824ecc9e093b3098212741cf868507d20f9407f8105078a0f1c9cd869b1dd63cb45c29189979619ec7764f2d9e5a19ec5bb852b17113cb67768bcf0a562ef2776c6931e623c44075939e9dd72b945c78bd7154203ac77647ef8fde227240ac7e91139204e8c48722893b12743a093bc8f871b5c38f449d88f612749db84b50af619ec1cd87c3180a16644098a7d039e032424c880d102a20443f58795111a13140f3871909c21adc5fe85812731204e9db849d0f8619ec2bd847b0d0a12d42c183a303de030c07c81050932204444691310e620f9c1e2939d15891f0e1cd867b0af611ec77584c1096a4f2479687c30e322214445888d0faa204424c849301920ff45428aa1152e0bb41dd87410b020e6c9df85590b4613e49e781290fca0a2c18b47c38d6e0e6c33d857b0f8609e453a8bcb0e82) (ReplayFast.packedGroup 6 0x3dc49ca86230bfa4b3a736cd9312ae1ffc10b81db03ba39b4022802907ee266a736cd7f12ae1ffca478e6d042e524c206838106de0ab4a4b930b28fb51fca3e848d013e2dbc21884471ca951f6a3e8e32a92f076c0ee9497005139b61418e6d293a5262736c0451cd9527610b9493292a5274223949f99ae0a3c6e3549d842e524ca4a81db03ba527446783f70052010ca4f828f1b8e373431191bea93f335c66f8cb30c4642b2a4ec41b28fe526e14784a11b99526666a828f1ee15256a4a8ccca92318f4936548f8ffe18f44ab948384c2094a4cdcd931b1e254e2508da08fff521c3ff493788ba4dd2467c5690abe155c2b28cd1051e49ca3ffc36f0702266c1568d9312ae35fc2069491119e52249588925051e24dc9a687ab0ffe254c931948e92a7185c02388ff0156105249bcd13058237a2492cdb3058233da467d49107020dbc4cd82ad03ae24dc49288cf0192254a794cdb32466371a49bcd93126e255c0ed81dd29063ca4014549383b607741fa80470051524649b8d9312ae35fc6688cc1195e0b041fb81db03ba3ca44948029293643a2794c09f013a2bdc25b8af8926f364ca4394910702521ca4c836f13360ab46c989571afe3ca4a4e9493091a24dca4f828f013e2dba49bd4a1126d527679481db03ba011c49480290bda527434c9488a9430a3ca4fc4a319ed52764a6949b8156240a794c1db03ba10c4a498047125200a42f68699291224941478f28a9330dbc1c0899b055a1034a4bc5dd0bd61a0aa4ac28f1b7d524e2518d06a923128c657499b9b2607740ed821512ae01140149483197607740ed8215008a00a48828d89091a10c44cd80ab1225520e1fb8d8e91ff076c0ee88fd11fe00a2a40c30f15d151fe66884a119bd51f62508e42a8d306d40464407805a0222096d0cb0e9204b4203537d87a616c458f5345855a1a0a911c08922de20ea90dc05d244620ea8f9c1b70119470e6f98de1095633ea8b1c02d006633328a3c089266a017c70e50e3a28e0332743c031005a32f273cc60d0d01396602794689c7f017c8b191969c1f138c48b4c9d889a11047194c97992e113c22a8e36992f32742238c969bdf15a42af85570aca49cc72e86230bfe4b3c9a64dc98956341a6a0c617215534ae7198dbf1a2f017c9a24ce38376386266dc0512339328e02f841e992317f42ff8dff00a636da641c6250ca931f69be808896af017c5a2c1bb011524a60ed81dd23e5238e36e89290d691a1e2f086868f4f380c2508e0689630cd4582440d9afe366c258836f07020acc20687a712ae027c2b28557008e010c27c88e305262d5c2488b7909ca2d149238d3896af011c6c447ad8c0a189c21f87ac968b10cc5b749578f4e3222471c02b18fa011c0228043199a51fc65e8cb312ae335c5a288e3196633342ab856509f213945bc4b45996633342ab856508d643d466884f9086613946294957907a24b63d587ff238521b621a9198901310bc32b47cf8882114c72847a7a90e1bbe04181088d2343dc3e7440d881a35dc348840d1b4251fc11187a70fa224d40ee81d901e633ca348c80906de0e0415984b1081a3684a3f85570abe15a42b2886d005632f463e860522961e8c34e869119821a8602e883a8d23199c65e86050056452c3d388650cfa43dc42c87ab0ece1e8c1068015002e0dbc1be895719ae18f486f8cc90d22333447183ed0dde1d1c35085f50c1e338c190830f16a91bbe3168cd1262232bc0dd938a8d23332465e820d002a005c1b7837d00a21844659831f0bea0c34350892d16821d1c315869119ce1bbc5ab49578c46115c3294809997612c4023836f07020acc2068da10cce51fc404860504461e9c43287d1243619f4471893501fa341a49ac2c505bd20260238dbf09220274576440d9b4207740ed91050962013c022836f07020acc2068935199a31f465986031012330412986210c7a51f466b493585262bc2206c04f008a07740ed9105005608bc49a8293081a325c69a89571bba0b0c317805d05be1f34123495783ba076c882825b1c3238ec0da862308ae472c433d2270119103614981d70922180c90d8b4514ca2d3c43382c30ffe102420681371a56320c12d844f1a8124d6027804503ba076c8828ccd18fa32cc30188091982096c66b862328f92026161862f00ba091c3d890cb21c512c61b783810566076c0ee84b11012085410e91051cda32440148d17126a0a4ca418cdf19820b0c4af493587ee075c66d8e871c7e396449a8def0586255c06488d0926b18b401c825904b6328c73c843700be4d42404c4b106de0e041598e0f28fe076c0ee9481292220247438dc9058600dc6f78217126a00a2404d48103ba076407981db03ba522410b802907ea2022a48d48103ba076466f82c501e632baa3fd49128fe336aa48c28f05263722a44d489058a0b046f954898ad2157c2ab856519f60b0c87e4e0f86de0e041598e0f29123312258c36f07020acc2588e0f198a3244a44cdb7052a076c0ee8937091e12447038dff07ea00a410b85df082a119c232826f11f932466628e0f06de0e0415981db03ba08548828e6d005237fc1fb84910c0600e4701949113361024055880119221da4a445491886a10dc70582671921523e6ee82c11a0d39b60ed81dd1cd912c625881db03ba345c1488293197a0854014948d8bd6)))) (q (q (ReplayFast.packedGroup 6 0x1340148cc100ae4d0a65ecd9b03ae077402f862701121d843af8767219643dc8a8885f083e345c6958cbd107a359e14180dc9a37164c31385fd2612346c2044d2b8b26189c06181cd009a012c7218dcd0bfa4c8c9848d1b88f64cb268bcd9b095612849168d1719fe01340258d2a99ff075c0ee8cbb01ba03e467bc2ab1ee1335e10b8d9b03b6075c0ee802b006600c465e8cc1095632ec03b802907ea210c6954cc18ad2075c2af85570aca07744219272997b075c0ee88431b9932ee0eb81dd108633da3d3c02b19751bbe13786ef1c06384c25587a719fd32ee0188db710870aac06e47a781f21e9a377c6ef04de368402e81d703ba20ec3bf87b705061d9c044802b01b91bbe1378d9b03ae07746f08d171b660aac02580dc84df366c052805704de1bbc03b8075108632ec65e8cd7198237846aa802d0c4e344c0444cd7814a1bbc03b88431b3609bc65d8cbd00ea015c3148cd7005a32dc8b88cc899af029403a805701121d7c34e926719ae0b0c701840d1ab1335e052807700ea4b4265ec0a500ae382c66b8de91cfa00b4911484384de366c4218cbb997a11046f78e5490871bbc6cd866b014a01d403b826f00ae210c65d8cd11bc2357c01680890ebe1a748d8948f1cc532ee052805704de1bbc03b80751b3619ac4218cbb1b3619ac01680890ebe454468d948f1c7e35ca421ce551bd2359c421948f1d0537be217844f21f238ca68dc627238d344e3af8cc5a2a2471a425c635109532f68bb8cbd08823954668844f1c6635046f7426f814a020c03c810d0106029403f8cc504de01e402b800f1b361ffc7438d131bd236cc6ec8cc11a363772743c4592495344e05280571a26384c73e8dcd19be390c68dc44f26f5344e7439177014a015c68987b70ece0224a5282cd15ce346ca4a844f293d346e705844f1bfd344e317883b048e0b3467f4cc5814a01e403f80571b36528c3ff94a91a26384c6ff8dd919fe382c662844f2629344ea5393271a36344c67d928f1a0d4c9e99f875f0ece1a7442f94ab10aa4c9c73e54ab9bd237cc9168ddca953116487c54a7885e43e422b8e3b889a38eaa52cd13089e341aa51c083014a01e408647459a1e358c66a8de5267e00b405982c10e894cfe99f8cbaa1a7434c38b54a19bca0b04687498d80962632a4ec4e317f9526e19c850d184d440e02987ca9aa3185c1fa8457042e15a40ed855f0aae15940ee805122da00a4939807b0c4e35440d8850b238e201c87691030831340e71584ab1a05263630c82ab0475255e4ab898d095639c2a4cc0f501f60292a4bc4a319e5524e0ed81dd0bd617b4014548f8c7e1a623e5c2a50f95479e31d91e68e8b1d143af4243858206bc199938b22de090a8b6c1db03ba085c03f80288eeb182c01f916d22951d1610787750d3a091c12180ed0b9e05d43a2547f8946363aa3ec59d03f54d4603c9486a68b003c0794c97992e4d4471b52d19cba48666b6840d1be539a62bf839d0e2d371e89a8ccda0e20f6265ece0b0886380a657c98d12ad2bb63f983d4931b12942518e5c92af15a42af85570aca343c87e84a11a15253e9a6869105bd24d61e98cea925b0b0c5d2477f8586486441d413d8efe04f23ffc64123bd1f36372851c8863110443d440d8362142c9cb40a5881a255c052843b086202ac3e64755807e182c3aa93948f9b10344ab87cd014a10ec04e84308f9b076c0ee87cd0bba177c01447cd881a255c052843b08620e040ed836f03ba1ffc01485eb0f9a099c9a247cd83ba076c3ff80290bd610343e6868292230f4c4c648ff9b9a12ac67b47cd83ba076c3ff802907ee24a42068957014a10ec2188d7f07020dbc14182ad04b223fc3e68e3323be390c07e8dc891ff477c1fb8e551cfa03f42558d128f9b0fdc47f80fd2912253c21a8de11a16397491987cd126923fe49491de8fff10341c0836f042a17b49a2443b8c2e011c2338414886302944ab8d7f07020dbc2188215055a23f421d828f01fa085c6608caf0582240a21dc1d71196085465e80c9122110c64ab843b008600ac2188d7f0ffe32ec6c48d23125a4d323ffc0451aed10ee0ee81db123a00a2218cd97014a255c206838106de183423586650bc224a40229344814b1034052843108764ac4734443b92ae1ffc10b9493086238dc0ed81dd0c9a10ec47f804500520fdc728843507ee11b448748ff886235fc3ff80a50876255c10b94931c6e1034335855707020dbc2b282ad293223fc5768043013e2bac1ff868315de185427f443b92ae1ffc10b840d014a19ac1c081db06de077412c82ad013a00a42ee86828863255c3ff8217292635fc0ed81dd19763334130825908620fdc04e8028886310ec71d8dc71caa123401c828f0c16452c2188755a17e102221dc5690abe155c2b2843b25a2498c8df88010c4e1d549a69272a5a338cc6df86271cdb4b449a6443b8876111c7194ccd8ffe02949b4810e919f183433f40a592ae1ffc10b94931afe076c0eb948f1cda0964a3f80a5197a335c66f8ccd199200fc2ff8447245a216486590f7081608948a284d905fe32cc0218166814b35fc4ab87ff042e524ca478e6d04b251fc052947d2936233aa3ecd7f12ae1ffc10b9493291e39b41b7838104b20ab4a3f80a5081a51f4a4b40a5842e076c0ee83f70c9200a405290e8a8ff335471b8e711cd2) (ReplayFast.packedGroup 6 0x486a0e6c057085e366c922844d1b11015e6bf802b1b3609bc02b81cd07ee45b422f93110ffe52245de405780ae07360e68d8e80af015ca4383f7005645b4254805d00b233ea254c3f7005645b46bf81dd03b6015c0148215292612a41378d9b23de18ec34c856880af12a41378d9b23de0fdc015916d1afe075c0ee80570c5a210c2b4462d8c76477a2b4c56903ae07746e68e431ace1dd22b4c1d703ba359c3bf8db30eea3772254d4a3005635fc0e680a50952015c6cd826f0c1a334401680890ebe1a742b480771bc220ec4188e5c8ad34ac465744a980ae007c728916d00fa01e43a241cd9afe00ac1378d9b03b6075c02f81cd005a00bc1be84a91966335466481bb011a1d7c3b291510fc6475467386390ad2059c17f84a119be1c9449a835a8ad309bc25481cd005a017c66481bb011a1d7c8a891d519ce18e43b290ed0d3a366c015837d19aa02946bf84d90a82151428585b1196e33ac03a807b0e4a238a254c1cd006235dc6cd802b03ae0774421437d806200cc0eb81dd0596458c4218dbe839b017c015826f1b36075c0ee89250ad2073416580f901ba0a0c15588ff0eea325a0e6c569124a106c6bf802b04de0df44ab8d9b187e085c06181db03ba01dc01483f512a6017c044875f22a21d8486581cd1ce238dc7b8862d2646182c20f847b09524cb261fc25b13190df602f80890ebe1a741be499b803e45f2492cd9b04de4ac402f80890eca1f8c3af869d014a35fc0158d9b04de183449288e30c7a01ec4cd85c50c5a337c6b6938111fe096c9ad825105fe38ac19581af06b1266e02f80890ebe454420f899b0a1635b24cdc4ab0a1633ba492c05f01121d7c8a8869d014a01dc03a8925083e266c41d850b1aa9266e052807700ea4862492c62d0c6a37ca471c41b238652249c1437d9b4220ec6bd4377803a007c306866b0c6e17d434a855f06ee0df42b288e28ddf102485f914a85971194925402b801e0294026802b1bfe113400780a5009200ac697804b1b6e01346ff92eb1bf500ae00780a500960124026802b059615a437789251336017c6818c91192e30fc47f4c979b92390a648c00f014a01246a384ab19d930fe3d381b523721eaa4cdce331a72370c42a8e1c924b003c05282cb0ad203e44cd46ef801e02940268c9c8ad309bc9588d9a859709bc00790f504de003c052804b0596013401586ef036e02343b08765219643dc3f185691c324cc46dd4569801e02940268049009615a42b2855709f200ac4928dbf09ca4a446e886fb06de157c1bb855707c616e46eb83d30b6230fa492c30d0f4e4c8472386fb26b2393242ac60b27111e9e30593028ddf003c05280491a4515a671b8d3d1ee24bac71042cb801e4884137c2cb08ae0b2c1378d9b085e491471d42cb9b2e09bc0418d9b03ae077437783f70f4e0b2c0158033006245b464880dd124a33da165c6ef1a3609bc377856907ee0b2c8b6804d0092012c66042cb84de1bbc3d385690596366c0ed81dd10aa44144928f711ce2381c6f285ff19fd21566ee8c9700ba215404449258c2e4cca42acdff2912345a165cd9b018607340eb81dd001e015c03f807901ba21541558e871b7e02246ee82cb1a0d15a6377826f1b36075c0ee83fd197a15a4007805700f21ffc06e8283055602243ba8db7124a345a42ace0710aa37922b4c6ef1a3615a242acd0f290a215268dc7ff1b3515a665e85fd07fa1e9c37783f704de15a46ec805d1a3601249b78d2e9a37076c0eb81dd0052037410a82830eea36da2b4cc97291215a402c80891a2f1d7c3b3869d10be499ca55456999f615a467fc05d1111325e04180df0ad203e43118de500ba325a65ec26f0dde0fdc8b6804b009201fc6cd8cbd1a4e521c67680590eea335e1418684997b47cc3b090cb0ff115a62b4855f0aae159487e80f91ce11e9e3d3800f290e32f2660cdbf1a6a17fc72186230ca6216487b91451c3132f625a8083022132ee2fe93668f4f1bbc1fb916d0f4e09bc0eb81dd01ba0a0c65d883d0f561d9c044805d1af532ee6cd81dd03ae037415583f722da36dc6d9805d01121d7c34e885519751e9e37783f704de366c0eb81dd005600c43d3916d01ba0aac6d9929719774d4465d4c919b7e09cc4c646ef84de020c6cd86ef192232f40158033006200bc6608cd7096a075c0ee80dd0556345c6df4cd79b36075c0ee8cff01ba0aac6df8d270c2e106427a8d511ba23ca48b2886a997b346c66b8d2b00be02243b090f72196366c33580c303ae077406e8283055620f465e8dbf0c2e19fa695cd9b03ae077472880f901ba342c14182ab00b2370c04487a51079346e66b8d1b0ec2451a68dc0c31b3615a40eb855f0aae15940ee90cb21ee346c6c480dd05060aac41e8cbd24e5346e25a80831b36345e23a924499af366c33580d70096012402680c319ae1d84044805f1c6634e46e185fd2712387266bcd9b21ee335c69a8dbf0bfe089434183130c2a391a66bd0cb197a1fe469c4cbd839a017c31380890ebe1d9c8a8885f1a36107a648cd9b03ae0774701805f0f4e02243b0876721ee217c65e80dd1922466265ecd9b05060aac41e8db68f4f075c0ee87a68ddf09bc0eb86ef042e335c65e8e5d0c46345c91685fd10b2217c86587670816022404684d900b6069c6af8e1d036a475c69c4d179b36076c0ee8e3307ea)) (q (ReplayFast.packedGroup 6 0x4f562bc93d4a73716649cd53ef8af20e3c9eac13303c54f061e283e4a7730e7484746df89a61b7c36186b4a57f0f042ce92bf28754ede21a8ed2a757224438c53a1840e01d483a5399910a224c3e14f7f9efe3c641668f9aa7270b0c7f753918c8e01dc12944d789ae15aa9c4c59707821f0c0bc92be8f0f0e743c3908e86330c641c353838fb21e2a9bdc129038d4dbe66a8896a6c30bcc9adc6e7068d4d6603781a0846b08d44a65351878a0f829a1c07104a94b0603892c0a67f41b4a1d53378dce3222998c6ed03320d220f8c58503e14cb62ce9136a64f15ec2478716a6470ebc1aa83d8a63f4c7c0d048798b520f3443c531f85ea047418f43658b5244ec644820720ea1a2c367816b01be0d9298ac3910e294c26378872ea6071b2497ac15506494bce1d28e07063d4ba61ba82b4a5c716649e052db8cc61c1296cce4d113d4b460c684230a454afe83681f8a577337c9d081f8a56f1fcc1ed529f84364412947c3b5251d4a5e8508928a52b1c2c13e8386a5230e9411a86c706414a3e44288911982393292ac18524a94a368eb908ea4eb05fc9fd526f8cea1adc4a65267a0e207e2916c4cd2349488e2bf8716a43315fc1ce921903c548863989130a437087418f5219a1424212900d4510f7e1e428f7c07b04a547ae2d49080a3bb05140ab8028a3b3166c89b51d7a12e0f6a8e1c3251a1e13f28dfc4c715f946e61d883b3157921e643c8077253d463e885917d8fe245de8379134a2e3175c900516d818624a28b2c6631679458e13e8698a28f0dec1b68320a27b05040145093840e424c0d046b585ee1ad2892c9d913aa17d2891c2f70d86448a882c2f5005143f689a83bd285d42fe02684768097012c97b50af9c0e0c9a794c387213609f42fa4eeb80f621e2743d07107a93a0e02684189cfb00840d04e7180e2093a731cc89291e44ea72ec233056121be43786be9cab16a41e6872e83e3056c0f84ceb8b0a33aa728c3af213139363fb83d89c8f4214721c1291c7f1adc27e4e3b87920e1a71bc7bf28a138ce0b581c49c571e8457e4e2180964b62693c3a71a4d38760bc8e198b2e07e2709c15509f9382e11882749c0f0dec15a4e0386320ad235cc6b923c51bae37086eb0be937fe17992be9bf71efc14c4df3874e0f726f7c22904e905ee033817a9bd332dc9fb4de58c524bd23e7c4350f9d1d1622b874489530964254424380ba090a6f0c629239537760eb946e968b01745a24b5788822d5a6ecc60b25e5375e31393089ba3096c9874dcd888e46fa6e4c44724d5370e225929499cf1b246734dbf8c361042648c3c5192136ee2fd8c829b6f0f2ca1e4db3899a51326c9c4b9283935fe2ce93d49af70e549db4d77874a4fba6b9c03b26c135b6308931e9acf01a49714d6380ba4cda6afc03724dd1f4e01e92e883a7018c8ec411b83a6046a3bcc3f30ef1132e1f987d283ab0fcc26540b583aa02d23a6c1d50e990bc610982f099e70e646794cdf8b3a337a3e1c3bb0f8524a61ce89289ab300fc9914d5584be52426a8c06b2705351e2bb94149a7b11348ee4d39807a4a4269ac06f272534be1cd94249a570ea49d54d278b0a3baa691c61326b5210603488409a370f148fe4d17874607b2155c61905551bbe30d86ee9a1f014c96d4d0b84ce4e42683c4692519340e03f913c99ff014c8924cf7878241bc4498cf699f70f14a2f4cf78b3a337c0fc86cf02d61482679c57d28f133be2be923928f133b62d185bc99d70f740f780b721b1339e179918e99c71674442889120de224c3fb81fb28760b148854cdf87821c7a66ac39d0afe1e3444381e327724212668c57702660e740f147c38b2a1f0a664c5a107961caa660c59d20de224c0fc83370e3d32f636484fa996f03649f54cb382de4172657c6e7069132761d381ec827b02cc01a813c992f165c0b881f899230b941f34c898b520f343954afd88f615d42a64aa98d92500a4abc18707920d124a9c37b06d608a4157494d874a4e641904935874a08a49cc93ee925315fc0f249258b361cac39383ad0d164f740fd49038dc647aa47fc3cd24e90d9e1d782dd04f20f541b388e3865a0b3a421c6931771200e02282630f950aae02582ab047d1f3e019948a8ecb017493347458bfa42bc8ee4725a19643dc40146ef80a24ada316c46910a115a601f860b08151596037811d037e0682254c07125750dde320869484df003c8744249866609220eec07501e507362fe844b111100ae0158c89039a01b4a4c41cd9b3607342548071012601bc039826f08760772137c55f0aca147c1bb8e5104de358c2858afc86ef366c21c84511a1639541bb84a51cb912a621784a9014a24a4081924521d215a472884451c6515a621984391c6d07766c484331b1d073625481db03ba15a40528103039a33cc6c9862d00520fdca3f462d9afe33cc10b894d058235ea0e6c4a903b60774055862d00520fdc0e6462d842e240c6bd8cf3058235fa2b4c55f0aca0764039809500e201bc04980910a3e2bdc5548d591aaa0b04677437d8c160df2254c00f008202921bec03f0ddd09bea508e06839b364ca4b8d8e80af00fc305914a8057366c0158057039a09bc64e82cb0f9d073604181cd014a01e408683f7005645b46cd826f00ae0b2c1be844d1bb90df61378d7f00ae00ac6cd862d05960df42268e4319c6) (q (ReplayFast.packedGroup 6 0x46262c091889fff3ffc2198ffaa8e7160483950af874a08a4857466da8e619fc385866cab2f4ee48b5d16b03f156566bd916b192d4f8e17993e2ab270d441eb55918cb611b2ac7c0eb27b9563603b92e0ab170f040fe52e790ee1b6a5abc03116ad49d60a19274a5c70efc9714ce7874e339a676c58119d932461d08c908f930e5497343678f920d9a3d7c06b0f5d04b61f6812c90270eec409481f8782207a964c16b2591494e03a925299df0e64677558987762e6aabfc38f2afd08d6307823499c70ec467155478d92103caa384faab0f0ed41d883af174d56161cd8714ab07063c9024aad8b1e1644556405584660152ac0c019001e03724dcc52f0a6a26e2abfd3f703c94bee0a092faaafb163c2c8858b15bd55ee30d8418aaf3428489855778766325aabac78d1252030c1d282b306f63352835ccd512520dec835515587664552ab9c2c528f955c61e78386a0f733dc83d50dba1b616caab7c6490be909fe13f8672aa7b54f4209556d8fe60f5aab5c58f225d55a61c7912eaacf15842a984faaa6f54dc44e4f0f8cf63c3aab2c37306d20c82ab1c05d21113be62488ef8aac304840b0555b842a556aaafc3b5224107c61d381f09c77076471d555d871e0792aadc219055d51e61c89478a5f7135497d5559a1f21044893861b0649555e29b8bccaaab0ed4a1e553d80a654f2aa9c3a702ae01340f45551874e4a7c1918321042a4772aa7d18d0a39553610a821704e1552e0aa905aaa870854aa14af5877a2bd297dc2f525f51a1e2eb8686aa930ecc1ed5547829200a2aa2ce55079a47941034f29874a3ca289ec0492279550e10b826aaa83185c2084e838c2e3a0aa9fc043227a02ba02ac15100a9436e86d81f8a4bf1c1c179925eaa7b0e940268051215d54ee1d381d7220b426c8828386aa730b141608f88aa6f20742d9543d872250f498a5535910e44c2a99c591076654c62d990db03f554be66681faaa5b15440934e7d803239f2a95c5851a55547e053865d2a3d54a6a5f916b1c39549e00d800f02cd0b1e1de81d1058d5496679909729292b8e1da83b315c54fd6159804f27e953de86b81caa4470e743c688871252488c06194f6858f41bc3ec87e503ea0b1c19d5523a13e1c5aa90c2ed290d547e12682729b6716146d9551d81161e948a5551b8b0a07baa8cc07b21bd545e06d814b03d154561e6933728aa0682a89d295291d544611f804f039508be11780a104d51ace35982fca8030d240b581fca7870ee4a004e71872a15e49e1424f849e39c403d81c0949b073c0e88a4ca15307a435e81292151213e42787c2a11b42348ab550f8d924f8aa86c1790e251c8e1dd8722aa170e8474e46c18b4e4712145c39305160c3c18086c0a9670bb4a595509809e0ab237ec6b70df9541e1c887168dfb1b3c37e550585720cea358c6450d61521e13c83930ed551fe1cb8718862b175c30c9486860f0d4c18a42978f7a1dac1838296859f1e643ce876b0f8e0baca3f82ceaa070e8c9e054a3a9462e32a80c3571e7153fe1a88e86a9833db4847d4c1211d53f630c867ea9670e54a5994be8a8f151c0f154fb8dca4712a7cc6e70e5d0cf61a9833ca9ef19d415850b5a16a35eaa7ac6f1238953ce1ca94bf216a5102a52c3c12949527e1da949ea9e313e427d86c5082953be35e8577026a42a2391c5950e45533e84790850252533aa76d4bf2142351aa73c39d29cd53ae1ab93f71af553a611580a104e9539e44b889f1c9b530c72654e5842a085c13654e38dda1c0aa70d4e118f152ce09b94b2a9c31a4c5e954df85f20d22a6ec8850f160e548478309210949c61f79270a10f110431a9086a9b70d447c7539184da4e441394c758b2e31d2984c3cb2611536631d85f4a9af0dac1a4420b8792082a938c06b24e23542a6ac66304e5534e1e586e729a31cf439554cf8d6e41ca834c3c30e7a1b9c83454c3873a530a9c8c04528ad461e13287048e270eec36b91870f851b063f688910e25133ea3181872722255a1b1c61304790b5e17d86c1099d0b4e16b836305a55336376818f29974824a3d8522a993184c15854c78e32531635b86fea9871e34443908f06224212a20c137288153061899084a97f0e542bc813703c552f62bf8137284152ee3f994b9875e0f6270ec3b91c3952de31c86f2a96b1e340f152df80a64b7aa00c1790b2e0cf4a0081f8a96742d418a53ab8afe0e749d58928a9631b3c19e54af871a0a5aa56c38d053152ae191804f0641529e2ce83c103f133061e08cc0a8fb0f04a3e46598d3a10bc32c5499a932011418f4497892e4ebc89854a587b241c499654a38cf6319a8e1c6c92385528630a8680a93f4b6439053d3a8760f042ce93d2a9330c7ca49823aa337466c14d54978c321a02391c6d70e450a060ca8191005102ee05d8280a92b0e341ed533187924cc20adc6c90b0a056a95dc59d078241bc44992baa8630f2ca185493863e1874191549187920d1aa44c07d034138ee1798e3a82b7056c839548784da09d403890dea90b010c0b0547f84820d1aa3cc3b50e6a0f6aa37c73d266d514631e90dea89b0f1c39e9434a87b42341ed542fa11a4212a12c48b1ab150761e290748417169c0cc820aa82b1d6c44e474b8e96022a471c7990f3a1dac3e388e2a7571e549d55391a7220d22a01c5630aaa13e29fbd09707b1) (ReplayFast.packedGroup 6 0x1c243838d570d523da46f180691082107c6fc85030de618fc7b18df519fa128407e8de68d530afc12c8d571bb60dfc1bc8345203e195c42e90ed10ea15742b186a90c8a37e4290850d066e4a940568c148d531c441fb870b0e12085480385f51bbe18746fb86a91bf20cdc3518c1b8a1a1b6a354c7090e0e1aa4379471187ee1c2c3848707042a188431290070bea37e46ef861d0de637dc354c50309c606cc2a042bf84b2195c42c90cb057e188431486a91ed10afe131901f1b021a743848707057e306c91b832b18f61c4469cc6450a361bca388d1510d3a20ec91b832b0e121c1c38886f30c7e368a388c70b0e0e140c20f871098f7407c34e883b22a231ec7188e2d0ba2475470f4c7ba03e1a740478dac983709646be4b9d83721502354c25907ee011438587090aaa158c10a90070bea377c30e82311bee34e48088d2c857f0afc21686a88e23429c72f46a984b21aa215fc259057e1aa66c8806b1af9152662d84b918a10afe12c82bf0a9235f22e8c3f704ce1c2c38482150c82507c2fa45499b0a0cd46d642bf86fe0de412c834704c6407c6c0869d0e161c1c15f85490ba248cc16183771a391746385870719fa0b141bb8df48a9302ac5ce42bf84b2407c34e82bf048a35f215fc25904c636043858707057e37e416183771d210afe12c8d7d0156099c12c8263203e360415c82bf05860dfc1bc834701be106c32b885910c621d43839375183631ec38187010e621adc75e859925c6140c44b889b0db6221c3ac85d10b8e1aa4259876b0a9211ec1cd867d0e21407e13388570cae3662808c1bf023a4aba803c70b0e1208541fa861f0be93ffe30084e3091610127fdc3f71bd6389438585670e120e142ae83790aaa0dfc10a861f08ba1ac42fa8e85068e190419a8e7f05862e727c6c3f70e161c2410a8f8d0bea18843209265222639127c6c6190c3a3e34314925d1bed3e368e5923f1d153da631386291bc53d9e72d843b1ca53d8e34e92331bea12ac6f14f5b9cae38f421b8ca09e5f17f42fd8e489e5718d40e9907d00ad3c4e148914a9dd31cdca0b486d8bfa21b276fc3a303d13b6627186070d7d3b4628486310db508e63098265054a08e2163c3b307160bb41ea82c70fe13aee1d98591225d3ad63f98ea18f1a221c0b4908492170f1ca6848718b460f1410347e18066180c20547df852254722e6c3a5252a1a62280c4fd099a09bc27b854f27d909be03780430a01000e37c903d000609bc1308f8c84df09bc21786f920f61be437b9445085e09bc00193cd1dbe17342268eb48b9b41048038ed1206a44749888ffb1e5600c49c587a52641000e37c826f1f861be437b9445207a09bc217844d0866000c8f2890b1db2414413382690c0e138c7ff9011007e0c3c99087a30f521a7443986bf0b9a074c07e8f2e80071be481e844d00061f7c1338eb480071be437b9445207a09bc0018433089a414482b90271dd11f7e37c944504de10cc27187df1ffe3d9c18787e08fbf1be437b9445207a09bc00184e30c0e11343ef803f061e4c843f087a30f523da4750869d10e64c4413486bf1e263d6c2e681d28fbf1be4217863908523aea001c42f096a3b7c485826704c249dc8f2850310e211148208ffb203e3d8c3ef833300ce06cc3c08003271921c622290068fc306cc19983590fbe1f8434e88488fc31f843ef88710d3a45e2137c42f2b564124217863904dd56ae3868414a093341c82486f908823f42824c6f91d6940f621790178e1a18e4332490b921641242229034a023405c21990109dbf40f476884451dbd40f6229844d20794f3621984411da1242e20d843927992426484890b06a2241a025c265009556a60188088ab330a8c687553780ba0222025c2a3009520ae4158514a43b11ac90e517b8c6a45eaa22c6f91f654f3681e84332091407e80f90411ff63d8c80381b306660c3c1ac51798d7e1734980502fa2f20892813c07321e940961e682069d8f475c82f4aad876a1654a2294788e1b198432f8b2b0e1a1be437b86130c2219845568ec71642409459d86e5167e1cd47e150258a5614bc59e959926062cda80ec78d27713b1e76383ff0cc22cca763c70d0cc2184430986f7166e4c0c763500186aa27fa763c9ff2b3214ec59e470d8cc21c345864ec58a562ffa386c65f0cc21c345954eb98b1e54dca0b470dab521bdc30886f90cbe18343308aad0c722c847628eb9162e0d443868739279a2cf275cc661155a2c8437c86f70cbe183430886390dda1b9c59f87351d720c3c386d01f205e10cc226870c9d73184430686131ff63ffc800844d24ee3ae2762c661155a2c8430886f709fa1b3c762835106ae2c5c4ff86ed0dce053c59d8b3f14ba165439a9085213e505a762c6110dee4074219844d0dee197c31c902508523b12386c70d1d8e10a481355a98dee18443308aad166e1af45908b3307fe4074295835116761bb458b55a78e6e3012ad2c58109ed3ae675d870d1d71568e5c2867b18bd568651c8a0d019227a2acfc07104a5567608383e8955b1984308865f0dee2ab283dd07b0376113480f507b9da23b1c21981b31db247947504aadab365674599857b16562cdc59e84bd0a7614bc4ff8b3b19f61b942668aad15562cfc27b87330a9e41eaacecb2b0a6a2cf2acdc49d231556664ff8b370a66160427b84cd1675))))) (q (q (q (ReplayFast.packedGroup 6 0x339474582a30d0d219e6c282bf0c9a09cc1228d051a2621ac221886726cd21ae22181bb1ac200b466182a31cb237dc433886a9ac306ec6b29059054a17ec72c8df69a27344c696802f198a3592689c1bb0886017c8038d611a26110c0178d3f23ee353431f84a11a9135860dd8d6f020a35826b7c44300be344a6b2cdf1037617e482c4d61805a00bc65a4d5780ea1eba689d1bb0cad341612282bf0c9a09cc6c28c8f057e401c21f91f7195618fc3c2cca70956320425085c781fe327a122d0070c42187c1fa82bf0c9a09cc6c2870b0ace0e142ae83790aaa1c1c1bf82150b8e323c64d86b10c820d1c6558ca7066a33146158ca522ce215c34e86930489171e15f864d04e6171c3c28cc51cb51e162e38d85057e1934139861f07ea1c2c2b383850aba155410a86b1198a1e066f88feb00ba115c84445c79b0a171c42f876708ae4cd22e3d0070c42459a289c4571689109e383869b1c5a12ac07f8d0483530afc2898265084e32546ed8e251ab6017431481a91c62171c3c08e1b24ca217c3b381b119e11e0615f8c9504ca38942e386290e16159c1c2855d0aaa08541fa861f0d62387c4d282bf192a099471285c70c521e147178781054a472c71447858c5248fa3c0c55d042a0fd42aa870b0ace0e1430f86b11c3e3964699802f0819171e22784431c36387c322900683530afc2138c951bb601746ad851304ca38948d887b70d3a1d9c42b85c708ae36ec7178e591a6600bc0d445c78a2609942138e251bb6356c8d8869d10ae18a415291671c5114962488408884f144c13282bf0a4a171c3c08deb1ad20174319917f035e1edc3b38d131c7a00cc045842f1eb621fc17f842705c6515c11f8e810bae4d8c3c24427801e013c6a18427235d344e1328deb035e0b8c67f82ff10fd1e0628985250b8e33146898df10bf2115c3c04d138c4a171c8bf869d10ae459c6628d9c8f031894328878100ba22023c0c85f0ece215c3c08d57066e06bc28691c0998b1c2c6624c1b8e160dde38383768b8f099415f8ca1191e321c8d8869d10ae1ed441383350c5219442e38c1a998b0a94a4b45258a26099415f8525198a32846478c87195618a48fd86450d3a401c42b9143193133161fb870b0ace0e142ae8555042a33146f58d571bf2016c0d786450d62401c30e8ddf1bee344c6784cc5998a19147428d7523f606bc3db876708ae0232678c44f2681331602e83f70e161c2410a90070bea17dc30e8cc51ac218a402e82490caa35746b88cf110b135866628d691c7a3a040d780332449344e3b08cf1a19634f2662c457089a38f2292c51304ca0dfc1bc8345057e149480385d11d36344c6628ca1191e4b1c64c4cc59a2633c46624d138e121c1c6b48d751ac235747b486f30a06107c8e4886c99e30ccc0d78cf1107e47ec72b4cf18e121c1c3da87b70f061d9c8e0808b0a0600cc3798e4a998b37ac6ab8de31bbe06bc2fe936c8a4b0afc28982650c4214946f58c8f1aae378c2218d13035e110c0464c15a47e269666288568a4b0afc28982650a4a18fc7428cab1aea399422191fb035e26769bf87b68a4b0afc74d851306fe0de41a28525066635846b784ab19e2128407f8d648a4b15742b1851f0c4248dc34e885704ca149415f8e571cbe444c22b8c9a8a4b188491b869d10ae099415f8525190e35a46b78443222525ee39a8aac8a4b142c6134513857e09cc32e852486730ce42898c148a4b08541bf8379068a0afc13986130a4a1c2c38490070bea0fdc2e886630aba158c1fb852706fe0de41a2870712f626744d2892d8dae38c46fc83331ae917462e88c99088238d22e8c433089a326a292c70b0e12157438386390de651d42fa42bf84b2098c15f842f0ba2149470493b1125937960318de4925b0dfc1bc83450e12157438385630a3e1bcc31f8f63087e38146f18d611cbe0ccc4964f63887e387a704c5250ba20afc12c82671c123da42178711087e4cec70f8de31ac2399428691af1a7613d43804e098a4a0afc217855d0ac6148493c4c7b8896114471c4c1585862e8a292c525057e10bc60a91e507ee1744131825904ce1c2c38482150e0218742fa864108960de41bf83471c96377c70d8e011ec63912292c38304c6096460a90070c820afc21780450c3e14948f285d104ce0dc42288de7087647e41598c7a9bcf0de41bf83471cee38246f38e231ce63d8e19a892c98f7444411f4c15857e1744420c43f1b211c4621f844b1c691aa621d8e8a8ba3099c6cc42bf84ce0afc35485d11cad1aa615f8267203e1a7412c8deb04c638348a8870700d6476c8bd883b065631ec28190a51cfd1746133825904c60afc7068ffb07ee407c34e8e251bd61aa46b4870b0ace0e142ae8555042a174473f862f0586091438883350d623a12388ce3d0aaa158c30e8e8109ee138c5e545d1885a1742354c70b0e0e019c980883b0c421a7c73f42bfa03e1a7413182590e160de4383837f1b02195c42c90cb057e0d14354862924661c44384855d0e0e158c6ad8cf100da21046ba8c151ac2147c03586f3107618fc6b74c158e16159c1c2855d0aaa08541fb86450d62401c30c861d1aba35ac6b88fff1aca118419448418aba158c367833523ee14841228d6105864a9c6b7471180ce4c048d8883b1c5a429c71846a984b20dfc1bc82bf068a098c80f8d8122a2) (ReplayFast.packedGroup 6 0x1c241b8837f0e9e189c4d2861d26ae500c3668d8b0f9e0adc64283392931322e3498b3e86731c2c33f8338934b1d3c3138c8b0836093c0d487090aaa1c1c2b1821509ee3cbc4d28e490caa215c42e91510fc6471c6ae8d6f09ce34dc6b48473193234548cb8ca305fe392c281852d1c3634741ac85d7236d35be72485630aaa13dc12781a906e20dfc59384731ad234dc6b78e1a934b1d3c3e785630aaa13dc313824f1aea138c2728ca91a9635a48a189a51ae135d62b1855509ee06a459b4d6f86460c44584474f99163662003c1b90a12001c3a74d69808a0dc42aa81bf227e040c0f74d6583664b526b0c32b0a06159268fc05f005e06d40454d1d8d3a1c2c3848707121e2cb42fa86470c7e377c72286931aa1345659386bd160d344e1a3914c9a2337ac367837906fe38941a38335162d341638587072481322e6458cfd8c2606a43858709042a33d632d891d0be9322e0d48613243e368c67a80ff0352322c31e824f19f934063498c5c99fb360457b8d7c99eb06a4309921f19e92bde1618af699eb368c2558cf486730e0c1b88338997b196c2fa4c8b83524dca127c24f1a0a36442208c8a993f327c64d84531ca5327e2208439193d149e2aa856319790ce608181070565093e682824f067201b4383869b0a4e394c68684a51cbd149e383869b0a4e3444678c4a11a39149e383869b0956128c73943399a0a06a41c183710206041c6c88339086a362c687843b05650ce6682824f00da01c40378103020e36441c1801f06e20ce46b48d0b056610ec2198d5c867336443858709042a0ce46f58cfd0c2617d431b84ab1be90ce66c883790e161c242ae837f0ac608546788d151a02184c2fa86390c6e0d3c2938d1f06723472678cd910e161c2410a8d990c2617d431b84ab1b45093e682842f0352093c1fa85dd0bca1c443328e57086638f2127c3830ace093c689810301fa0302127c1a9008a10bc05781a71a0a0e0c1b8837f0ac6085401481151ac2344c08180fd1aca0bfca9f812703025264159824f087635bc6f18cd31a1a38d469d820f00c60fb46784d6f8866333c6848ddf1c0234dc01a80b3041e0b049384d13885e06a402280af1a0a15542b18d1325be2aa499d4d619a0a10bc08390f91a27344c22284331ca5344e71a84391c7134162178d051a2634e46b0810721f231ea6b0c42f1a0a344c0d4804500e602bc1fb83830ace08546b0810301fa03040148d6525f649e26b2c1a907060dc411b823d0c320aca6b0cd3918f634e41fb870b0ace0e142ae8555042a187c80389870d6219042288de69a870b0c5804d3990ce3662682cd0510ce10bc22b90f91c790f8e43382150c3e261c6f581a907c6343a689cd05193210bc87c42bf994e323c15f8c929a0b112c433842f089a328403992fd0352219c2268ca1085e01cc02283f7042a261c11e8deb1a0a11147354d05841e0bfc05781a707da0e0c2b380fd0206345466c80c100c600a4a9f81151a8633c6272813c90cf08543098244857f0b0c57941a983520afc21790e110cd0afe15f886790ce364215fccf1057e06a412d8215130e18746cc88811b4d33c66c588670352085430f89871b2132b6324807f08ee43a2623c0332291261e385870907ee55ba15fc2bf1915219e15f88671915244662386931759219e43381a904b63662433c4430cae06a443390070c8e215c8a891971b590aae18e82aa86871c24383864706861bca440d2a31a7921ae2288c9e8b8f194c913953687c7401c3208e7f050601743bf8e0c835306a41f18d988a27396438043e38cba0854309824504ca171c6c282bf0e161c2480385f50a2638d401985d110d638141b883790df2198c1f189111ccd21ae6f18e650f6f45fc3c2c7b70ece2d12289c513086e198c4d045138a26392c700837106f21be433183e31c9e174448845138a26377a2e3c1a91b0a0afc10a8ca104ca184c32e9007048a1c2c38485f50b8e32ac2e88c9306e20de437c866307c6244465645c7991e144e1bc837f0d9e0cd41a38986848b1c2c38483f729b106a66c281a9057e193413982450a26323c64c878500c6320431482bf0b8e0afc6e680f718fd1e1615f8785193618a4384870726ca215c34e808f246e32ac1958d388f0b0afc43685fd086a01ac4408cab0c521c1c42b869d22a248dc20f832b0a0642943c24513848a144c433c7cf1b15144e12282bf0c9a09cc6c281a9042a144c6ef805d10ce45fc34e885708ae18a48e58cc51c81219e71a87090e0e392c433851b0c8a47942fb86f3085e4a72289cd85035217f4227886b1a0a144c86588590caa4d9c7b4842d1bf1144e6c2886b089e17f4289876710be4d9c678451380663614435851319e1341622785fd0c4a195442c885721961a748bf8cf19a7a37da435c44f0bfa1c2430e886b0c4a195442c885710be432c34e876723c245fc26c86cd063a51a4696486b8c3a113c2fe870b0ace1c241c2855d0aaa085467883f70bea1ac4310865510b2217c865876723c221ac26c831d0d9933c622785fd0066378c9b3885f0ece144a435cdf91a9a01740da8cf090cf1c2c2b383850aba15547258e3507ee1ac2122cd85057e193413982451a0a21ac4338d130bf217ec6628e8a9a2700b40dd905890d7344c27a934a90cf361415f864d04e6341443581bb10cd21ae80385f90bf6)) (q (ReplayFast.packedGroup 6 0x2240168403131a32e219cc64d00d2001c80381a9049e18fc19c805f0e8e37c44c6869f268d1d1e003805f200e18fc034874f049e1d1ca9b474f8c9a093c0d4869f131a3fac8448e288e8f093c94c469f849e00b43a34339800e401c31f824f191e32ac0359089192901a600390070c3e06a410a83390e9e1a7c44080691935220664989870c82323c6a18ca680d306a4003824f200e0ce448c869f194217e4310870708362be464788810c7e194c655806910ad2be619c869f000e187c1fa870b0e1245cc432469f89fe06a40038d0f0cea0e0c1b8874f05661a7c07a890e8d3f2be434f8e5e95f3001c4d2c45d21f11a7e3a786750352001c687838306e20acc003874508ba1a7a48cc0070672401c43386371a0e2202487c4a319e11d3e19c8007200e43e43a7846910ce18dc440cc9b10cb1284653474f800e12d49a581a92b3243e496f83f50706159c2aa8563042a1d3c23a80fb012a0304aa3485b8352444496f474f800e4d2c0d492df0c3e0fd43858567070a15742aa82150d6244423a3ccd9198633a4ab18cca8cb750549714339800e12d40d490f90672401c30f83f5042a196c041870b0ace0e142ae855508ea261c3588d111d090ce619c8745a1f2001a30ec4b916650ce62ae800707ea085430f85550e16159c1c28083096a193423a86b103524b7c888934a800f1d3c25a800701061d1c4338cad0c3a1d1c43380070e9e093c19c87450bf2216c7008ddf00ba2224489485b8e9e187412780070e8e219c3a28c47219621647c643398c3a1d1c43380070e9e093c19c87459c7a37ac019860309160dde02e840910021da404443398c3a001c3a7824f03521c2c38387451bbe378442b869d06ee123c6678e2101ee175c6848d6306711d1612780070c3a1d3c9518c468c3b1d1c43383f7000e093c3858709042a328c7208e7b00661d1474486410bea1874745885b1be218a402e8c7c8b8f18a42e3485b99461d1c3a28e890352243a3a2cca31c821d1c4338e7b000e0854311885b1be2261c30e87451d15216e651874f06ee39042468cdd0e8e219c73d85fd000e00cc127805d262e222468c80f71c211fe616186f686ef001c041874710ce1d3c25a8477049e06a459240078e9e001c1c18371042a0ddc30988671c6a326c685885b1946396c159848b0ff2397c34fc0f50d3d1fe638587090ff1216e1bb800710ce326c68582831c6a184c3a7824f035208546628e211cb6334c301848b0a4a1ff4432870b0e1247d472f87f98c6e26cc2fa4377800e0ddc6c8469f894a34321bbc881134a0ddc6518ca486ef1a7c651870b06ee3a2234fc24f042a1fe47208619198a1a7c4c38e010506377c161885a8ff3188c3a7824f035217f432788592196498c3fc8af9197a4d5c48c4af9849e188c3a785fd0c9e21648659263035208548ad800115f2263430c8cc5130e331c0e68cc295f3337407a84a51a31269644083f70e9e06a43858709042a39ec71e898d0c32331466c89870bea38342468deb0c8239fc1618af89103362c440874e921f01fc8b44881891606a4599474f8e9e001c4408e57000e33f4309824f03521c2c3848215122e243c2fa49179c3e0de41bf86390c7a39946898de29103219c6cc874f800e1d3c4408e351227306c72248818e9e36544408007049e06a42aa85631226195c42c90cb0ff234ec9ab8e6109ee3472489c9131836329a489c4612492368a440c8810106193412781a908e62caa440c74f18360fdc12781a90e161c2410a88810c3a4d5c2fa8d490c4242b2440c8811d1d1d3e0d48707167e06a49ce4747800e364237bc05d26251b46949915a8d3f1c2ca4b44ff8e0e1a6a19cc69f1c89001e12781a91656001c6584069a2a21a741f7820f23b645ec36886d70e8e19dc59a4007800e0ce412781a9042a184c67e8e390e161c2448785f50c6e12847224007849e06a43858709042a1d3c48b8613000e122c4898b24800f245c309806902520ce412781a909fe500c38486cd0dee0bfc73b8e2309ca001a27fc1290aaa158c27f8e7509d22cda48bc3390836093c0d4846d16551d3e19c870b0e9e53f4737474f80d204a419c841b049e06a43858709042a500c3a7861d09ca2c9c48b89a48e9f01a409494030672106c12781a90e9e193423684e5164d1d3e034812928060ce420d824f03521d3c65e84e9164e11b46518ce08e9f06a42468b2f09d22c447404069835215542b1874f26ae13dc0344cbd83523a2c4c68ce49227244c65e406980d21d3c19c81a926ae39d468ec4e3166d149601c852499471c2ca7e406983521d3c9ab870b1946122c03486130cfe338630981a90e161c2410a8e8b1c1e17d431b8cb989423a22201c4a119c101a6246848b0352093c6588b270802100c0348cb919b2522c63f4cb9835232e2034c1a9049e09bc0348cb9931a3672034cccb19b201a465c4cb18672106c236406980d209242508cb119864da46704cb1894632c2588ce2f0352244c385870906f20dfc10a86130bea18f431c83471bee3a5419a8b10994706a419c8913049e2c9420d870b0e1208542368613197924666a2898d19691d3e19c841b049e06a41b8837f042a500c3a7861d0c26524c6a5846d1a291d3e20d870b0e1215742b1874f0a3a3534284891916522696ac885f48e9f34fc38587070942429c6a443398352) (q (ReplayFast.packedGroup 6 0x38acabb4caf873e502a650c3cd28bd31f617983cb195d311e21b8eac938f02a40e549b9a12e078a4dbc391264526ce11483248bcb1794623891c935b221c6a349a187964d824a2c0a9288525063a186fe921f05ac82e48d78b1e3ba23dac6f91ca917ce133823c8bdf13048de401f8be61ed42f585ef0bba007c4d0866319e922fe82a904f09463cc245dc9b722622512437c59f0a391ed61fb83f50bca130423647558d9a1c1234ac9b30cf625022f2c01f134109562cf851e803f007c487886f18fa17942ee89ad243a47c200fc7550a5e007c4dc8255121e345c46b87b5087e10cc437869518f91d5600f8ca1138d1a562f285dd07ea3ee4274921d278d095612a88bf0a66271a12ac52f0a7622ea00fc3fb121e1ed421f843318fa10bc2f585e5003e005c1fa869504aa02bc9dd87310ea924161e2935c84ab31f443781070f6a10fc219842f0bca17741fb801f07ea560c053866504aa403481f900505862412650c41d0f6b243c3da8c7d10de10bc2f285dd093a3282661d0131fee0a547834ca384ce1992487c997198610fc4878ca30e620fd43aac7551f71330e1fa890f07ee3ed2487cca30e6210cc4874ca18cca029c6504cbd9f460f4c7c84ca399460fdc7e883f508663f0a65cc5a31963160c2de4ca390de31f41fb8ca31f4a0fd42198fa299470f4c65889ad935a1ed61fb87b5194526b61fa8433135932c62f285dd07ea487465884331f2132c61fb8f9290df21bc1fb8433088a3f12437c3f707ea21bc7db4cad932e1cdc4f04ca387ee0fd47da4ca18bd617942ee85ef224a14ec46249bb85c624d24dcc9b9138e14ac4dd43fb8b4a0fea63ec3f518fa1104640c4331d4d31f61fb8ea907ea0fdc2268fb4964f16441dc90da962316343f549c38dea14724d4c4a11fdd13a627483f707ea1d544d48fb5135b10fc7dc49a989d210cc274890f87ee1d543dac44b1f8d1d5621785e50bba0fdc3da890f1fa2199437d80031f9a3f3c7d286a3089a3aa41338f6f061e1d52487c4330f6b10bc2f285dd07ee0fd47e18fb50cca1bec0018fbf1f823e8c351863108823a9c1308f8100d60cd43da923690df10e47da47b58f6a209c7684867889e4eda42dd57919e51fe635284cb899621ba274c7f910b6270c43384e891070bcc66a47cd85c608a415844e989d22c421fdc3f707f61f32274c4e90ff2220c423878d110e24a42488e689107220c2bf83de89d3220c2bf84e90b6616244d644e98ff20fd442384e9121e26a24d6c3f707f616cc2c5858f135a1f344db47f991061fe42bf83f5164e243c42383df16212c9e59389c2988f0fdc1fa8663015a11ca593c8830afe2c9c2c685b3108e2cbe3c688872772139c8424b2791062c443fccb270ff20fd42da85b71b1636248484b2787ea3eda441c88313412c961da83d8910724645928b1103be009c00b886702c20fd44d989c3118a220c8a74b25896a0fd41fb80a908dd2c462f585e50bba17bc8924af9891e3eea52cc39d0f1a221c9938928923312e44d9490f8f1a221c72393b891071234245886489d31e3444393b909d24212433c3f507f6160443384f911031adc094921890cf0fd41fd95a490cb4a5c734485b89c6139490c47f987ea3f0a020c041217d1f7e30287de8eff189415b47558c1200fc8178ed88e8f04d40988a588e8b016c01881af01151bde24687548d630ac45bb469f8c06149227fc4ff1e9e14347e744ff8a1614247ab44f189e23cec2718f4489e3139c2728fbe884f128c79343398c0a3c4a0d4c1a91fa610fc7e241a988a210e47e341498c2a104427884ed0cda16d42614069807e102a003c0691b2a06a400392df02921b2427f4149800e05249a5424f8c8e1c020a4c007200e06a496f82ff049e13643a2846708ca11640a48c951c4a38bc70f85fb00be0ce4718863f0c8e38b46ed8883084e37f215fd1c71ab50526003874508b21194233837103524b7c1bf83230292055426c90070c42093c15f863f0c8e366434f8ca91936329c64785fb1aca12ac6438d5719011a7e0dd89fe857f001c3a2846510b501a600382bf200e18fc3228069194632e472d42bf89fe0afc326885b000d149e1ce90991cd113fe9a58006880716ec3a143e39cbe142474843398d4647548c186be857f0afc003833908d2366219cc2bf1a72001c80381a925be014c127837906fe4cec19c8e571c3e18e431e8e65068e378c19a8c188673149c0aa80af00da13fc48742bf8672001c803861f07ea06a43858567070a15741bc855506fe085420183e3193632544c386b10c82323c1a38cab066a0afa1f1c339000e401c1f186491b210f8e20183390352001c6878283200e1a7c1f18e571c0a378c31b805d0efe397a34fc403067201a400390070c42093c0d48747131a1a7c6698e051c3e378c01686f700ba42241618e650c7e397a34fc64d000e401c310861f07ea093c3858567070a15742aa82150d62190434f87811bfa38b43fc8dda8f03195c3a7c85f0ece4cd23a3c1a9000e343c14190071cb638446f8864100ba1dfc7444403867201a4003861f07ea06a43858567070a15742aa82152206396c6528e2910ce261c35887811cf50ce620d84b5000e401c19c863d08ea1d1219cc3390e0e1a6c003861f0352093c3858709042a128473f8cf516550ce619c886500d206a4127805f2532) (ReplayFast.packedGroup 6 0x159c2ae83790aaa158c31e81012686355433282b50692184413784f70626430c1668e4119ba17442718e8a8ba32d4453c80c917e90b365aa867b17f109166cc8db102ca001c1b8855506fe158c1228c95191a0b3480b86fb064232a418783e30c7a199430884f7293a32621f1ccab192a0de41bf8c8f068e12c2166c25f059a1bec65442cd991e001c6468c950e161c241b8837906fe1adc1878321059a1be465542cd802e1b3c19a834712c2357a122cd9902ca36c41f1825f000e174412288cf0f4a374a122c0071b6a36f41bc837f08a611342208f711b8237149888c1b0c221be41228cf91b9e0d1c6ea82cd066a252a3d2c0071b6a01746de85670aba15542b193711b8218443d2927323ee1be46ea47a5800e36d46de837906fe1be412283471baa0cd44bb45d19b3205946d883e304be00c42e888cf0df21edc43f8e310f4a37e243fc031122e1be43db800706fe0dc41908d8503762594187887e8f6f38bc6fb87b71d2925966fb830f270e25946ef86110489245e6c28031122e39846f187a5a6421e945a249178062017c5ab87610ebe43dc8a8932123aa1be474a48cf9b321bec6d845d1919e36646d883e30cc21c2431d870b13350f8e0038d79202e00c42e8861123ce487c33283e3119f11046c843e386fe0de431e83470ac6157428e8707165a245c5948b0f0dae0f8c7188df9195a06ec84345d18df6001c1bf837106422d346d3830f161905966cc81650e1236c446786fb000e1c2c1c183710aaa158c6dc85d10c22183427b82af15ee385c6638c931c02138c2268bea95ef158c2aa84f7000e2bdc5a68c9f1ba637042268d14969b158c2aa84f71c5e2d3468a4c9f993e0a447208e8b089a4e1a64fcaeb15d20c3c2268e4895ef001c64a8c8d1b96520465445d18e121c2c6dc85d10bce19922e8c0170e121c2c6dc921f0df209142fa863d0ba234fc73c8d3f0e121c2c6dc8af7193e4cbc653ccbf15e12bde384870b1b721c1c5de89171a02329a2e8d21f119e1bec38585d10cfe0e0c0038371055e2fc46638aeb15ee35ba6dcc0172a86357a5a6ce1b089a3252467c00706e20dfc46741659b3236c4003837106fe0594467c6fb064105966d88d99119e341c03786fb02ca158c2aa84f71b16369c2718beb086643cc6c848cf9b6205941bc837107c215742aa87070ac61be429087430b7636e45ff85630df6155427b800707060dc446782af169a040c65f4b4d969a14ac5a848cf8e16233a6dcd32f1a7e10ec65f8b549ab70d54a52416585fe1bec18980430aaa158c37c8d5b037e04740b28d0709ed356e37d837906fe0d2470980071ab634a46bc4d5b8ac61574290837f06f20d246ad8ddb293638c2694c30f1b4d331e0038dfd1b720c3c70b4313800e0c4c6de8dd3062234a2189d15f061e0c4c6994cbf800e32fc6dc8cc7052a3842709c63d04c24d0a6afc65d24251fee0038dd5061a3532203cd5f0ff6101a201c06f015e041c17384029c1f425ca3c4e0d80ba56a2704d4870fe521ae22b886a9beb54d43f94df18aaa158c93e4dcb800e32341488ca4997f001c6f88cbf1b9537c6148828f19b934fe003838306e20ab49228d3e9b13001c6bc47d78c0600fc14887d6997f0a4c65f4af795d636241488af71be136262b1855509ee001c6da8d8905862eda653c00707060dc415785630aba147470a8ca707c635bc2208b729bcf2f3c3498c769b4734045de4d6f800e373c1488e88995b1c1c3498b2c964b186c4c3499b933643a24f0c357118927661bd836d063d253e147894e92bf005c06a92289243033c0af4919802646d2468c4bb18a117965c38537141d005e2f2801691774b8c83691348d2b14443f544e991264b8a1fdc38b06ae0f6200bc0171add007e2d08726802f24641fd801f195a1a544228847109a224c44387f709d215c44af92e3072222ec98a910b0e2e005c35b82db0cea24d449044e991a213a234ac3fb003e32b42c685ab0ae216cc3a18694932f0e3c5924919803e265a47bcfa7036a3cfa46ec2e526a10fd606f8da2803f0fd417293c711ba007c4ec88f707f6278246ec3f5003e27642b685731a56237247bcdf511ee007c4ec85911232379a468d2e311a137d61e283f51bd70b9484e4de78b66211444992e312bd37861e1931c9b773e2c7f782cd1e4d368ea9c8f7e923b036415645dd82de2c9a1fbc73322610fd600f85dd09860fdc1fa8da308e602ac48e4da38cc624726cec3c1192d36561e387288d2b52341fb8fd109423fc22f5c3a327b517762f585dd0d06246434a8fd49233007c48c89d89b13001c6e084e31ba534fe1c18d3e9b03427c8984d7587a63eaa6b7c01f13b135a639b955e9ac73a1cabb423f847e09d21bec29106f93576a91943a9aaf030c0874d49891a122c77e4d439f6e3be47ea4d3f800e0aba46fc39905260792274c4e911bd27361d183e0918b55dc838893887f717941fd88c50a62273269cc573071e3aea69bc57107223aea3dac7b5227534661e38d1891a313a44684d1d88863b2a68cc73d284d344ea8a90249a2310742564d0d8e724c52684c4b90b6533f61e6945499eb0ef4aca4cf1a26a11ec07584b927b933a63648e12999f1a6489d40278d7a3d1200bc027002e0ea46674ce185ba336613c80eb21f9333e06c952b02ca07a2665c16f1e6533162cd81d1098e)))) (q (q (ReplayFast.packedGroup 6 0x1b9c381413da77204f449447258b3e495a388c0b90909005e00b90768e17005caa84709802e3ca2375c017253d1aa600b94f68c4b005c88245f7802e54ea2fac017227917ce00b953e8ba3005c8ee4281802e0a022b3c01724a9158e00b8cea8abb005c4814555802e1baa29fc01728d914f600b90d68a4b005c86c4519802e503a285c0171bd112c600b9252883f005c8c04417802e17d2014c0170051100e2249424870b18a402e85ff00620e1491b840301160d4c9669366880717fc43043858c520dfe2ff923a868b43a42f08484868743a487585e10a321054aa08011090a445a127c5a50dca1c9a124c073249d091602285f282cb05946408ea882cb11342208fb48293011c20940698292438400b80690492052410b81650c9a001c38585670e1215742aa8563048a49cc313824f0c8e17d42fb919910ae45448e3918d1aa5093e00b85630ace001c2ae855524e6093c38587090e0e147462c87010c3645cc4218dce857f463428f424f800e140c284850b1baa0d0c6a94245802e05940a480690492085c003870b0e120dc42ae870706fe158c2ff82450c3641fc2fa831f0c42191c32a851d10b243dc1278b0717e62fb4112824d00762f6436b8d4c849f005c0b285ff02920924384870b042e01a4122861b0bea188432a885d21da215c8a8885921ee001c1bf837120fe0c7c36684d90ac61574323851d0d6e1c1c12782bf23aa14240008c590a7a20f42b8958517720c4e2748884857f387c1868d3a849f1fec7184245802e05940a48069042e19343858709048a185c12785f4848b05942ff8149049219341228e291cb63a2c3139199061e216442b90f722a21c0411291c7000235ac20f850306850916003837f06e20c840b285ff029201a412482bf048a0c4c313919900a2216442b885f21ee45443b38223238e361400b8217061e2d5c6728d71195201ec08e81bf124200a215fc00706fe0dc4190824917e101a612481651b620e146c48d8b00d2387c31385ff0f9e466415b8c9510b2215c69983e322a20afa034c5ff270e0d1420b87cf1cc2100c01f85ff0e12432c87b80691ab2015c11284d905fe1b3430a867b1cb5105e2ff8709193632a46ec919905fe216486590f700d2356402b84d90d9a185433d8ca4868b0d146c8440390b2320c37a8e64868b4bac9c385ff0e12189c6ec919905fe216442b90cb22a201a48e384d9082e352c37a84030d9a040430a8344882f0f8c6a744038e12352c65a86cd0a4a18546a243e3823a06fc0218724870b43840a443459a8a34c46a686250fad09260a48165068a059412481488707188c43f424984921adc00385fb08ae10fc22890e11b8a174464d8e530876396c6828e5f0c46459c42c90f704460884669829102023812124c21704923d8c717844b130e186c70d424988ae092410b843f08a2112c1c2838307c6100c4c38f670e21100e30d86151c810f8e73a86a91c910e16225843f042e0e144c389130c36306c7474385802e1c2c38487111cc2397c30d9172870710fc003862321c21c447308dc520fe34ec8b390fb22890d1687087108493085c654843f0896326c5928c98829305943268db1000e0e0c1c2837106fe0924138840310d60f8c20b834508ae3234654844b1932186c83f814923f20c7c6428ca518fe0ad4186829515d1105e22b8c9487c7115c6474345800e0dfc1b886b706421934138837908ae3234187843f07c6326c8f28345190e0ccc582440382ca1934003824904e22caa1acc7f7069b0d44a5c424982ca19346d88007049209b42018b2b06b215742b18417069a4ec428f434d869a210220bc64d0e02011c83f8df0880736c40b2824906b2001c326826d0e160e0c1b884030dea105c63d8103055a528465344178e0e2cb41bc837f068a2c3c2ae85630a4224b4594440386f20dfc6d8816504920d641a280070c9a09b41b885550ac60c8427b8403161e34547178df7066635c2201c1650c9a1c4403987b686b3001c326826d06e215541bf856304de0c7c1ac84f908060c4c5838b090e2247942584403800e0e0c1b8870906fe09bc18f85630aaa0d6427c86cd0c2a0abc2eb806f0aba0de438383e10e8616ec08190e9197e1c44575435984de011c6f8424982ca36c42ae85550e0e1e946c485ff0492100c37a83591bf2376c6968625228a06e415b87a921ee4b946ef90ed10b20f44023861b0caa1d0c20b843f0b5613646f188cf0a7d0d666c285550e0e157412484031b12349431485ff228a06e418682b70f5243dc3f1885906b24d9c19a84510dea39dc725843b22ce3faa124cd7d1b1236146a785ff0aba158c199806723f6370c12487b1087e43dc8a286f50a42362c83f92791a75233e2818ebc8f4b05943268db10aba155438387a508060c4c38091e5119d100e02181bf0805233e0b28db10f4a001c1bf837106422fc42ae85550e0e1c440238403037e37c243fd0f710b2459a3d2c1650f4a01cc32687b7a49a1c023d2c165108236446c28d7d10f6353a2e8c43f048905966d88d990df605946c48d291b090916730830f1c3d05966cc82451a0e0dfc6cc8db102ca091413486f90df617440038371064215542b184f717fa12c61bf8379068e001c1b883210f4a138c7178df709623a523d2c37f06f20d1c70d8ddf0962392a2e8c00706fe0dc419082690706) (q (ReplayFast.packedGroup 6 0x24f2469c8d307660e4448483db1a4b0b6c48d8d15814e550a484c731116233e43d4896f0b42260c9df82ed06a253cc4df48d38fe21fcc83788931a2a234c39888b10f5225bc1a8898291a725bc1e88351298624244ee873b12421ea44694909842e529c66f816b0d9e07241a580a71211346e71994a69a2b1fcc3c68d150e6222c467c896f0b4252fc9df89be9a2b08547b687f3110e1e343f8906f07223ecc39d896f13ba351c84794a7137e23640b58d05829e0712680c581284533e639888b112422362675d2232975339678a81c699b7221c3c6839719b5337636b93c299b7530c8478ff8938b23544cd89c499a71cec67e4ccd87660ed447c4cc985da53ca1a7c21704360f240cc86ed069d331e331870099270ed439a89ac91631cd44ee48ab861e48622dcc5810b71228645588a111621af4a768c930e621cd445687a9118d32fe0c7920895db1dac5764cb5872a53aa656c45d0a3932ae2d294fa92c7258c1a983511161258e455835512c532a600a802504360854190831f0d920582653c21704361bb41a34ca5837e46724edc30d228a06e488448cd91f241744ed48a79256229c09888cc993f1a0464c4c9b89423c7264ccc951eea0a3c7cc4c95852a0a4c7b5433d85da0cf2649c35129650286050822b04d5323e31d922e991b16ac9aa8a38990b33340fc4c5999d243e49814b518032003c6424aeb82aa51ca574c5770fcd2b1e1d882dd2a4925de608873918522b1c4b28c270b2e1cec2d081f1150a073c9df8b5118461e848df8c1e92cb1cec2d086e515d2508c2e085510a3a148403e83fd8982491a1f3d1770f1507c64b2897703e228ac9f58bdd28a6308c6a3888f103a0ff461485710b1a31642d941f192ca25dc1f38c11191a308c0f88bdd191e0ea45b08aeb12ca1fcc4439131183d323e4bb8c8d2a36308a646c3fd0a6e30a24bbcba507ce30444bb82dd01b22d824bbc3fd1852307c2b783e718220ec406c8b61071a25dc61587370b1e12e4897497792ee2b1c1fe8c29254203e407b84b91f292ee62b783b30e722d3633d8bea92ef0f9c6088977183e03645b0867b177125de1fe8c2907ce30446958739183e2d844bb8b07aa6a211a4bbc3fd185215bc2c88d0892cb0ff461483e70e7230424a5c16b03e91c3e16e915687fb160c1fe942318550ff62c183fd14560f9c608871b12ee1c3c6138965158e47a4260894a8e1f0f9c608858307fa25dc5a693f916c2167c60f9131111a2044583870f184525de2de85a30b3e25da1fec3fd169b1cc41f38c1112421cd461543fda7f22d842c18b4d1846514c0a780c3183e15ec898867b08f622344088499093612d41fe92ee990f1cec4904c858b46159c0788204969b511c5ee93f916c2160c6a3888d10222d3458385a3158d2d362c193f916c2511c5ee8d47111a20446428c27110a15dc5a68c1e990b167c5834b4d8b360744263941287cf2d345d28c851856345c61183e7190e4fac6418bdc990f2e946428c2b183e0f9c06c8b61062644c2642c73d19092d365158b4d0b061614614853718452d3664283e7190e30a46958c1f16c215bc39e8c2b2262223c40e8b4c990f1d04642d3bb162d320e1898d4698f719ec7f643e78e620f9c1e38c2b0e664f9c61443e78e620e8c5d28c1f18f62b1c1f382e516c21a1433d8c8318521cfc7ac8c2b0d3603dc34980eb1e61320e3998d19185531fe077801698f7260c4388c7b185121c61d185831eb221c41ee4c7b98f628ac1e283a3130631fc6118c810b4e14c46134c81a0ea4e842b14c7f98f614dc5154c7b874607b467d8c230a52309a62cc4b9183d306e2b885b297e713540c9852090e321c44218d1a97d70e44a0383da97b31cdc1fd4bb98ada160c6148c1f0972163439c839121a52d4689a8ba4969b163c68449b9871e26e44cb4b2d8f1a221ca674b258252407227bc4fb19b613da587c66322212c26349912089d313a43f84b078aee16ec25a84c1183e306423d867b160b0ffc24949ad87160d5c1ec89ad0fe51c3e1e884cd0e1e28ac0a7922d1b661bd436291a7158e2c143a1872523664ccc8d44b05899a169439d8b050a4230a4442816b15ef41bc82e470f82b62f741ab87310e1e30ac58288910fee2bae1fd880f87622e92387c4cd07220f44398871b076a1d0c1ec859f0fe21fcc67b8887158e47a438786b715d64c52387c1d70b3e13346c2856b08f212d41c883d90fe6221c40784f71f5e2bdc1fe8fab183e1c3c898849516c2030c3c94b05899a169439d86e50a3a30a42b88d0d0d6e41cc27b870102b24c3257bc39107b21fcc44386750e2e2bae2bd8c1e95d316943934977958e28ac613817112ed266e1da838b0afe1cd4a7549778b3a0f040fc87990f1a25dc611852d27de309c54289878b3e32c24bbc59d078207e43cf889d20de1fc439a839119be0f6436783570dfe1b245ee496598561d044b2852d184525963988c112aee1e7c44e8cdf0d9e0e444f08bdd22222c5c331894b8a663062496d58f226924862c19438922f1124203491396421cd459f4903a3b64e146a848cfa6421a8c3d188750db521fe2d0869a8133028c04c802890d700e42054377806611241bb486185260332421c0b70092005a420c44d26691fee83a87cf86d207ba3dbcb3d0e722c823d4c6e719911e9603c90ea8d5b1ab488b86cc8e07) (ReplayFast.packedGroup 6 0x1c1268ac4cd28e11f3e10282030a9e1f3a689c013001e06820bec117066e06ac0be4d0d81520722675c5a519d527861c589e091a312e44684cf9873e4f02433c44710cd33ae0c794f499cb188c8b349638dce258a5f9c5a717e5338e1e1910e99b71674ac54a8583e22a123d4c73b0f5109163098244999f11849244365876e0d9214bc393052d0a2e14a828a999b0e74a6748e3876e238a665d3a121250d9e3fa8366825b00f409648138b2a204a40fc1d1103d32a612092c8994f5504a9e43158c1a0c5264fc39d2881326639a8ce2992b00dc9c04c7f8b52551211ac60d04692c963f883fa95eb0f1c39e945493ab473c63f92a0939f134427c49bfa606343c67449af87662bd249ed17710890d3e49e834f0bda177c16d83a1137d258643288d8869f24f44c982db042a086448e896111b20e941a7498391b2085416d89af069f25bc4e7872713aa0d3c4c149cf871e33aa4e4c57b2a0d24761d4891c938b51f4162943a92ff1a4c7f849618bda177c4df4957806e438c8a5493b9fae3ef42458fe6926313048c243f587ea3dfc79282c31e2d247e2be957e920f17b42f38cce91f30ecca7f8e1c919b0e3c7634737876a1cdcab548c78e4e264a458c38f0afa078a1a7c8d912de0054012834f034e0d5c098815f1e710d3e1a7873912de23641c78217042a233447c8ccd197e231c69487f3116123e61e58ca6919b085c10d88cd0dce2582466c34f0e7223644b78727071e333448388c7119a0f6c16d8d15123d233647c957d199a1ce42b9838f042a1fc43f987f520de1e34443881d119a07ec82f908f0b6605ac06f8129096a3392483c73912de23641a78ccd0e4e0f4410a88b10fe61d0c66d48b18e72539c46b86cf071e085c1ec94c306961e640b5905d11e50d3e39c896f11b222c41e4834f120e24c4367893b118e0ed4a7388d69277266c29889ce9263085c10d8346920f0f2410b821b26b522c610b821b12ad228635b89068e4f24ec46c83d11142167c39383d111620e9446a897e916322c4498497f842a25fc4ee47278e761b9439349af874a24c249dc93b0e76168446c89af138a1cb42f685e70d3127161e888a10e761684a188369042a086c18f812927721e2c837898311e638744e449af9276179c39d913b0bda1a624bfc7350afe5554a3c86b70fe62c94192493b93ba24ec46c496ba5c6256a49dc73507a2228410a8931074a24ec35b832502524ee43c687f311aa51e249dc3d111421cd449883a50afe2354aaa4931843608541908881063d229e09494b48e170e9415a40239a2a008a34bc6fb1f41008e3858015004a0854011893102be1a5c7be8fa11e92229c14780dd1e051a5e38589310d2e24ea4a4c6fb29c924ee01588ad11aa3e3a34bc02b004a00540af85ed0bce085c10a832b29ca1bec37c834b12c6235434b8cf91e6e3e6c2818f8f1ed63e747cf803b0c56233a498c70b042e32a4a72836912623e3c7d086f9221e260c1aa88c0926300ac46a48bd993225fc77e470b8056005400e8023117a53944a4870a917b00ac4508215126222f449d896b06ae3e3c7b682910bda539473c8faa926325bc49888c092ff32544bf493186ae17b42ef8681126253924bfceef05223bc2498c2150cc63eac7c78f6d052214ec4984361935a0d84a77497585da53ba4b1c217043625861e5834692931bec46a8fa0925715c4686491585ba0f52486d42f07b124261c793f727dd241e094947291fb163c39048ad92c625844ba8357115923564ad893d05ba264a015c21b042a00ac1b488d50642246c8a094e4857b224c3f282bd0e4123be34980eb242923561f4802b078a23cc49e896f00560f1c4ee802b0786260c0e8802b0e62256c17683ad290e234e44b92e2805700ac1b883e082cb059449e48cb89821a22015c93d0056059633d89ae805700ac0b2909a914b111c983416587460e7c46988a511fa241c46585ed0bbe08543408fab1eea32640b248a5873e17b410b821529ca0fa445286fb1cf203d47cc8fab1eea3e1c7f48f23061e0b044a448d3842e0854469826b11f9234e10b821504d60e8c1c488cb07d215fc2f685df042a1cc4734888f0eb6327c0f248a58bda39e410a8efd1f560fa47ba8c990df624ac1878fe882cb0c3c9d5402791421d0446985e70bbe005400e93bb0e8e02bc01385832766105486a81651219009e45087412776234c00a802502be235401388a491ab1d1c2ef80150b024f442ac841509f1009e012801502be009a3a3c4c12315009e2ef85f10d9a24544838747004d22864c988a111a6242446048a191a6177c00a80250be2057c69686cd114225bc477813502622352477c01d004a3d1435e89c50e761ea4689819b12fe332c4774d2d8b02508c46988c111b227744cd896e99f3085c00e802504360674a4881a0921325bc1ab838b0b06508c0ef890919f227744ad82dd1a5922de7de8fb509563c6a450c8d3114222da393c5ed0bce1c9a689c01d004a168c68947278d321c9a698c8b1132522ae7be8fb3061a22aa694c78d110e530ca604ceb86a233aa692c5ed0bbe0ea44dfc67f2ab5234e469891b1a2a0b9c4c948d391a634a447993d9137e1cec4b7898312b627746928351072234b62749156937f4f642d18cb119da25bc46c8983137e0bb41a894bc9a5317b42f387311162333c4794909a7f2))) (q (ReplayFast.packedGroup 6 0xbc7f18f47007602041628fef0c860b6c30b8415001e011c13a8252810300dc7c5894f1e020204042d0e11f9d020631385ff248a3fac967833880ff0204759808504b201c4a3d807f04a502160408eb3005e3f8c7c582c124661a7442b80851f9e128c045cfd908ce43e2042c02f1fc63e2c314861f1b5636b4124807308ba19047f780850ca233942fd8feb06863fca042cfb11f163d1c7ab834b03560ccc0e28a12810300bc7f1806b9e8e06dc035407f9f9e190c0bd406ba1f210bc9a4402f9e8e022c793806b1f3e01fc7e7862d1d6600bc9948f8b220201f47ab82431f6101fe0358f9f1e8e01fc7ec932f08ca3c0468390f91d661ecc7bd407f8116109a035c08b1e4e18440358eb30c5a11a4429808080d7022c7938f470106016401781b700fe01ac132825f1f623dec18680851fb2114c04384a30ec23f3c87b845b044a181426d810a810b3e2c7938059265e3c0404287610ebe43dc34e821f044a088c14185c51fd6091c6a08dba80d73c9c308806b08ca487c8f380819fde12ac7e7406b9e4e3f64251806a80ff3d1c0458f27001e01fc7ab807d1f9e020408a861108ca487c0bdc4ab1fdd0206220805904ca48d42518fb11ef61d847ec90f7265e0b2c6b98f01052a3faa03fcf47036e00bc0458f2700b2020c0b581c300fe097c7d88f8b02f6021203fc08300fe020431d845b13f235b41bf407f9e4e18f403f8d6d03ff3f3c08ac4a31fb1022e7a3808b00da01e403b8eb31f9e3e2c0178d33088204548b0917a811736b46d585c71ef644047e7932b1f16014c7a3847d1d6600bc220808b1f3e09943e5804b25ee0d8c7f58f0105060a8414e81150ec21d7c3b7915122f613fc07f8fd9091e033405880f303fe189208acb451f61022e2e38f7b08fa3acc9958f8b1e8e06dc017805d1b5236b4206939708823d5c28185070a0a022c3af869d0d423fbc08a8fd908ca43e208ac05d01161d7c34e91db0656354490b820103fe0ae41f782db041e037c25a849f0396068408a81130e96030c934874d199615b4411447d84ce18b47e784690c2211f490f8fee8b8f3d1c2e38f8b24b63e7c3d88fd9265e4c447808fcf0eca1ece147803b036e017c042876121ee35cc7d847b19e8e171c7c5925b1f3e00ec30887b1085e11a422d8eb31f9e06dc02f84a10fbe3fbc4188fea8f63496c7cf87b11d660984316936913523f3a3d8c4b50076020c22981b70226023492287611fd643dc19c45c7806e3e7c07d8eb30f623f3c22d911b26223f647d884530b8d1ec601b8f9f0f6203fc7ec47b1806e3e7c07d8eb3087a03dc70684a11e021d847f790f72562088c7f545c7806e3e7c07d8eb3006201740dd808b0ebe4544281917b00d744047e74037806e3f3c0358eb30b8e3f043168fe30f623c9c49b8fef058603d44a78f008f6301ac75980371f9e171c7e0862d1fc611741609233129e1ecc78087d1248a0b7c1488fea8ecb03f475945c780d63acc2e38f270eca1e8e07e8fd88ecb171c793806b1d661d9437b86b08ecb00dc7e7806b1d6601cc217844721e63f8a2e3c06b1d6600dc7e780730b8e3f646e4920b1fc5171e0358eb30b8e040c78045c780c6182c0358eb3006e3f3c147939501661e8c4ab869d091a20ec7ec81d3999e3fba035c1d31f8211342e38fe303a63f04305803100ba00dc7e7806b1e4e4c447ec8d4d06ee1dd47f7848b050648447f545c783a63f04305805d006e3f3c314844f0fae22247f587ff1fdd074e018805d006e3f3c0e98fe30bfe18a43b2883b24663fbc7939375085e171a3b2c0310f621a7487b8d4f269a0ce42178f0109b749147f541d38062017401b8fcf08b6074c26d8f2705824cf43b0875f21ee1a7419c82471fd6171492293051e01136e01b8fcf26ea35347f741d3806e3f3c0e98f2726220dfe2298fd883a7020c16d80df08a63f64997810880d70b04035833900ae3fac141837f03a63f8a1bfc629089e0dfc3b241d3a4223fbc2268d4c80d71eac3b3844d267900de01b806b08823aca035c03700d610cc7e0406b9a0e323a01bc06b1d66136c01b8fd880d7323c0358d531fb2074c7808c950c0a35347f592b11fdd354e0188c8f09423fbc70686370ec243dc19c91df1fd5074e0188c8f265e3f0430581d30f460ce48a58cd799ae3faa0e9c6350d3a074c6a94c8f9fc617fc6aa8c8f1d6600c42e34c8f9fc6355431a84db1fb239b46474d55887e3f8a647cfe3087e3c0431a8c8f1d66353c34e884b1aa703e47934d4f8bfe474a647c5ff25362ca634e80f524663c9a26dc63509463c9c26d8fe31cda1ac226dc4a31e4e136c358c0f51e01136e2508fef05b6087406186f7051e3f0423492b10d6100de31a810301fa3c04793828f006e074c79587b11f8243dc683883d1fc511f625084ab1fb203f479342858c6a01ac1f187b1100a48dc6b0917a841b148c27f8b28816b00c41068f27016e030c6d4821700ee00a42928843022a04847418f571f82016c1f684490c1602243ba84a10ec20a147e790cb0e9247846ac847d016a323c2ba85210b12136c2a64d4d9c1a45bc3504d4b8c46085c22a93390ca6016c42f8f570ece210c0468d45836e3d1a69fc4a51e4d34ee8e38f569a6701d403c84fe9a5b3ec47cf8ff507d20f4c61842fb8dc20bec1a44d298af611ec2a644978cf6125a001c6ff0006) (q (ReplayFast.packedGroup 6 0x2cfa03bc05d005a3f04019820f0c061f8420480770ec22d12058c02f1f1608e495893931f3d01de2c98f57042a00b47e083ed1b5210043e98f47016a013c3a480b101ca005c793405b805e3e2c02e802d1f8200cc6d4860b0076016c3b0875f219643dc34e91511ab215a402b8225264215d41418301061601dc7ec80cb26223f3c6a891db22f609e419884c70b2611ec92140cb9fe6183c141802d1f821a740178f8b006e3e7c04390ab1fd61a7c0828f00816b132408d8afc810f3e2c7f78dbb263501de0168fc1005e3e2c01b8f9f00ba00cc20384031e023fac90880f71fde4c5c793405b805e3e2c0168fc1007600cc5a2403b805a11347e0402f805a3f0401782611d66113402d8f47005a3f04017825b1ef6182c1308eb31f62097c7cf821700763f3c02f8c951e02021c3b090f700ed021e0168fc100664cf43a281fe80ef00b47e0802f04b63dec12f8f9f04c23acc019833919ae015a01dc02d1f8200bc1308eb300663ec412f8f9f04b63dec03b87610ec6432c87b87d10672015c9908feb05063fcc37d92111fea3fbc1e9803b08be34b201dc02f04be3e7c12d8f7b005a3f049ca8f0100b63d1c1308eb31fb200ec16282e080ef016c7a3802d1f8200bc1308eb300663ec412f8f9f04b63dec10b933d0e8a3c9c7ab931110863f6437b8f0080b700b47e0802f04c23acc0198fb104b63dec0da87a70f561d9c9c58f2700b63f3c9888fd90892215202dc4371a3d00be01792f91d6600b47e0805b1e8e3f642248fb110aa3dec04380772655021e97c811100b63d1c0168fc125f23acc7ec84491f6221547bd80b5007a496c0258f271e020164059848d010e1d84865876f0812032c2e5812c816b4be4759805b1a8901ae12e8fee80b7016c97c8eb280b700bc7ec802d1f8200cc224930f1eae016c0358f7b26ae3ec47f981af0c0e021c3b090cb0812122c2468feb187e3c02035d30f1eae00bc7ec8fb1005a3f04305805b089200cc3a289170ec23c0486590f70806452c7f5828324223fbc252803b805a3f04019860b22960a0c2018feb24223fbc0248f2724b602dc7cf80b501b900be017863d00d6117c01d406b805e140c681863d007747bc27f402f805e51ec7e7402fa5f23acc7d8863d0836563497091ef04a23c9c7ab945b035e07242918a1b01d627ca016c02d1d6601ac7f1802f1f1618f40389482805f00ec017806b1fc600b47598469022a09bc27f85231eae32a47d8411580d63f8c0168eb300ff09a41338f9f006e3dea035c07f1ef600b4759806b08ce3f64217803b1f9e189c2518f2701f603d47cf8e6d1e0101fe017817b00d610bc01d8fcf0c4e01fc60a8f5680ff00b4759806b08ce3f6401d8fcf00de01fc7c5825904a6190c4d4407f805a3acc035802f023a06fc03f8ff30bf601bc217803b0f5e3f3a03fc4f521dd00ee0168eb30c5a117401d402d80fe3f8c10f8f57005a3f3c018c07d220100b6017807f1fc600c47bd8fb11b56014410f8f571ba23e2c08e81bb042a36b422081151e4e01d442180171e0202f4016808d272e1d7c281869d23b60cac0d2820109e64d2a08ac0311ef601fc7f1821f1eae37447c584411f6206ec2558fef0c6e088c7cf82650229088e4ce884a843f01fc7f180311ef63ec40dd808302d6072410f8fcf0a4613fc2188f8b04b627f210fc02f00fe3f8c028930c822b35b408a4031805e01fc7f18051261a3f3c3778ff31f6218240188b57061e4d7a0ffcf5710863c9a0bdc6ef1fe5022e2558f2680ff3ec4035842f0f0101ae326803b805e41fc380402f9f6201fc7e7802f1fc600ec75984571e8e01ac7bd838513b63e2c19590ce80d700bc7f1803b00d63aca03fcf4700763acc0178fe308ae3ec494c8d1e807700ec7bd808b1f9e00bc7f1862700fe3d1c9698fb0811700ec7bd8f47005e3f8c03f8fb125a618841244085a1c23e2a03fc02f1fc63d1c21f84511f9e3f6421d8ccf1fd63fbc7d88383228900ee01d8f9f005e3f8c03f84510103041c7ec407f80fe26947e7407f80763e7c4018feb0c3e098c7108f0100fe011c11e82ff04760a0c0178fe31e8e02047ec8fb10c4e17e46d481b90c9e216442b885d10c61a743f1867d23ea128c3348fef1e4e4da47c591db06b60cb41c88902810300ec0838f9e80ff123c045403b80763dec9a5802f00fe021401d8f7b0c3e014c0558080810b00ec87c8f7a8103444411e407f9d6600bc7f1803b1ef601fc3b3885f101243e203fc02f1fc600ec7bd8f4700fe3f64a5490f91f9e10bc02f923480ff11548f9403b80fe3c9c0178fe31e8e00ec01b85ff1f160204759821f1fd6185c042885921ee4d3441e8f01050603e48558fd91a963fba042ceb31fc602140bd8fce810b00dc7c58fe30c9207fc042864923bd087e75980371f163f8c01d821d05b60ce487b885902f63f3c32481ff258a188c7f7827526d107fe217832882f7110c9a74081806e3e2c7f1808121ee21640bd821f1f9d05ee03b92f081034d34358407f810201fc759845d08ce07fa03fc081085e01fc7bd802f1fc63d1c01d933d02f61d843b38feb21ee217c30b883d050642ac042d22b1fdd020603f8f7b006e3e2c7a3803b01023fac19c90f710b200bc7f18085043f17fc313865082f700bc7f1807f1ef63d1c01d83390f561d9c22b933c810301fc7bd80371f16) (ReplayFast.packedGroup 6 0x4c4460405b918e016a013c0b1004e264a058c05b1326246c00e8217042a09b410d802313063dac7c786971f3a35dc187896e810f0a3c148886480ff007410c8215240e00aa03bc77310d1007603f891b132601dc16d801d13ba25ac44f87f728f1007605891d10bda179c34c8e5505c6007401289630dca021c0d040b192b6264c03b82db231e23ca045c73b1fd9021e2f685e7120e1a641748e550df2021a013c027288e1c9a043c0a72a99021626091a880ef01dc03f8d3081030e2c47c407780ee01fe173891a80ef1cc402d8921118d01c66a48ef480b717b42f385df0be2016c892406d81924804679406b9a86352457c4063873644c433d93d680b71ce44c940578e7234da01fd17d07b500f62b8873917d500ee687804f09f900de2c2852520e500be1a0833f070d00b60178fe3005a3f04225803b005a3f0401b8eb310be1d9c4208fb0807700bc32b8fe2806f00bc7f1802d1f8200dc7c59365007a3f640178fe3006e3e2c314803b1f3e00b47e0885700b62ca401c8f00807b00ec7cf80371f1600bc7f18629005a3f046e68dc91e0203d4793403780763e7c01b802f1fc600b47e08071007a18843138fcf08c23f6401f8feb09160df47bd825904a500fe0178fe3006e00f43138fcf08c23f643118fef005a3f04335865710b2432c87b92631e02018c7bd803f00ae456c14194a11fe5018e12c898c807b00b47e0802f1fc600f42fe865300b600dc23680ab28f5016e0168fc1005e3f8c2fe88592196102c26c885722a200dc2308fcf0da21f4c8e38ff31e8e3d5c0df83e3023a43bc7bd403d805a3f0401c803f1e023dec12c898d1fd600f424581031fb100f60168fc1005e3f8c2fe803f1ef609643298859219600f47a393571fe6138c202403b805a3f040178fe30bfa00ec7f581071fb2122c02d8653114a373442c803d007e3c048658f471ef60a8c2028e5909c63fca02dc02f1fc618a4311806b1f1500ee04088031ef600ec7f7825d1f1600bc7f18629005a3f0401f805b0da23fca02dc66b0c2a00b47e0802f1fc6373478082a90d0500ee0168fc1005e3f8c311803b1fb2373478080f51a7d00ee01b84611f9e03ec04540379f6200dc759874f005a3f040178fe30bfa466432a803b1f9d012e8708272807700bc7f18629010900de0178fe300763f3c31380371f1600b47e0804b04b23dec7d892eb10da3d1c42c885707c6454469d404b805e3f8c01d8fcf0c4e00b47e0820d04de0adc7a3403b810a00de01b8f7b005a3f040178fe300763fac4018f9f009649ac793404b80763fac01b8f7b10063e7c0258fcf0f4600bc7f18629005a3f042fe8dd710ae37345948f00809700dc7bd803b1fd6200c7cf802f1fc618a40168fc100c63c9c025805a80c700b47e0802f1fc617f46e480631fb222240e9405b9e0237343d1404b805e3f8c0168fc10206040407a8fd91f3e3724793403b805a3f040178fe30c5217f4329885921961a7c7808857165204047cf4037805e3f8c01b8859009500de01d8fcf006e3e7c0168fc1007e00bc7f190cb21ee20f4141805b10ae1a740368feb0d0e01dc7ec926302023c0203bc241199e0ca47938063010d01b60178fe3005a3f0401f90cb006e3e7c8a4808080b700bc7f1804b805a32ec7e0403b806e3e7c04080371f3e03ec213402f80da3d1c0258f7b00ee00ec759802f1f1600b47e08fb100b6118c7e7887b050a3d5a02dc02f1f163ec40368f4700ee016c01d8eb304de4c647ab406d80963dec03b802d1f824bac7d8404b80763acc02d92cb1f9e342c10a8077005e3e2c0168fc100963d1c9ab80b11fe6140c291860709c645ec037811d100a146486580e4809701b431b8fef00763acc9658fcf00fe012c07e808a80ff01b431b8fef00763acc9658fcf00ee00b47e084e5005e3e2c31a92d71eae3ec403781291a1609141d280451fe60c8c30382f505e61bac85d8503034a12ac0778f2680db01fc036803b1d66016c9658fcf1a16085403b802f1f1600b47e08fb1016a140c291917b100a201c86590ed01963d1c9ab811d1fe6146430384e301cb21ac78040cb89ca2e7205acfb100da00ec759846b005e3e2c9658fcf0c6a342c12283a500ee00b47e080b11e8e13946b28f5700960c8c17a82f301520682025cfb103723f6402d804b1f3e1bec7fa83e90b824df2025c02d1f82139401e803b1d6601dc02588031a9242e42d886fb1fe902c67d8802f1f1600ec759805b25963f3c31a8d0b048a0e9403b802d1f8236b49ab8ff309c635947ab85651a6a496471d406d80763acc2358fd925963f3c036842680ff016c9b9407780763acc0168fc1085e10cc4288fce80b700ec759802f00fe3e2a01dcfb1005e3e2c0168fc1006600ec3c2802f1f1600b47e0803300b602d4400405b80b63dec0178f8b00ba00b47e0803300ee3f3c0658f5700fa43d469e8fd91fe603942e28603048e3fac95880b11fde0c743508f471f3e4ab4025848d1e0103960168fc108121f4c245848d1e8e3fac1558f00819701dc7e7805b1ef600bc7c5802d1f8200cc98088490c5e10247f792b11fd61a7c2458f011fb2012c9888f9f04863c9a03bc02f1f1600b47e0803300ee202c05ac769168901de0178f8b23b60cb41958d51107e3d5c02d8f7b22f6140c03b8feb25623fbc6dd86a10d26485c7cf8e5504ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51e461853b0a6e051c4e041598a6e27020a3c7330b1e15c41f983f1028e07441e087eb0fce211444b879907f216ca0a3c14707760efc4729467017225e20a3c147081623d20a3c4cd0b0a1ccc2c7857107e60fc40a387f10fe61fd444987eb110e207438f835f0e2a1b3c35b84fb02b20a1468488ec850b13342d386c106f2377408a41479a4e139405c896717b2262a05cc5a71a4e13342c281d7028e41cc1ee84f903d61b141b48371081e1ab410380b90229051e2d384cd028e05641bc8ddd022a00a4211828486f3169c266858503ae081483a87fb022a0de491844e591ce2f6447443f987f21c82271c2790039136e1d493e880570624a2f946100560dcc1b480f107ba54b410744c9a2620b74846440b8b4e102a258c4d50326051494242f587da0fc417a9506893f06040c5820e892f49d422f849382f6080a23ec3ed107226d2235c45f0f9d119e1f68467125e249c4a1873910721fbc971446787da0fc433d849b1022223489883f70e722662180c3ed07e223a447088ed0e720c02232d5a30e2d117e07880ef005111560bd91d0886f10c41e48585040641d40c8855b041e01c4206443181e2516a213c0f727b5105e2d4840a881b032c901440b87460f1410b4407885a3f42202c08513ad100e0b591d0810b566c0424401a1ca12b21fcc4a528f90f8e9dc857f25510216042899487a74a849ba8c7e870b221c3c693b9114242121c1c59f23890dfe09d837d8a1a337a1a1c0690ad502164d883430e760212165c42521d6175c0078414810b02142c0943906850216042899f0686270439d85c1096a0b2c29589ca85970d0c39d85a1286226141d78cd311ea0b2c4ae435b882a46221a1c37f06860dfc1be89df06b6514c86e80c3010a0fb439a838311d6238425b8496870715ec04283ed07e60fc40e8859d0fd2208c44788112262125425b893286b7236c2cc88f50afa0fc41f981cf0a9a1e541da835b02750d0e4ef88f511860ed42ce857b0e6a04ec0d9834286ff168c1be85810d1216f439884b507de0fc44ae89df25c61a4c2cc93ca86170fcc1f8830a86fb0df41bf89c08653469c28f86e906510dfe04289df133e14e446183b50a5615d41f783f112ba272ca3080df0b3212dc34984af27362064398825d1972073c46d437d93be27041f983f10aea0df447a81d10b3a1fac40693f90aea02141f683f1133e24fc25b867b09250df62ba83b5010a0fcc1f8899f11ea236c29c81d10b3a230c3f5813b0f160d6e0b5925111610d3e8e88ccb1cfa0fe21a1c1d107e60fc42bd944905c10cf639d913a86731b3c9e142cb81d60b2a198c0a921650cb61aa8908810b13048de84c107e60fc404285c1230a47a44ef895d0e6215b446d859925c6073c40a431d85e64cc2042c08511e90c3e1798db686174b8c2cc8814860344c433d82f5911a204424d42cb87de0fc42cd90e703f5021626080850b8104ee0e883f307e215343d081f8810b166c3a0813b0e760b2c46d8995072207441f983f10b060c04574825d0af6269c17a8171010a26aa17ac3b30e6232141aa835705e90c061d987310f321fcc0fc81b305c10bd64b88ce712f90b861c8893885971cc40e883f307e215fc1ce87eb0fce1e2c3f888850f324ee49ea8d7b0e2a44dc09486b705960b840b881ab1272263ca39899085c3529c0fc83b313310b2e09481ad294e25cc65789888573160c2dd42a98e6a1434556413b82761d1c4ca413b827613042e0413b8e6210bc2d5873b0276140c2a1882d10ea166c4ef839103a20ae4154825c85730ecc2e985cf112e1e643f98cdf03f247fc49c413b8e761cc415c89cb085e16ac0058005059615dc2a2882f10661df442f813b05c2230c4e0814f11b50b8621783ed0b9e17241f78f3d1e76116c3278f408597165c1d981d107e60fc43f388970f3207e40b5850d282e343446442b9876607441f983f10afe272c2cb87eb0fce1e2c44b8799277207e4094816b0a1a0714a0b88c8856f04a40e542ab8152071a154c57b13610a5625a85c0850b169c9f64281876a09e41c68aec84df41bc44989c484db35ec9c1833c84bb0fc41f987e684b70e44728931484b301e488d4071841e4aac060406b80d601c2124c13f041d091e2d181b5040d091632e822920ca08d44a6827d0d8601fa121d1d703c908f61d481ee84770bb4a1042398e7a3652111c73b003d00de7ae85091ec1005600a8036843f00544ea421b802a210a10cc01516a1026600a8098842f00546404215802a21c2107c01512bd005e00a8016841b00543544201802a17d20ffc0150be5074e00a85d0836b0054140417b802a159a0b2c0150ac504b600a855c823700542aa4115802a14fa072c0150a79032e00a8524816b005428c40b1802a142a043c015096101fe00a841680530054014405b87960942015c1e903d60da42a78206804f1a4c66c40238dca395200ec3bf20f1005600e8219002a085448e85ed0bbe1a0400a801d00463e6410c8215123a0592011c015003a086410a891d00462352012c5832351008e00e8d250055005600e8015005601fc1d080c32ab619d44b0801d278d005646c805b1326246c00e8215002a008c7d08f7d010e0d3a011c01d043625246bb8022802b016c4c9891b004e231c00e8015004a057c4b780b10e86008c4b18283115a0d3c7c740b19e92) (ReplayFast.packedGroup 6 0x1af412d45e7830600a22efc73315c910061de80eb0801175615682b10c1a4e9a2e9c3bf080117463998a448b9f0d4c4ba451f8a3e4ec429045cb8d264f22121c38f0485172606d8028801b1e0c0064359909a0e2c1ac45c78722530c49c45c5872a07922d8c6ff202e1c122a5c8930a962f3a09ec13d188911f61da847c8b5f0ea4a8b45ad8ae22c1c2d945698f1a41aa150c79722690a7614e82a1070d159e2cc949e8ac71804292c6bf10e614922aec3b507662b7a2aac6a30db6209c292454da5c62a722a5d2e318ed04f639a8c76800b001409e4545800a1ae2006c0050019150e002875280130014004453f800a175229ec00523c5149600288248a3300143a84515800a1d22286c27b0369142e70793ee80d701ac6a145078aee1af4a3f44f5a26a2eb2275c3b902de139e099959689cb4d4c89391b289a70e9c1ee44978afe35ea14bc8872a0e454c2a58296892b0d54a4f447d87622f42233c68f0e3a18c425644598e723112211c3c51399105e3c6840b97fe1f2454d44078e6631da202c73d2a050f762c18f5907ba01241e48247016e47f2201d3af1b25100634984b927910fe63cc879b0ed61f74a82402785ba009a1f9c3b5071a4b8c16e906287db15c41f643f189720fbe3498d6887db44c48628d0886ff0b748c7430ba9ba521a12ec39f046f0bcc66a8158807708dc9d6803a847315fc3c5888511be39a2113c56f1a1105a61b492ba82b31e6444b8cdf294e1b3c0b58de0828f1d0474e413b8c8a0562002c30b0276051c00284050ae6073c1f983f1073a08e40b4413b844e0dfc09d83ed1956066412e8147132a26dc4c243ed844e101429889ca844f051c00284050ae6073c1f983f1073a089c4d889cb0b161fac1f1c78b108a221449493270b65089e09d822711850dfe3f88005080a15cc0e783f307e22c4209dc13b11e90c06180807e84bb04ec47a830b078e16a4103814707de1cf4203890a82d315343f48795111e42140b489c0827704ec202859102520dfa09dc005073a001420285730b220fc41f981cf028e1fa44478e69000a10142b9859107e20fcc0e7854d0f2a07940a3825d108e16cc247813b077a255209dc005080a15cc2c883f107e6073c2a6879503c604ec0b581ad038a22d21e9c3a111b90c2e0a38005080a15cc0e789df061625720a3c4050e66051c4ef42398b1a10120acd0d5085a01e447f414787c60f4c202899515ea272c2c582390d9e051c47a840302b1051e202858b07e60fbc0a34239880a0f4c4ca8af51396162c1f1873107de0fc4644823911ea1a2c70e85b108010f8e3988005080a15cc0e783f307e22614a1893370b1215343d088f5226a25721e9c73908090dfe00281cf07e60fc41f1435d88be41d2186c38f02f2165c642430189a61ad2142c4cd0b521482113c18919550566002857f039e0fcc1f783f1105502160da8202800b021400289d6828f05e470e87570a29001646d8147000a089c0ac88c2844f15c411387310e7216bc4ca83a31d3a230c1f983f10a7614c4142830d15ea23c41808980861b0fcc1f888fb13120c060e8927f226d089e2c2857107e60fc411383a3216e030c180853b0a620a1418688fb03a216443f5880d08f90c3657a873d11e236bc74e859104ba26043cc913686030e8c4648af50e7a22e46d795031d3a162c12e88a3115e0bd63cc8e1c850b105c1424227844e230c29d8531050a272c2d480b90dca13341e9851c850b268c05c89d0844f349c2b883f307e2089c47d88c9133225cc0e8859107661fac59242279a4e089c2b883f307e20bd40e885910fd609743f88799050a22cc45c905d1c3a143445786e700590bd6451853111e10a16298899112d20d5c17042278ae232ac0b5858d11ea04ec1d9899482730f3410f4005800a26c44e090dd1a2e514c06189950ae21ce417a867b127d00160a3800513be34644ca40058ae21ce40028129029a25c41f683f30d7a351c005d15d09d500160a389b10e720e44294853509b2069c2b883ed001600141f985cf07e2089c442888b111a224441488110fee0c04275837f02720fe46d28fbf050a1fac9a585ad1ef212541868e6d06b90fe61fc861b08321044051c0a303950fe62b883ed07e60fc46c387eb038a272c2c8818911e90dfe2e983ed0b9e17243bd877d10ea216436c864f005a0a14355837f0dea3f0a1bfc61b0832554c366428587da0fbc7e68fbf050a3f82180c5350ae20fb41f983ef07e21adc35e84e709e2348479e87eb0b5a125479f80c308b24fac4b3422789b200142e785c907de44c438a8d470d6e139c2788f3d26963cd411390f710b2193c7a0828588b6447a04cc099289600a20a3c5710b1e1ccc0a389cb0a520c04142837f0ae2272c180871b07f2437468b94530186119a1fcc9cb0a5227021bfc9a711da07b60f6945306d60da406a80cf092d0c0629888c2850b0fcc1f881d1102a0f041bf4147828e1ccc2c7857107e60fc41428d1703da4374a29922d06d20e2406186b728be1c5444287eb03a20c02142c147138200ac142435f86a2096a142c53506e21ccc2b883ed07de0a140e88d8d1b0e0d7c22e88ea850b1ccc2c7857107e60fc43f5828486e3053497d93eb041e063404881c286bf0fb41f981d111ce351c35e888b10520adc2754285910a351c4b8402b805651840a5813f08bd)) (q (ReplayFast.packedGroup 6 0x44bc16e8b7e81a70f34032801503b228e408c83a9096247440119467032608f432080d2823316342b88683076216cc423884d110e1fdc1fd9507221619d416d8bf90f9a55d452b4065802a019408c812f0256087c2b7858d1a1221343fb85ad136e2d2c5a183b51d722f641e481990d9e4c745a0412b876204aa097c119002a04bc10f856f0b1a3424422884d102e1fdc10585ad0ebd087e3aa8a02825f04640978014807b0b7433d803c82330054032856f2a5612c4a3381192b0e04ac10f825b0fea20742d9858f2aad096e1fd89b71721087e50c8a1104b6284a095d467096215bc2c683f11a1217e442687f707220f6208cc3a901b207a4a3384b103b20f348e892a1043e008c0c9804f00a245c411e86d10bc203fc33f806a80cb140c0328119062214542b7858d1a12211c443812b14ee0fdc52f412b8ade16346848847110e1e344228817112611ec679905f27de2d2c491812b1ad23ae4a3584672a0e1a3435387790ec90c4618883b1072215bc2c683f11a1244bc42682dd0fee26dc2f28d1516c50c462b783f1083504660328503062204642b7858d1a1221343fb84cb14ee1ae41da8eb917b20f240cc86cf263a29b2265c56f0b1a342442388870f1a211423d8503039e417c9f78d7b0edd04662b789e51152287c0e7858d08f635a475c8d090d1a1a3c42288470fd61e3444386a720be541c98a81190cf21384265431186220ec42b7858d08f60fc46848845108e21343fb8aa107f6221c3c6856f0a06073c82f93ef0edf04aca8393150fd619e43fc4767874a15a2188c3b10ade16341f88d0913d6211c42683910f1a221c3fb905f2aba541c98a83d90252030c33a86b7062228048578a2280cb019409785150ade16346848845108e213440b878d0fee082c35c8cf30ebf26dc5a145159406216c4f2412f872204bc1d8856f0b1a34248978845109a0b7440b87f704160f641aa8b60825f0ec41c8856f0b1a44bc076c2dd141901962b781f30b1a11ec6848845108e213440b878d0fee082c011868b095a1854032875f143a1ae482f955d025e04ac06280ed0eee256428a475f8ade0ec43b383fb0ede0e3c3af83d906aa2f723b7c9b715091d9e2b78a2b069a27a4510875f874a0ec41c7912f0ea70b6c2b446b9936e29ba352c3b105ba525220dca0f158e27aa1a2c38f297100562b886b9002a1a945d440158d721ab420d86b90ae228cc1a2801501f23f6a35cc75308350d16a3384b10b1a34241a2884511264b8c5d846a98e6233f220dc41b17611a9661d86b90a7f0efc58444cb8ef214fa20dca33187215c4281853708361ab423d858d1a12211442388930f1a221c9718a8d039e39a484293b91af61fac33c86a50256132a20dc47b0b1a169c3728cfd00461cc43458d09108a205c256841b0a3a1334354468381ae0344341420b8b4e4c24105868b0ebd1d5e1a882ed21511c3e08a820686f30e3438740f98b4e13341bc8ddd01e203e420644c9872213221a2c7571825005639885a703ae13342c280b900d215ac1bc80ef01e20d144e1801486f316142d3837901aa1fea3a9c5a7079a4a848e893a101de064c107840d0d5112c62d384b10ea60354067845f022a08123a9c5a70962055c235811508be1d4a3b2c6790a7d1d8e05a82b28ebf037c30a47579886173c5f34157874e055c0f445ed8ae217b23aac58d0b591d4e83a83750bea1fea36fc6df0d8e01fa13fc48304fd145e2d384210a2e146c2b58e550cde1a62142c1990de20a122b4c8870ad11d4602384188ad34fc42b446e9a19e553a325c6e90c9518562c693e4864f1854193460d8c1a5322328d1df0ca107362d2930880cf3e547a88f851f6e3f4c7eb806703991d3e13d80c08e9b011c02184f88ca3194434c47498e92318230cc2b30c3219fa3a5d0e127620d2a3a4c53714751d163998b3e8e6f011cabd472b947a2884a7689e88347068c74b81b91d491c9e4ff8537166d1c762eb92b48def3a843cc46af8d5e1acc38046d983b643c2368d3a905611b06114914721291afe93087548c330acc30c82ac8b9300a42e480c08a47433c37c863d2a32148a183c2ed02620c1a35cc73318751ad622b844b1d951ac623d80eb12491ab639c873318991a861ce86a08d5703ac17e46a9988214dc51946a19d42225a34eccbf031e09840e44697899a147403e91c48d0f0ed41d78ac88d0704548e846818b1a11ec25c84ae8cd303aca9946558a4214740c69246889f4cec15843298312169c19444438f3241bc3f885c6886b110c2278435188d113e7e3844f1d51110e7da8fb908863a9a329c3511991194613e82b28c9f1b34380464985660ac4027841e85fb1644a9840d38dca1694069423da41e0bf434c40d381a608f428e46358cde02f605e84848c631764395862fa91e1cb208fc72b0e5a047ca89462dab06438465f46258c4a36ca314c55125fd18969ff922c847b154411e462386f6380a310cdbf194d182e37a83228c0f4a443844319800e0c622ffd45910ce347481840db876a0efcac440d381a6036a2fcc5f9145a0d4451145fb8a7614dc62a45f986aa0d5c5ef42fd85fa4a5206dc0db022917d62a980c08be72fe44d68c5e8be30d44542434d87160d322f3c18d0bcd172606985c88013224c66f906f20ba24aca8382e10d46180466080088bdb0e4439b425b86a2) (q (ReplayFast.packedGroup 6 0x1cc467e836686b316341ac82268cef19dc5064679aa0e28ca33bccf313d118ae3998b8e8c4719ec5584615801a16b45b645fba262298a2fcd13114d50f8e1ce856f07c517ce42383ee803b03ac00e45ed81be174a201d1310cf6032420145458e662f5a069d3bb0e8900260048af501a6151439893bb167d17961cd867b19e603243c5879127561f943df93c48bc30dd49dd85368b9305acacb45558b2233c22a2c73301a514de1d180d9123a4fd476f4517877e548228ac3a106370b949ed40d38636034c0048af518d10c6e0698bc50ae2034c34983bf0e361a6c00488bb224223446468ad9078a169c10389050326117c04f82c39d6206ec7d640d38972034a10bd19103d10576422868b0635034e004815d074614540698abf078a169c48280ef040e12c410b81150326035476f910d139a0b9407f868500d5057628a815d143a14dc5e5415d858600240698515157e0f142d38207120a03bc08a840f02ba287428b853b8b1a431c113451581a60b0c004853b05ca1a1428a453f908e221c210451585ce2bd428a83c50b4e2414077820701fe03dc08a806b081e1c9a29ec69315c914ee00480d315ea14541e2890501be0f841d0858d044e174c4239535171d14562b7853f15c910868988ab08637205c18d40d38ade00242c885b3108a211c837888701a62bd428a82e505ce14eca53816b084214f229dd13116951456069856f0b2216cc423884520de145450e85910a7514f650e853ba26e2e9228ac00915ea1e341e189cd143a145428bcb970f9229d228ac2f325762f5a265c4c50fd5108637694ca82333e541628118858700242d58af50586130c34d8fd71b4614ec50e42c380122bd42b785ab01a614fc21084cb099a0f142d3820728ce130c34d86e905860b9c59f44cb93ee14ec56b411981be3e54160811885873e547eb82c31f09119e1739066884317ec51b8535147d106e5428cf316c10afe15f851c87e329d43498aa087df163411343eb883e1722186c3b906190d861ab8360863712e430a4307872a0c1a18cc31b06310f7e1d28622848f0f2412343678d5a0faa1b2c3b30d0d0d161e68364863b0e7459642c786a20b1a188c38d06cd0bc61c7890c847b0ecc64240b9873a3ad202bc3b1076a0ecc560402387620ecc55f4015875e203a004c00911a2005439c8057002a008c05c83b3178a44d445d906f18d21fc429b86e516660fec62f866322222fe205ccc8d0011008e011805715b1008e02b801500121ce4011858d191a0bc425880b90e9208f41ab838b293e14dc3498bc085e316341c88c69178a2a4c4cd869317f2527c18e828586aa307a011cc8d178a0ec40118a93096202e42f940238ae22f141d886e517e6008c38385a703b232d429b8bf918be0c742668cab0d921a5c60f851d06aa26dc21085172afe1fcc34c855301861e34338905f025213f4207845f018200a211ec53717e9087e1d883b5178d05f61aa834482b712e425d8c2c8257296444b40c58262565a02bc4b900110056004800d897230e2004c0090e722ec4004873900121ab400a80090e6216943728acf0d6230e2004c0150a06015c10f812b0ae2003400480c50b220ecc2d98845108e213483788870fee44dc1fd817d1ad23ae4315815b128e2e4ca8393150cee19e42aa415b8ae23ae46b4862b0b2216cc422906f226e211c443850302b608f44a88bc12a0e4c5433386bb0d461514973423d8ae23ae46b4862b076616442d9884520de07e40b6884d0fee0fec89b8847110e074428183912a0e4c5433b86790d461b6c43b82f10a7a08443f2417d876615c42c885b3109a1fdc1fd884520de44dc4238887178e2e9c5cc82f30b5a4c545a586b71aee2c0a062c571156e2b041da858f0b6616b4423884d155e221c3fb80d92a0e0fec33a8ab30f9a2a8a004ca1f13da0ed42c78d692a6616cc4228847109a41bc44387f703f20184004400d8ae200340628591076616cc4228847109a41bc3c688870fee07e41fd823d14e229b435c85ad262a0bcc52f86b71aee2942062c571156e2b0452483b50b1e16b42f68cb50b662abc16d8ab30ece211a006ca1f13da0ecc2c88a17115227942b78eb90b6654cc4228847109a41bc3c687f703f2417caae8997022e01840be8035018a003212dc22905c649ba11ec38f20be06ac49c420b8ade0fc202bc12b041616441d9821f0ae216cc4228847109a41bc44387f703f205ac50e8cb307f6015c1c895070e2a0b6c33a86b7047a2e7c63e8b92847b0fec2d6823d18fa2e5a11ec25b168624d4579421f841604ac2b886688417005456c8015157e04ac00a820a807b0ec401e420b876227d4105803d1561082e2b7820b07be44b4885420b87620b6c555839107be211c42688870fee541c38a83fb0cea1adc49a8ac4825f09ec13e848482572ec400a8c390b1a15bc2d9884520de44d4567411982223f5c9608f8481a715bc032c3bd0d55005600a86ad0d52005600a806501a604645e38571142e0ed42c785b3109a1fdc5ec89b717260c745cf4119823216340958c1b108a213444987f725c61a945c0412b8b1a0ec42b885b3108a211c42688930fee4b8c1fd8b3517f60b8c258822924462a5208cca3b0ae20fba069c065002a034c2b88a170b1a16cc42687f7136e2e7c14285371781034e032801501a616342b883910762) (ReplayFast.packedGroup 6 0x47ac63980df01e203bc0bd8c290b26026c23d876d0e62322489d813b0d160b5425a84b70a92459423a476d89920d4460187198f4e072a2c4cb8d17a60b74a5186850b120ba47cc458983e6022ca518b8d071a0b7413c87c90e6216244bb81d1076215ec0538783153e1c64a218c028e330bb43f287bb110a030c38c94530d7a31ba2c4c3cb03a20ec437391a128621a2c2c480eb0eda0b3c17594008f930b741d8857b17d51ef604880288f67028401447b198b202a484147af82d607223d5c0df1296070a3d3c14102a200a23d1d1df2341171e2cd847b07660e3c2be91350f321e343f38677098a171c39887a318521e146398b3d0b4a1b9412790b10ca91e8e89a8799110e166c23d91a10dce1a2c496848f298d171e89a906f0fe21e644439507231e171c33a82db2aea300a3cbc16b26f51e0ea5187828f0b0e3c2cb8e1d02f21e64acb878d025219dc0618b3d06f6300c04082ed06a20fe23c1cb8d00da2f4a109c93907b20ec455e42118422084c3f247818b264daa259c50f09651df605b80f28ef713840f347798e624eca3b1c27905ba5172360c67b0d8244c200ec27905ba167400e470fa73244c2360ce371119065ea1b8884832747f4104927b06ea065c0c9876281bb037408540ed81da28ca00ec693003918262c9847b096e34422f2c5a70e1d146650986d71435132e2d193d0862309e42f242ef8b3a07442658cf6844b160427d414584524254360888113b1039e1da878b0f1a09bc95b40e1874e37cc0a2820f03dd031e0e887650cf60b7413c839107621e643cf87bd110e1dac18894ad295e34bc17780e701c2031c30485190f5608920d0c57b03411d961d8835105da382418c472b8e6a22ea371c26f0fe10a0616e835105da0a0236ed2d9282d1aee1f38cf28cf344d44fa430d86a20c3233bc57d2ab90d3e9a582b483cb40dc2268eda8117290cacd86bb0116290c519873103ca27d43d4834f147227a40e78c890dba1b8c67e8a4122760f340ec85a10e0e1a6410393a1277e1764a8a8a3d0246164c2638d290f2a19dca5f87091441079651c81e5141a19ec5068a1d00da24844f441e58f5228ac51c857b07224fe44f48a1d226a07441d7879920de1e343f881e503c6030c094867907aa27fc1bd8a2105da52fc1fc8a3d02d605e46558a408cf340041a88a2106f70e941718229212a1f34193c6d106f60c9a045ca43011628e208bc1170009022e35d87a90115068616e83b11699022e35d8a3301164fe433c89f50b420f349d0820703b2334c39d81a1227632249df81230c7e17343954679811628ac50e82a10af619e498a86750d6e45f41a68a210722442ca5c82db126a4002045ca0d0d0a19ec045434f8e7644ec6698583069d1d7e37282228d7729143b286bb147228cc52183b50af64fe4506867b17d60b7450e46bb948a1d943af8a39148628cc1da89e90eca1aec4fa83c923fa2874095c0df08f64b8c349812b27351dde1da94e728760e442e383db0f3255ca35dc7650d751dce0b583828ecb291439a8a328ebf28e45228a33148627a451583b510b628343af8a410dae1f0c4bd889729ce0b6c5109223045227fa3afc9e9143a28cc0e7857b0b3211ec97188970f1a221c1c287e711624c542708a3c8d7722ec50e434f8b520f34383834e8d571ce461c460b8e624cda2fbc5a9079a47449d0931e81770e9c38383cd0b5217748e893a1254239f468986eb0bee074c05d913b0c1639520abd1d108624a840c8820f02ae117a354c5712a0d105e39e91a10ce2105a30ac6e71caa268432182f303b20f2c2e645f382ba00242988c628a970024631450da0e20c661c683b1122905760ae850d00120c62286c00902ba14c421bc731081b4eec59d43198a6211620dac733154105961e386e729ae3a72065c431086e03bc0b2840d01960dac06a820f036a4fea113c45f0405085e1d281d907920bcca0594ab06424a549488319023614320aec00902ba14c41f786bb108d0576004854b042e17cc2ee92a10dce037c2c6822702ba39522f9c0090a622f3c2c68227108a41bc89a8adc8bbb0ea406c875e8817223c40e83ee842f085c00485310d55085e10b80090a621634113884d08161fdc16d910b179d102e423878d110e15bc495950708162cec35b86751269105ea4786990c86338a10bc6a90bba1d9410b84170be6162c30a47658012085c20b85f318891d262c883ec8be7152c2028531001216341138845108e41bc4438749226a108220bc0090a62105c2f9475fa3a24a84689808703d1085e10b86a90bbb51342a540658972019210bc7650a9600243b985310ebe177406c83a923a254ac68982168bbb15bc25c85dc8ebf14c43af4773a182152a3afc56f0a761d7a3b7c591127a089a3b2c54b001214c462283a105ca1cf495e475f951235ec5f0475581b20b8c114909513b209ec0e98093049650323a4d131168d14362868dfe8e4f0e44a6287148bbb2b342ee8c0c8d53002435446e9878a1b4e17289cc8d77221c35cd131171117ae17385ea8d630e8c18d454b8a62002463b80090b1e089c2a588448d572a6c42d8b888d5314c4622468f9eaa06cc7d64203840a159408441eb879241d4101854f03d51a363e192e314dd07ae21884370322083c44a8109008607aa292c6d30a4908e63f8823929291a1e3998c688d07)))) (q (q (ReplayFast.packedGroup 6 0x17cc50e47b584020022160c3cd0b520b02371cbcb0c2b14a45e745f797ae1f0c5d241278bfe0e9417b40bb824e16a41e680bb05834a848e893a101de1e9c3fc817a817702ec00485f30c2a27fc1d282c08177002405d87390bed02ee0ab80ba8bfb0b74535420b938e2342093c3d10d5a082c37181270bfa2a843da80d101ae05ec0e281c901221e9a3dacb3f0eaf0b8c0a246e38bfa1b862f98a448d330e3c2b9824317d6123c897454d8a9a3604548420b8e72082a2ffcce92606420c0538d0e8417082c2ff8127a1164fac06a80cf024d17fe2ff8b8f0bfb0f442d587430565080610081510bf917fe1d882dd07e62a841e885ab0ae62334094943d0d6e0c943a18fa1230e0ba22fec2010312026c0e1420b8be6082c2f983f3034228ea2fbc5f70be6279c0d089e28bef15cc1c883b107a217cc07683db0fe61e34ad0955c841728241058a0e85af1b8416b42f78d92543c9f187050dfe0bdca5b42c1845217da0fac1d102de0fe40fa82c105761f6a238c3b31ac510ae0e883b91c3a1e643c6876b050e24a2182c731266e0d9a135c27304d61984a88421f8afe0e4c064821f2262221444787e50eb60c121bbc2ed076e521c9614363877a4f8214bd453029e1d5a128c1cb1cb21c1210fc67b0192466c8984197a3be175c855411f87961b9c0c094de80b70d8c601805b06ce1d0c08f82db167a0b8c40694a31d1a087c1ab8b6b186e2ebc6258251072644c413c83bf032d087ea51836706ee2df461b83911786087c3e58279052e1fca1bbd4a306ce0e5c2bd871711221fdc3e58c4884a32dac40c8c368333004c00781a480b7016c8e886b50dd62cf417382e3101a047ca51837708e206640ca811f294611c43da93370cc61cc42158c5b04a2209462444718dc63b0481486e31c4e198c229880e86ef016c35a8b3d05ce0b8c40686eb100647441bb8879049a463472a887903b21c1c34c8671005e0eac065881b0e010dde08f94a30b5209c467f83770dc606640ca8783254e11c462d85ff096e31241ab8bf686ef3b048168f092052400c80d85fd091a0dda375c0ff25411ad607d92a080b7016c1b1c2e71679016e08f805b0202041459e82e3101a528c413825f0cc61bac373834b18b64c947578fd5087a3f22109cf2309463f220f2c2130d6a0792109c44508a2114c766405b904e047c40582db00b60b8c12f866304d2528c10986e70696130c62d932504a2204c39891190d16207440b42519d8240a421e90208427528c375811e80b7209c40582e90426445431e91ef001e094402d83630dce0d241b58e0684270ba408f87e3104e069c40582db10760f2c3739259068e0d2c1b582b506c6246410991389077047c16d8c4917a62b846018c29107305bc163482f80ea441c0ee4827904e0b8c59e482d9e6606c474b42138e62084a415cedb087e3b4a414c05108291f8e3f18b1e904f202c16d94a3023e1bac381873110263eaa375cfab0dc71b8c3758be2904b0d5c5a98bf703422e52409c81d1025208e03e819c903b0d5c624481ba41e45c43664819975e09e4031481796a62e5466c8ac2902b00449a242138426204e5ca8be3231e2b0a109cc4907162f4c1098ae0901f2dd45f78c1717761d94617480d85c61a12405c67505b61a14171811f0f6e2c7c5858b3115fe0ec43d9c39106ae1eca403c11d22e9201606b8e5c900703dc95046e386aa0d5c5ed434faa820d3a097c12f0ad50fee1d986e307f520062be8cb48fff06043ef47f98136072a100d46125f6117a093c17b0aa2153c103820506e603c422f8201024d1fd634987228383070405394988fdf225c3cc89c48a1b0e4c13c850c8fd30be40a193fa8fc70d5c58547e1896a042a3efc0a703911f5ea32807d08dd1f4e17393da810b0f2404247d19eee487c7b946eb86a6303a191c6eb0f4e0c8a3e6c42d0e011f2e1eb9157076a2f523e4c59d18e90c2618494868f5f41bc8ec47238e461e8e40d860886530ca4a304213a2fa084a3c2c6930cfd1436349881288d7143489a43eb87220d4414b956c823f047c633431581b2117c235818507d5047e08f871b0e860d9c18a4757893e0702397c0d1016a179c04881c88cff131c40a87228cd70ed442745e985da0d44a8645c782f607222c4d06f0f5e529a121c57d04850c565e9871b05671a6c4bf411f823e3122116c661045a09d209dd453029e127c0e2411f811604ec18a8c790cea171c59e81d10b121cc41598bd3023e1f222c4c5890b8f2b843b68b3c8b130acc614857b0b122a7c0e785c717a5152617180a70e5d0ace59e91eb0a922b8208fc2e303ae34ac1d48cb701b2153c15981e906ea047a18acc79167a0b8c5e983b10eda2b840e887570e620b543d18315185219fc2f4866b049e31cc3e58785153d1f2e39882e32a5632dc2d790ff18de1b3465e92db07fe316a3abc76d15c215eca83888f11221d6c3fb82e30af615246148589153e19dc1a680c3028a300a2c4d52b075232dc06c8c6f0eae300a2a4c1d117a60b8c1e5951f0dce1f242a485888f93171c54f47b38af650223d1d51f0f451e0e1e594f88edb0b8c95091d123d621e407880ef02fe1eca397c2451bdd16261718d2b075203642a782b322c61cba2a4cd2b0a9e477c397413b827631e216acd751f3104ee5c6808b17a60ec416e82790b122b8465092a123a2) (ReplayFast.packedGroup 6 0x41bc0e881fb04220182334d131187118d6aa58c588c57211c443842188422b6230ac529170917ee5c385291715177e5b3852916d1176ea08905e8ba32b6c2948adc8b93198470545878a522a6a0bbc0a9128205dca0c436586ca0f6a2b4c179047915262fd8a7e8a8b2a649c48a80880f17cc17043f785fe057219bc5730ade279a17bc5f30012290213fd09f11ad08de1cc857303c5057619b815d0ba2513417b41b58bb6175c379415d8176045c17b8337289a05740da839f13ea291411b89e8836b057435889f5148a283451c953502b105762c5815d13ea27a40da827f07c50576693852902ba27c2017c39f0e0e00ba19bc531022d0aa61d882dd0d4a0aa493342f7822e0bdc2f9852f146a27fc11482e301560c6e331827485ef02e405d85f301da0b8451983b107220f6c3f8906f0cf10b8639c8a32818f031c70e427fa0de387451541b5944a4e2451d415d944e4e2451f4117817202ec08b81b515ba0ef42c8839f02ba0b9413f8cb70636419c1f48373078e1cc4a878a9b184e31dc6358cd50d420bdc3f78cdf03f20cdc7c7415d817202ec08b81b515ba0ef40e8839f07ee05741708b8904f2216c54d814d27d6030c14d415d82ba29021fbc1b518c50b863989435078e101a14dd131073619ec14d41b5822e151400480b905c20fdc39893bd06e250d41e381b50d7618aa1fbc0b905c21dbc2a242e1822e02ec1708af50bbd0b8608b854500120e7c05c80bb05c22bd42a482e520ce0dcca878a4f15ca2b6c2c783f68a93293c42d8ab08a8b045c2a28af50d0d151608b854501722bd445d8c688a8b02ec56c44dd81361ef224fd36f25c5105e10d81c88537221444687e50f7e0bac90d829a87ef073c23d92e3065f225c4438ae909ba421215fd0cf057d0bde1ce86f6822f02e405d811708b21cc413786ad05771aac127868b0aa909be39c8ace822f02e405d8117188a2b741d881d10b22318c13f8391007a2e241d28cb715361a641f182db20de09bc2b481fb20ba31dc3f982bb02d631f48aa87e5065e309a13fc5f31481082e719905c822f02e405d827f0012045c170820b0ae20ec417b82db0cd2234405483f70c390bde2b8839105ed082e05d80b904fe0b84105811687a72a5c29a8a8e84170e442b8859100120ec417b85fd05ba082c5bf42f785123aec25c8a9285c30dc40044289871e233469c83db025223443f880a920de243c0e3411780122b641d88371149e2b1c55883a50ade12e42c683ef022e55a213fcacf0b22002461c83711516082e8bb83e283ff22ec5464177910a223c837875b03f21e5c9dc4127959e0b7455840b9972e00163e580bb000a02e4093839f0ae215145eb858f157e0f0465b82e514ea15a43cc8847294e51f42d9816b01be12d40e281c9021e05d4053809101a207fa093cabf024e17fc5e541278b22049c5eb83c10a6a2ef40bac9c7015204a42e481c8824f151453a814d17ae082c2c885710b6621148378d1a81735134002402f98fa534c4d084170abe00ba002c7cb0176049c13f82891762015c1e9800501720e942d5874305ee0b845d2400585122f5c05d87cb024e09fc1448bb107a6015c65b8a750b561d0c05c8391034e4a3c49586a90d6e19d437f87050a921b3ca2291ad1afe33040ba817712021e2c00242f785ee2f2a05cc0b90b561d0c5d28529179e0b86a71869d299902e665b8a750b220e441d286a1017214d417083db05b615a43cc905d066e1c7c5818bbf014e0fde3318dee87a70a2405d87cb024e09fc5d88ac107a62ae4981822915450f4e0938cb714921a84294853511ae2aec55a86cf25f64b4405a875715450a263e5812704fe0a2430a8cb725f61b9429a8a75177a4b4405a875716010a265e581550d9226cc580427f8f9602ec2d5827f05124c0c67486c91a1e1d0c96d800317790a2614487ca83830bcc1d3814d27d6127c0e04289979618541b88a751692216c5e24287894e1faa13fcabf0b222ec41d9827f260633a46878c9d014e51dc0b581f920de2d2411c8a7484ff2afc5e5861517620dc418783b3072207445a48a75174a08e405c915520de525482e832f0fca0a241438864822f1d4c423406180c2045c0f1407f84fe01fa093c739176102ee05d812707a62e5c1008bb1078a419c17285ff0dc50f4e09387ca849b09348874127817616ac09383d307ee328495091d101de05ec04d8be509af47440bf85a9079a4e84950870703b2101439e91332256083431a858709ad0fde09387b087a7049c6028733024e0fdc1e992e3112e221c409cb5522622fe2256c897113651ac3ac84ac8e67049c05d8be487ef1ccc60242c1ab0a42145304127824e0b0409380bb289a1f8a093c0bb07ee049c1e2906708ce0b9467d85ff167614a459b41278b561d0c1008127101f3114405c52918811f8e2f98a3287ef0fdc3988cf90d591f6e23d946b095b141425643f781760fda16cc24105b10fde2f98a33078a0e7c1f082e5148a4b8c44b8887141a0fdc51c47b58be617423b6c5310a5228f205dc0bb172e02ec3da87db0e721db48e892a101de05ec04d8a7d0296072a3b6c0bb0f6a1f6c5fc8ac716aa1db458645af94f614a453c431589b634ac2d7813f0aa60c523edc0bb2b4e0f442d587430d3602ec7f8869318091ed605d87b18be6288205dc0bb0f6a1f2c3d886e28f97)) (q (ReplayFast.packedGroup 6 0x2bba2d6c00504162d522b4c53f024e082c0028b4f0ae215a405483ef16f21af41af91ed16b515a610581270cf22dbc29a8b788a7f049c105853f0b5a15a45c445ad829e271a2b4c2490a7e02a40e4816b20ba1e6429488872b461aa229fc1270416092429f82810ade16442b48b73097a16cc29a884d17061fdc09d834d16bd15a6093820b04920a041c885910ad216b409d852f16b116b6297852916e114fe0028391049216441058127169e2dec2b4852916b604ec5bc43ef829e36cc6829203081e033c2f342498bbe082e335812707de0ecc2c891311772082c2d6888505b612d4837905d03f605ac06f81c9021e024412443ef8cd60fbc0ff853e8cf3053c26684cf240519ae33c81270c4a15c4093867903be19ac62f86bd06be2a140c7cb33031e1f7a312c14f1b66480c02680cf0c4a179c15546798d0e18ac0938679029e082a343cc630c5616440938679071a001409d8c1f0ad22fe2315c1ff0c56153233cc6690e92318c2948c5e8cd700145fc466983fe174230ac3af2b25082e898888520de082a2fdc0b9297e2eaa2fcc11d02cd177e0ff8ab08bb706043f445c58b662114423906f0f1a176c82e437f8f162214666431d863a1fca093c12706fe2a2c5d88c390ae601922c2c84520de44d45d8441b8316071a1bfc1ff159e049e093841b0ae60dfc5a4806516fd100e45d8b4886ff049c20d837f08062f1229dcc5d11762ef220dca7506fe29aa184cc1f0a76106a093c1ff000a049c5628ab1149e008c55f838b039e15cc1ed88cd0fe60c24a1e437da0de224c1be94a68887110c89a456986a215a22a6c3ef15b1049e0938abe8a931e346ab85c48a8b059c0ed91948a1b0bb41a88712899f053c2c291a509f21b148fc44ad815a198c13890cf08e50fb68e892a101de05ec04d83cd0b524e8410641ff87da474495080ef02f6026c1e685a9274208340ff43ed895a0fb40ff840d03da061c60e8b5f08062a0a256c4ad07da061c60f840316c112b61f681ff03da061c5438549110a224c3464465896a04421f6c1ff081a0fb405d81ed08ca12b45c483bb0b1e318c89888851126379c39044ad839e2e2c63285df17a11196534854d14e50fb605d84650f86225c443889b0eb20eec17681ff03da12b4267913107da2d22267c0bb072e07fc0f68887095a073c3b58bc504f22dfa256c5f9152511960ff81ed154231a42018b8e881b0cc415443ed8d2612e4189c58b0fb50be62978a8e85531334194429b871615120ffc1ff053647440bf92a108be052c3fc429b85362e1414d8bcb01760e4c63883130ae2119214dc1ff017600ac294829b190631da14dc02b179d0a060028b5483ff07fc206829b050207fc62080bb23d62f2c0e78c230eca2e1214dca97050307fc14082f9017652fc3c687f323d63284294850d18890a060ff8ca10b1a14a453483ed152107fe0ff81878792061a0ffc5fb039e02ec0ff828119f631c414d8c211706133c5e4429b83fe17ec6388c5f097212b2140c1cf01760a041548c4305362eaa154c0bb055219a41a886148cd3517c1b9818928c215cc4dc8129287e17c40e142a9839e2f345c3876518490a0605d81cf0502310c5d582a916cd0a060e7866918da30845c18281179119a663885fd0c2b2d741f98ba08bfb1f0c830834c8bf72a5c0ffc0bb29da07fa2f8c09b08bd14361a68ba30d4a2d7a0ffc1ff19f614342948a7283ff14a40ff8a8914e62a741f98a688bbf09e41db821e895b162c23d8bcb25c61a4c256454586a219aa28bc89302b9133e28b88d283ff519c0ff440d85f21cf49dd8b3685f333ec294873d0819061ea3181870fbe0724267809b05f2117a286ca9715424b8c44b88871a8e02ea14dc29b11a50aa661e850d18150a6e5b38517181507fe54580bb2b0e2a840ae889f0fee07fc12ec5fd14e907fe1c585f107ad05769718a74829b19ec54940a382a2028a030c39b08422b64446867b273e37ea002c00505fe045c05d815d0bfe00f628185d0800b0bfc0ae803d029a0e9c00283bd03a2045c03082790a5e14a464e93eb2886030c14d80a9189d018601e82ff02ba045c2978529193a510c0548b70807b0bfc00283bd02ba045c2c585df007a14a40308a97137e19e40b581f920de1fc43528a8a80c30bfc08b8529000a0ef40ae858b073a01844df867902d607e43cc906f110e1fc4352866880c3069c0308c40807b51342ef82ff000a045c2c5825d0a8a07fc154803d152907fe17f81ff0009151617f81170a5200140ae81a7073a216c03082ff000a22ec61d40618d4a425c030425d85fe045c2a2852f0a520e7c17f815d05e6543c54b82ff02ba0e7c179950f000a0ef408b858b04ba05d462a454585fe045c294852f02ba00142ff83bd0b160bfc0ae854502ea314a2efc2ff000a0ef40ae81170b16140c30a85fb18fa1b9c0b581f90a5e1e64443802f0bbe24ac5788b770d6e331a2efc5df16ca2c3c4df45fb8c2a0bfc08b85fb0a5e14a417f815d0b561d0c5c286c9137e4b6c5bb416982d2220a2fdc2f305fe057408b8503073e543c29485fb04ba299a30ac68705fe00141de81170b160574a268615137e2db41c8867902d607e483787f107b617f41f18b7e8d0f0bfc08b8b8f27122d8233cc0a728ed0846442888f20de1d6c10840618ae20ecc2c8823900c22bda108c1f900c3) (q (ReplayFast.packedGroup 6 0x1e34555955d20be030c094837b062e2b12189c0032542474465080ef01e205fc0bd80b501360c4c1afc20d101d0c4e04d831302250d3e5de853517950c4e2d5834f09850a8601e82a105fe02ec18942a1807a0a84189cacf0ae62afc29e8ae5061235a2150c2a1015242cc1f1818718723134006803d17620e541af8693112e226c3ac831318890fbe44b889b0eb20c4a1f1c0a9069f0d3c01e88470f1a417c09489c6854300f40ef800300d20a842d584c311a20f4a150c32928c20a8426a85f087a71a6c7eb8da30a5e379a1cac0db17660edc60942a18652517ca3085a7081a0a842a8856109aa0da41ba80f10a8a02d4a84435f8b1a23f438f891125c61b5c5cd434f8b1a00f42b980030b6612d4088811301de035c2e34337818612d40894317872a211c726884c861312e456c42bd801a4484159c69317610a860c481c2850305ec0ee41d5871e0ef42c8913501d61e64a61952e82332edc3b78c4e81d3046417e40e3894e03a407187eb0a86144435381d484ef1b9432a824e843b0efc15e420b98b2188201ec0030b5600f4172821d01620364105421d800600f41d082e528524d445278a7515421004549420b8226130c17280b101b2042465b8515139a4b740e483750e3a01d414090df29a900f6001827701620c5406c8cb7075207a486e8129007a2b3c0e88c4117622f94294821c807b09dc00190dd196e00f415982a10ede082c5e542a1978a317c1508d46856702e43b78bf8807b09dc0018d2b0ada437465b831501622b1401e8adb15ba1af41af830884ef09dc5278a930ede29d213bc2772542474465080f101de05ec54d809b0a52083454b427794ea16ac3a182b3154108761de8c450612351c44587d5110a0e5c35e82ed062e1f9410e827716420b8c48e4309a3da2a1217cd353069d0a761d983d4847715dc11d428185ca14da135c3150bb908fe2cd892c800b00640024237871618520ffc00705390706646808a831732dc0e0412780ca0cda08bc5910f9102662b8808a80e30bfc08b4065834e17ca01dc3b707f100160108070800708dc001862b0132049c0028d1700761cf49dd806515cd000e31585910132000c05481271a2e001411b8b8f0b120f8c5354003824e001404c8d17007607fc0c58ab10b2208dc5358b77097a000a11bc00516fd000e2d98847110e000c842418b800a07fc09380991a2e2ac42c8803b0b56234426185b3108a2e3c7d3837d19822e243168308807715cc2b78a64800b09ac093873d07a608fc04c818b000a02a49dd823700760ef445580b884d70f4c11f818b015208dc1e0885b18d108fe09380991a2e1a1411f873d18f62a4a11fc23f024e026468b826b2262145c442426b824e026468b8a92847f02640938d171541000e35b873d0005062e09383d30b2202640ff800505f20b9c053823f07121f7ca0d816b0252062c2b981e30f161e34837884703ee16cc06f84648317026409382f9014e0014173826b0fbe01eca0d8d17151e0a0413a865d0316437a140ccff050244748f2843485f30be442d8b3285f3049c04c8d1714b9062e0c582f915350f4e09380991a2e07fc527885b15b10a066e88512847f4eec17380a70fa609ac3ef941b00f6054c0a181a521be148c2eb823e813302645c2809907a60a040938d1916fe2e3c2008b488503026414094ed14d50f4e04c85de82eb105c0e54099824e05d40ff8d19013231c456d8c5f08022f2a04cc175024e0f4c4e3814b027e02a468c81df03fe0014294840b084207441e0853b072614fc04c91ed019e2a1485b82ed0aa2153c15f83ef1a8e22143f28279160114fe6318401179d14ee00280b908022fe2210c00503fe049c0ba81df1a320f4c05485290816163c4e3814b027e04a43428571158a174456c8abf08420e4c04c91ed0cf609e41df8885019e2a1444990b705da08ec38f85510a9e1f9419a82bf1bd9102e5728c77180a2f5c0e891ed0726351c13c83bd22b22a121f7c2e704d50f4e0ba81271a3207fc00283d317fa31c456d8c5318be2f2c1cd83c103a214bc898827918d622443f682ed03e217aca6643d38a6a0b0629d8ad4846f16440e581c9025205ac8b5823682eb05d41f785910582049c57a8a9718e20f0459b83598fbe506c0b581292b2d05d61608175024e00141e980a9138e34340c18167009e0d64a768a5c87a753b41e943ef83fe2b6c0ff81750a6a0fbc05482c1024e00144e381c90306059c0278aab06b30b9c18d42c18cd205d41c981ff000a0d64a768571058231ac2978c5286b3161c54b42c1815216441ac89c7039204a40b5818102ce01240f1878b0f1a41bc42381f70b66037c3f04175824e07fc0028ac50582164457a8a7d180a2ff41e0853502ea2fc2160c00503fe049c56285af073615c42c881a708161cf49dd80b9077a05d42d886b7058208442948bfe88172ff42c885350a522fb460083c102e9062e8f68cbf2b0602a487041658dce46840b28347031645a21f7ca4b29da2b4a1acc9c70152549c0e48249823a0692105c40b1a8d049e105812716d9082e105812703fe1d24567420b9872049e093820b0a7e15a42d6824901520fbc8f6866b06b22d72335c56f0d7a0d7c0f842498b5a15a42b7853f024e092410586790cd62dc435e835f0c5a2d62335c56f0b2212f42d9884520de41740b587df0a6a) (ReplayFast.packedGroup 6 0x436398942c81a704d454b409980de0672032c3c526f100f6032873127761d140328af5007a10da032c7390e6216ac1b3803d08b22ec434182bb04dd00f60698099021a00f4398950b00ca1cc48d0868b28de27d450e8a0d04f233641de913501d60b6c3ce90690f8e0b6201ec03d021a0fdc3d8403d821a049c08c8099021a00f439893bb14ba15cc4ff8cf51555046604c83c70e0e043401e85030e6216a4644913b23a2398c9dd86cf02d619bc6658119024f14c450e41198ada04642988a2a82330edc52e826d13fd043608680d38e62034c04c410d81320f1c39893bb07ca0dac0b280990e6204349dd803d14ba2c0439883c707d20b94a1a93bb02322c3457883bd039e049c1888c1e824f0ef41768e1d290e1e6208cc73127762aaa086c5030b564a841f480ef01f6135a076c1990bf1026604c853105c1026639885ab06ce02648d0868b060a09bc39c8bb10aaa1aaa04cc11904de043470e879d0eb21e8401e80ed039e1ce45d886ab0b1603ac04c41198b560d9c28185a9254247441e693a101de05fc014809b0e720d7a086c5ab12ee0d9a076c739151502ee0bd8204817338740bc81d1071602041a882ed0075026669485050d01023693c90eb00c701e4084403d807a1ed401e840707461cc49f9403d8e6200f406986ac807b34642d5803d029e506c3db403d8e72202a006c4cf28a500260e7889711260c2a001c0030012019451c876f0f950026001812700120034202800300ca07042c68099143a16cc422889325c62912006c009017250a401e4009800601944fa8065000628cc0018065001a0464004838b00c616a48e883cd274202642c681c1143a0ec489782db021a03b2031c00300ca003408c808d05ee16ac3a1800300ca28740768fa100c61db2046c1192a56023405d412780ca27d208cc065000600340328119000628ca08cc003024e01942c681c113d2019450e85b307620c5a074c7f3132d02e6172800300ca00f440186eb147201940e08685141a5684787408d80060fdc004806509b6036469582e313f627f42a780e901be1f3c83a91910792344a031c0032a561f8c17482db00ca16ac065808d017204640ad95870e86203413c867b09921b04746828b00c5056e5078a070536281208cca3b145e0a6c51240b980ca02e450f410d89b609ac08e80f1041e136c1d486510e3a1922078c5a90f0502ee0018065001a000c00480651482000c0328a3901e202ec52281eb0bda2872078c0030012019426d80d91a56153c07480df03d6080a074c529147e174c50c403d8006019400480e90dc229040018065038227a401e8a3881d3000c3e540bb811a1f8c0328a4500ca02ec05cc0650172285a05dc0ed053628aa05cc00900ca2854501851904fe44c2046c00900ca286c5188a0b0a9611f451482790cf60b741f5403d8d260fbc971400d87ee02ec4f740038006003417283a107c20eb401e85730b1a023405c80a9138e0724094816b03f21e64837878d108a078419b85b281730234006800305ca0e842c683e1075a16ac28a803d0ae6130c46885b305fa03a442380df0a9202e2046c003001a0b94a1483a10d364d442c6803d0ae600fc07889c7061204a42d9808d108d03c62d5830909863f5a046c8870f1a0e7473481e70cea030c96e403f8a7a2afa006c03f011a003401e803f01e216442b985b3108a211c837878d02190236046803f0232003401e80a9007e03c42c88573000616cc422884720de1e3444393b91252421409480c30d6e559c27e840f189a056c6088b271c3a05ac65584f482b7176c0e3841b02d600a420f81f701be030208cc03f01e200f42b983c10579043689a85fa811b03c42c8803d0ae600fc0ad85850b6500fe046803f01e101c63b38798807f00f403882db021a0ecc1c7803e821b0ecc2c88699178901c601e8313043a04340ea834f00e214a4297811883ab075405c94ed0976046210ec313096a2344054861d0cc6535423a90d119d6433a086c591007a15cc086821d0b650436422884720de1e3482e905f02d604a4155408d811a03c41d9803d021a0a2410ec8d1015212d4001861d045a0c6c85e822b0831043601e85910ae616cc422884720de1e3482e905f02d604a4155803d0ae616442d988470f1a5574061884d0fee455482f884520de34e416d953301be16ac261810d014e087489a80b8843b0e3c0e7813706062ce410e8afa811b03c413983d3015210bc150850309b2069c2d58541106a20cc3b4885f0e86187404686570cc63b8a1e9c8d105410d3e25c84bb17d10c4e2c8803d0ae61712139c0f1076600f414480f1054212d446880a904e61874150c591007a15cc69c85b305b62114423906f0f1a417482f816b02520aac189428985b60a22139c66304e6434423a40f1854203c4001818585c62c82078c2a107c60d3c054818507a64a848e88ca10dd603bc078828128ca01444e343d3830e02ec01e838f05b6561c46683db026e1fc44498bcb25c631c20c2c2db07a616340c243d3830e00520c2c40d015200f42b980032ad2233425a8129038606140bf9465016a103c22f810a869f00f416d85730b56130c46883d3069e0ec42c6956887a710341e992a10d6a03bc078820c8627000c3c688872446417c84290f91c850a861508313159e0f8e01e857300062afc1d8854d108e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4639a82a0861b07841868a2106222ffc2e084c10a662fc2188ca2103c250ac5fe81e10b82130429c8bf0861b0c2c5f282bb14fa07440f0808128562ff45fc859b062222c426f8d290f420c32188c78b20de0c3689a8b968617566c0f04003800646e2184c00329c1016e001805a8117000c04543058006528a181c00313a50bf600184be85f7000c63942f78006290a17ac00318cd0b860018c28857b000c62d42bb8006300c15e8be50e82000c60182bd17ca12742c182bb180a16fc5cb859f01d61a4c5ff9215161a17ac5ee42d98006261c60142cf88f60bba15ecb970006300c2c18d2b16aa0aec0138c048577000c601873f17ca168415d8a210b061cec9df93b317f22ff46628bfe8577000c60182bb0006300c2c18d2b003a4f9c5f28685059a1cd47f642bb990e3012150c3c10b3a0e1444b879919be07e43678772852b000c601859f14fa1cc45f2873b180a0a545fe8581099a33dc1bf429594fa0e3c14a8a2119a2039c5cb4295852a29f2015c01d05760a8200ec003180600ac5628741003900ae0018c030b0608445fe893100563b145f84211842207b468b801d15890aee001874118050aae3a08be48423000c601858104222b14498918505521274150c08117c908460018c030e82000c60185810b36136453e81a70e622f9404083b3071e167c266873b180a15fc1088cf70f16333200ec0031806160c39d8c0517ca1cc46958b55003a2e5a145c003180615dc2dd8bf910260b3425a84c108f622345f8881116090a1e1c28bfc84ff30c4113c73518b907760ee810a843f5114393418789d62f2a0bfc38f24724fba0a9c37504f6124a09bc0031d4a3d340e481b1011504663098ca2801715fc0e7800a8173000c62480818006045c0508153149a2a7c6398ae10006300c05c8c290232020205cc00301722f4a08cc00300b6046400183cb0dce300c5e9913508861e64398878d286246848d1870312524ee42ac92b10c6e030c09484f90ca20ac4029836b1a460d1a040c00318060e445c6813718520bb42158080826f000c5c683910dce0f2c5e983b301d644d416e8279059d046600186e70b2e0ecc6018c6f026e53b4acb87310a5605ac38186ff18b6046432f86cc82a7000c08b80a1153e31cc0018c03000647ac614835105da319c0a98593039e131c64f875d1a51054e1f68c6e822f000c07680a1153e300c1b394ed18dd03b600180a100b62cf4001941b0fbe04a40b5814301da2b8c0bc81172b2d03b62bf80ec8287000c54f40ed80060e3ca0d80a70fbe04a40a1815308be05ec08480c301a2079c3ca889118f2000c39a94a31cd102860c38061284616043d480a117f2317c3298c1e81430184050873b0b821304a11858101da087a050c73b0b821304a1185810aae1ea438383cd23a2322489d8e6302fe1acc2ec8671070e0eac05090170d7d087e56e8ad50a562b6a076c18700c21ceca1185810b8213043d481f301da089c23d821e844f2ffc6358653184d087e2cd81f3039e2cdc10f82a12a5225da10fc4c717ba2ba417a418780c21ceca1185810b82130454d8a8f0a562a5a030c203044e01840e7838d18ee30141558ae5030e561c6158bd718d20bb416e8279019219ec3dd40618406089c030873510b6318a030c27f0e6a0a1c39a8061157e2f140c3870f1749018639a83b5039e0a0c16e827900c2087c15e4287958a061c5ee870f17f109fe2ca83b5039e15fc39a823920de224ca53947d19be50ec2888286844f2a8454d82270516293a113c735003a29d2101c27f04062e245e78c770e6a2ffc2218add1676028610c818728360b8c3ef822702fe059c050945129d10a861868c230a563062076d41b01da1f7a101c27f0542080c5c78c0505761cc42e08ced098231c42958c5c8577061c61582ed06a252f46388b3f044f168c10c818728360b8c3ef811d02a602d41134203830e0aec39a82bd0406061c5b0850d02d61f7c57842bd830e307c286816b0fbe2cca101c57f0b2a061cac385a3039e080c5d285f706a20bb42868897113611eca5e816b0fce1d645e5927b0a1e1a2406f84b5095d080e2d182030d264b8c44b889b110e1d646a386091656232c59b42038b4608640c3941b014e0b8c3ef811d016a080c08980df096a172a15dc5950b46073c5fc8bdd172e15fc349847b0e4619fc5f888cb17f90a8613f82a115ca0aae1d9859706b22cfa150c27f0e6a0a8415d8ad905562f1215dc2a105762afc1da94e725c50aee2be8595076a0e3c0e794e719be0d6415d89970a4e247c11e87f109121a5215dd4c30fe61ddc58042ab8eee0df43f842a1958a0a565cb8735071e039c58693b90252506a13fc27f15360a2e0c38aa114fa2a1439a850d14ba05ac3ef427f953609fc52742898e6a2a8213fca9314ea2a8439a8aa104e715ec2cb81d1045b11ec9718897113622743f387590f3e08b2137c57f019244c433d847b111a223c408875b09363cb40f3422d8b2a0d8c34980eb0965002e09b84c71a8e221444787eb0eb6002c738422b96fe2ddc5b087f516910876605852b180d07de868827083d7000c5c641e18006300a0eac0031679071e2ca941683831cd4572417980062b820b2c7310529002e2bb86bd090e1224005850682b7000c5e94135800631ba093c00318f100f66248003807a000a08cc3cb05f5) (ReplayFast.packedGroup 6 0x511c54980ed01d2307c61c80db1666506c09493b90f16224c39a8cc10f862b641008c6281db009c00e82f5288e03b2013c2ff004e051e17a959b1871009e00e81471526036c1a88027183d051e1e8801d03be020406d8351031e307a076ca9305ea1ea463493d915b216741e083591665009e17a93d915b21ea4634814718724fe45bf80271789036e17a959b01b6007417a8c3901da1ea46438c1f15260c443298c5e81db30e406d801d072e31a41da873507b21fc43f988871a8e317c0768a930c4a04ec6318337183d03b661c8c690e6a036c00e83b5072e0f643f988871a8e317c17a81df070a03b206dc0db01d3566c17a40db85ea511c5498c39066a31a439a8997069a03a462f8311183e4f6406d8ad8866b30e417a944715261ea460f83af06220cd21a6c57f076a1cd44cb82f10fe61adc443821e81d30bd4398873b165e03a4634433596660bd41c780a728363a9409493b90f1a1fcc1ec87310b8213046289127089a3e8a188cc3915260c441a8801d0c6a2cca188c31105ea0ebc1c78c590d922bac63183370fe20f6439892db16650c4600e82ed066a0c4456c4337912641bc17a8e1d15b2168c676812b0e621f0c634431185ea1604a118c6919ba0c446314335875e0bd42d18ced02561cc463494e7069a1f0c3f9838518c50c5e622852b188109f62d0837504fa18bc9bb4313884a4f3c3208222843f087c382430b871e0ecc0fc8799114e072a180d4470115034e069801c85b30ed436e41478746051a15dc1f510710936a76873107a2194c39a8c2b19fa25da10bc57f1969046e17983c903b20e9410b929525221b0c08d824d0e1102e695080ef08aa32840a8814b01710aae10c80ef01fe03ec8f4871901410a86a30832901fe15448c2429983da103462c80a084a3086464392a1014203bc07e87188457550422741698b46232a095c73b277d036e17987f102d21fca056c1eb17120aac55885a3015a1ea49ec83c9171e283406d8b6d076a08ac39a84d314d641d45a4812b16fd08ae0f593d9141a08ac29680cb170908ae0f593d9141a0a8400e40db83d61d040428cf901b60072056cb6105562ac45c481eb015a29ac0428cb916da1cc439d8b8f072217f43e1801d113e511c3fb9323141902b60f580ad2b362db2056cb6105562ac45c481eb04561e2c44980ad0e621cec3e18b8e815b2d840f585a3277e2e14329801d0532283457883010b464efc96d80a30cc602b4363841904a212b2115c2ab15622e249dc812903d6168c1158b8502662834a0d8af0845707ac2c086892846130411542ab971207ac0e88597055629ac15d8b6d07660b6450681712aee0a843cc801d0f1a4fbc5c2857f2b2e1604364812909f613143f3847b16fd0b6616c8af0860314ac5bb42d985762db41d982ab14d62e242cb83588577566c0f542ab83d6160c5c49423171e0aec2e082ab098228342998b7685771cc420142ab83d62e242c185c10b7a13042ac800d16ee14ac5c2422b84562e3a150ca6b0262036c0f58ab105561604a118b8f078216741508b8902e2565a150c58128462e3ca15873105410aae53581eb01b62ac409882ff034e058c5c294bf0a5a14e43c5878f17122ddc83787d505562d841768353193d0aae3d486ed171e529c0b59205105a18a423091a881b707ac5358b7f0afa0aac14c8b85171214e4669946716ee2e3c3a384c101b62db42e0873119690aae2d181310b024efc26594230e622db45c7835713710a662968b8482eb03d40ba423b825208ea14ac73d024d0a2e1cc87c1053108561848d5c83df2d2433d8bc483a70984ac6414d971e19ec63440cf8c462b62043c14d14d5021604282150962016c21140858746033c042808703de153ca0e80ff27b5033e067828b250d033e0e980cf01aa1ba410a817b05165074950854f25120474a448295020a108a14ac69b06120c1434288be8517074c07b842283a70f141d181e903de153ca0e820701de005c0a58d12810f0f1410a83a3086202140f481ef0a9e4204a0e820701de021c0e9804300b6044a042c3a301aa033c2138084850f1a6c1848ff084633f1c2518f20842308c4180405581ae01520f0c71d24d905f689a815a811f128c7e54001866a1a8c46786db000221f43dc808e805716842e185ba803b07840158ac50b4605f45ff801d0b0246145cb93bf284613045fc8731180a1a4c5f887a325c500760be8bff17fa00742968a2082fb07840be831304222f940f0817d27cd08461088a7d00562b14a338bdd003a28840f083af06aa242439a8cd31809084616c817d83c21cec0f0802b158a05f453e85832352084407c8bfc842305f453e873103c2160c0158ac50b4634ac145417d980a1cc40158ac503c2519c5ee83bb0556007451081e106aa05f448482870fe500760f0802b158a168c00e8bfd04224efa00ec1e100562b142d1829514fa007465842958aee0c2c5f2839103c200ac56293d917ba2e5c1db81cf03be02046509461180a037c2cc87350d262fe4971847b112e4e6c3c688870fce4c9c3bd908480570aec53e830b17ca0ecc186829517fe0c5c5fe831b0056288218dc59702e2139a18bc1e1061a0c2c39d8c0505760a545ff85970e622f941d98a7d12da13641088a2102e2325c95f87990f3e221c44e8e69210a505c33386a30c021492189d42b17f9)) (q (ReplayFast.packedGroup 6 0x1dd43b08f7721960a8c1528eff0d3e3f9a047c10101f6023a059c00b0d363ef40bd82831eaa3eb40d78eb1020e040407d8fd7011f3bfc7928039091a02cc06687710ffa498c7ef92cb011d02ee1598c4c80a71544976400b8016170439d82e30e62014c17282db164202ec580400b898243e4082810702f64fe4005811501461bbc0289127274a13bc20a85810bb2184438287310b6a01a409182b506de0e942b5815f0042121208ac4c121f20414083817b27f2002c0c2924b082610542c0861b022a16f42ac84fb09ee0f7c1d28320822b104c2c0924b21f21cc42da8069034613bc8ce81230e15014e00581d90b46014c08280ff098247f4102820921f20dd409b83c905f2492c2c08d13099a19b2029c0530b4605ec34481a90c2e045406880ef026e47f20d4c7510832061602881a2822b05ec08a8185048d04560bd8115030b014402381a2822b186c308861700a646f438081b5022a179493d80f7026d014e30f80530b8646120bdc00b011504de1b492e8825f05ec0978a55154e2c6c09b8b1c825f0d54097417b94a62c4c58a8aa5026f26bc18d412f825e0e3c5558471167504be52d8a47072211c2085c3b303b502c609b81b303763a62051c82d036e06b474c40558b3a0c2a005c18f00aa13042e0873102f64fe409780b105ca042c10c80e90662028c00e808118822a2c62285930015028e4e380a3039204743d3845f016a1d3a085c18f00aa13042e0873127f204bc05882e505b6061453a8abf17622f2c1c780230af2042a0c2c0b1031e07240b58055098217048de873105ca06145678c4d077a166c07581fd0d264cfa0c2c18f00aa13042e091bd0e620b6c05dd18f221613a4572405585ca06140c793f9025e02c416d81a900aa2f2c54b83b1039604a40ed40558402063c10a85a327b208740e780b1025e03a42ba82030c42015417182e505564a8405d80d10e9e11e45808b3b162e2cfc2c98784842b087405881a901d20b6c10a421d8402063c9fc8a9b0a562a3a100c2030352063c9fc80b105c60b6c52e820101d20856011838f07b61fcc3c682b71161080e09782e3166e0b8c17280b1031e4fe404082a101d215d40e4816b155629742cd830a835302c4097818f05c60b9459581a91225076e1c8928c82170f6c3f887f320de1e3408541c5a64a07220d4c5a1038a1ceca11917104fa06a42a8921f086a09dc18941c58b421cec111875f04fa405c9e781a90869042e1d9955d03c6030c09487ab021506a617c841106d218c20b2d2a101de11520aacbb1159e05546224153959e166c074847b151615f46228bb1189a054c0b2881e82ab31344778c1082a703a45458bb1159e313462281cf0afa08b20a0c45f24f504be058814102aa016c0e4816b029e04a417182e50506054c25a84c1025e1604a1180e9003a06a4101805728561cc455581c50b3a4afc349959714e90716550844317ad06a66268bb1159e1a4c2cc847b035104be2c0812e835303ac9ee836282a705040aa805b0b02508c0a782e5235646142e080810e6203a45678c45189a09cc5d841418162072a097d3d90552461437580e905322ec46188c45189a1fd46084123870204ba058c18f01f6040408380a9013602440bd874f09ba02c407281218b021344a7840b1820203ec083818f02f61d3c26e827b0152085403480b105c60b940918141023a49ec090829f054e1b640f083cf299a1d2c04081a9163104860c780fb0202041c0bd874f09ba048c0a080a90162026c17182e508260484a66808100d630b4619852b186904860548101031e03ec083817b0e9e1374091811d0242050413d80b10506054c0e2820282a7040407d8107031e05ec3a784dd0246047493d82e504f602a409082e31646054c0e2c59f0a3d054e17a8c3105663114391821c8247040407d8107031e05ec3a784dd03b609ec04d82e5050a07140a9818102460f3c0ff92f301f6063c08380a905ca02c408081c5013605ec3a785e701020c420bdc5532505054e0a991850bea05ea188c31718610bd65658c3b175230d44778c08850b09ec0e282a7053e02a410a806901f6040404d82e505ea154c2ab874f09ba05ec14242f5854e0a7c054821500d2063c07d8101020e0b948c285bb0ab6157c3a784dd050b0604091957084f7063c08391bc842b063c083944e831f0b8c0ea415184f6034406084830c31051e0a181470da60b9406c8375212a07520a3caf5024e03a42bd830503d60e6c10a40e9804e051a06dc57f04d9009e013808b05ea036c634859902a22b645e280e9152632e49fc873116fe4b8c1c682dd0ec6227c06f87f70412455c1ee828481d3036c63482f502a22b645e2869301d213046288599004e022c1c785390a66317c631858128ce1de424a8c1e82a3036c0a88c6881d3036c63482f501d216048c28ad902a31cd445d8bc481d3009c04582f518be05442cf80e882a3036c634802701160bd415c8a9327de1e2c44985c1178a1cc497140ed870a1fca06dc2f501b603b462f81398b0216843af86e527fa1a5c1fe872481db0bd439d80ed12422a4a076c027011603b456c8bc507ce4fba076c0db19a60bd206dc0db18be009c04580e98a5a318a06dcd0105e9009e17a80e91872009c00e9447152603b460f83af1666506c0a880db18d204e456c859b06b1036e17a8027003a) (q (ReplayFast.packedGroup 6 0x7540bc8037003a000c0d7800905c2056c0e78391277224a409480c306f607ac13c817d01d6238a001c089007a023c00180d5806e0074017800901a9023e01b801d005e002404780d5879a16a48e892a11dd60754077822f0501023e044803b02f2050c01b801d007a056c0ea82dd014e07ac2e483a5045205f43cc878d22da1b4201dc037003a32dc69393eb026a03a4182868501aa251415e841307fe3eea01bc089007a00241708351011e050c01d8731019607ac01b88910fee0de40ad403b8112023c0a1803d00120b841a8803b2016032c0f582dd02b5032e00482e101b254ac1d481e9047604d201dc089011e050c01e802f019605e401d800905c20224a6d803c81970c5489d8197060a0b5201dc03d00120b841a882ed07220ebc01d816b0fbe075201dc1ff1b060024170803b02b5023e01e800905c20d4417682ff072200bc0e781df010232840bc824d026a32ac0b5815b058e00ec0be4089a85200be093802f05f60024170808f01961cc4044815b00b633e407340cb82b6023c01782fb024e002417080cb03d637ac1e280e791de05e2065c00905c2049c01782fb0e1e03a2017c02f02b500de8988026805f00bc06f946101d605e2017c02f05b60224184803681131cc40784037806e05e467d8088806f4f4c093402f861200bc67d8179006e01ee39893bb03a900de093859d00120b84a1d84e3113622740f587c70f3e002c1698cdb0d360ccc804402f8612049c01e874306ce1a6c2cc87632032002c0f54009805e0074065803d071600240bc80e700f60bdc01b835702d6076a03dc00902f2166c086807b028600bc02d800902f2032c01e83b301ce0074373811f027604d46a3888520de07e40fd816b01be0d2c0ea824b014e083c084410d80f6050c065803d001205e4073802f003a049c09d81351a8e32640ad407b801205e4065803d0766039c017801d03be085ca76807b05ee04d4ac18cbf0dda33ac870859b02ed032e004817901ce056c065802f00b650a2065c8bb024d0026004946f021a0bdc0ad80e7005e007401e83b106c2085c09a80cb028504368f58009811e00bc02d81270792039c00e89cd0a2a056c18481430b3207ac1df80090e41039e017873100b6039c30580f081cf00bc398805b01ce03c61f4836681cf00bc398805b07d21cc489c8179005e00f437391a123461a2c03d8d2b01cd01ee01e83b305f600740a180810afe565417b402f85e600bc01e807b0e620d9c30591a128620f2c4d081790d16190c2af85cd01cf07ac670815a80f700bc073814303160bdc03d817902ae1d0c14340e7805e00f417980e702f20ecc03d8159021a06d4093859d294e51f466f872102d61b3c98e815b06d20b1466a87f328f1039e179933105f6056c017803d05e60ec408680e70d9e1b9c0e3812681cf07541e4910f048237fc0ca8191005e00f41d8811b03d608e416e82790f8a0b4434580f101cd046e00580b50289043644b88930219039e0178743024e00f4184869b07e63a4c08d81ea80f700bc01e839105e60ecc03d814302b208040938743294e3ecc0d593b901ce056a03dc02f007a01ec17d957720de1fc40ea875503d61a940ad407b80f606b4093407b874e075c17983cb24be1bc40e692590692190c338807b04a61b7c1088320840300bc01e83b318fa05ac179815903ff166c0fc41b5805e00f417982f723d60c3c0c5817905f6050c1d98c7d02d638640acc79920de043666a8239074a07aa017c02f024e04340ad839f05e605640bc8085093e050a0acd3a3001607ac0ac8887226203a201bc01d00b607fc0bc8037078627340a18497035f06bc3c5403783fe05e400e805b007a0d5c10081b50e6244e437382fb069605c48688036840300f41ab81270e860d9c80583fb02b507fe0ff91d1011d07fe1e4805b003a27340a1815b07d2474424b87310cb6049a0fec1b11e99076e2cd823c836b0e44462836105f632ac09a41afa0de05f20d6c8bb02b505d60ba808a82c74efc0b1417582c6068a066c0cd015205d408841a981d219ec578418f891a498c94082fc830b0d6c8c4805128e5034e00e813101a505ee60c8a8f1862314c1d7817e800318cc000415f83723e9209bc38d0e6a37d41ec412f80b63e6208ac3a5022a0ac2091c3a5001620141198115864e0ab2066c0a90982044a059c0b308a6114421c8ed4816720ac22b84412085023e18480898d361d0c1b38ff08017002c0c7400380060e441ea87f120de05f40bc405f87620ed45eb400b80160b8c02f868b067a017202fc00b05c6017c2c0942300b9017e171800b00ba002c345817b27f20b8c17282db0b421e0c3af812e8047008c1c783d50fe21fcc837878d27de2b6c89a8bca80bb322c580405980d603a2019c48b01d1002e019800b096a46f2005c00b05c601647de8fb722e2041c260921f1d4e3ee422b8b2a80b300cc8de805d098200cc3759171020e0b8c08280ff00b2112c1718b2a80b3487c7568efb1e42113490f8ead00b20a0c02f84911fba0a943ba87d080bb00cc7eb8107020a03fc26086eb1d623bfc792844d00b20a0c02f84911fce0a9402e405f976a03ac56840338d36002c0bd8fbd016600cc7eb8107058500ce6d082e30506023c758844900663e24a3d9433067e0d047e581ff00be01763ba8f76806700cc141805d0112) (ReplayFast.packedGroup 6 0x4dc00185a10e7616e409c84c1179e067c34281ef001a0c4c20e8f64826f166c0c34131800604c416e80ad02722e142f781358a720032098c38f06aa45f414e412f8982014c0548025234a052c20c87d6824f130405481c9138e02cc23b86ef0f99048e2e08002823f04740cd86ed2325046e87c955925ea13b436584150e9a420a086c21b034503e60379359241a0672078c1cb0346022a051c1c3014503be009801b015d00fe01f81711bcd0086010801b01e5039e0f2847700190116022807324f2039c1d28229015e4bec0a8802881cf10a4022927925964ec43c990f901ce175c2f1864e81cf16042668383194a13e206dc41d001903662cd959681ab330c06a8f0505223c3206ac28f05263ff2004c0090dfa09b2066c599007902ce23a80b30019031e21a800c817f0ffc00640b985da0ecc1ab838b057502d62638780801b009c0068c30804f566c001400d801a31740018d010006009c39d8bbd016a315c6698921017d02d60138c53177a000c29680b9146902866808002804f3174006c0d9016a0034013847b096a1c6c6d180c7014228d2063c3b50e36518406f8227273502d6001871b07a2315c06a8ad5016a022c14c822701b6314a05ac0d515aa02860018bbd004e1c6c11381a125c62ddc05a889727f21e349dc8a8e801b1c6c1e8827f0e360334063800307a2014c07385811552003405040e78e3603340638c5718a60b0406dc4c70b2a000c38d93d91832368c34d80270f8611ec6cf8ae9112d031e001859f004a46ac0298a8f004e0ca40638ad4819b28d406680d995aa03563958bbc819b0ed400185a30d12314c649801d0a5a315ca3384b118320cb4547403d86aa1cd41da8391042e00f2065c0f9235502d62d18129019a2a3c09880cb06aa30641e48431040e41d40c880ef00522ddc05a8123003903369fc8b768197089c094839116ee017c9fc800b07b22a3c3f9813324460bc462990f91c7d031e42d8b7718a63174a768cf7003a1e2c442820b125239a4061867500d5028e051808a818b156c2de40bf8f52306439d83b10b422a3c1c880b901160d5405f82db05ba2b545958b7702de07d417582ed061a08a41d28d7725220c7c36486d10252314c06b8787063655840418c57057e503205fc73b0172022c3d485a1277e30641aa83d102f502e639d83d10172328412885c08173321c54787a918320edc56a859b06b22caa047c4a715d102268d48002810b0ed409b407b80a6000a036c5bb000501962cf800280b746f4001403d85e22424a4f82d90a4e1a8c33386d50ac500eea5f90a10a0d00de26080cc8063474403a92a0805f02fc1c34009a16a0c1a001c031007607ac00482e100060bdc01b817902de0ee40e8802f06a60bb40ad94871e9a1e640cf932d15ea049a01dc03b005e0a54001803b0e62002417082f7006e05e40b783b903a200c41a982ed257e529c3cc879b0fba0e5c19d876b0592056a01dc00905c2000c17b803702f205bc1dc802f00620bfc02d859b018a050c2f090cc806f00bc01d8037192207aa01dc03b0e7a00ba01bc03b005e02140a181cf00120b8400182f700620d4c64486cf006e0ddc0ad403b805e01ec093802f010a050c0ad92e3112e1e340188003092e0bda017c15b006200f41c5800905c2000c17b8353007605e4017812706ce0c242b3403b80620e2c00482e1075e000c17b835305da0aea017c03b00120b8401e83af0062000c17b802f0e621a0c64482fb04d61b3c0b980db028500be00482e1075e000c17b803106a6085c017403b807a07ac16e803105fe0c14342812e80630074018807b006e0e7c00482e103aa0b9c9ef812708ce0dcc1e28179294e4e243cc82fb19aa051a01bc00305ee0024170816b02de05cc0bc806505f500c600e803d072200c417d803700120b8400182f706aa0ebc036803b0286075417885270d6e19d44dd830480db00f41c8803105f600dc00482e100060bdc0b9873100da0bac04481eb00120b8400182f706aa0ebc0ad831908d61fc40bc87d929623222044c00905c2000c17b803d06aa00c417d8391006e1cc403682eb06e602e4044808e81730024170913b0e520ce40bc408f8016075441889528113002c36382350e0901b6398803d072200c417d80370e0e0024170800305ee0d540ad806d0fe241bc3e287d92aee05e40ec83cd22763224891863f0c0e07ac16e834480db056c00482e100060bdc01882fb007a0d5418c81d503d635dc364852d026900c601e839100120b8400182f706aa0ebc0368031136e0f5439882db03aa5154127815b06e60dd418c81eb252208a4418906480630024170800305ee1fc43f9906f006247640bc40318f1a01b400482e100060bdc01e8355075e1a0c258814312120bc49dc81350d6e04a426685a50dca32ac380851d006213f2036c03d07220024170800305ee0d54093874306ce356c4db81790fe612c44438143210a15fc35b821e8077140c1c8800905c2000c17b8355136e23143f98179110e09ac074913103d500de00482e100060bdc01e8355024e0d9c36b859505b100be06581428007056c00482e1006e00f4001800b03d6016c017830305d201b40bc803b02860dc407480c705f501b605c941a8077000c01b800b007a07ac074830500d900de001805b289a00ba001c089007a00ec0a1808f01aa)))) (q (q (ReplayFast.packedGroup 6 0xdac1b4836d018e097c1a392b301fe030437c80c4804b0094029c1270005009605380f123da1f7c0128053224e3af406340538006029c8f68015004e0a5c0a94025814e03c48f68097004a039434d865d0cc20b5c406807e804b446c05380f1101a080c012402f805e05dc0ad8ed6805f3b840bc904a8003000c0458015001605d40538001005e130482d81c900a604740cc846f0166069430886ef003201d409780dc805f00040458175014e00bc029c015039203c403e8248805f00040458175014e000c00a800b039203c408e81a5003200bc2e081dd0e625604180814f00060ae443f85a100160b6c342802503e2080c0a682cd06a20a6c6f38172805f022c0ba80a7000603c40948001039205ac0058685000e0c040a78c87004a080c0a68735005d001e00586850252009c029869b000e00942ff80810176413c0bc8ee4800f002c003805f0405014e00586850252000c00a94231a0215b40128203019e021c1c883b303c61e2c83781fe805f1a6c0138147020a005400582db000e053410180cf059a0e440e881f106a20a6c11b82ed1bce2e243f887e5051a3c2a000c08b000205d2012d12700a9001e00a800b05b6080c067808707220ecc1ed87f10fe641bc3c6854703f10006053800301e204a40e4816b002a002c16d80d9000e080c067814d0002021c1c894a70f3241bc3c687f103c60d942b687788003002c00a8003000e033c06c814d0b3a080c00080ff004e051c05381c9031a05ac078859f0b0632c41b8814b0ef20b342f380050ac20afc08382711cb21c04367871f11321f7441b81f0800f000407f80030982002c34280a703920634078859f000e160c6588625029613942f380050ac20afc08382711cb21c0428d80251dae05dc77040078016000c3428d9b0002130400a802701b20f3c05381c9030606342cf80530b0217fc106942b099a0eac15f810704e21abc003802f0ad5014e078912700a601560128ed702c23b3a029c1c5219e10b42898270804b00340bc90328003002c001868501b2029c0e4816b01e2167c28191ab235200942e080530ada0afc0939127027e099437c86fb00aa3fac0008edd001a40e2000c17f02fa3afc75b80011dcd05fe76081872035015605380150016080c067808700aa05320bac027004504fe078912701cd041e87a86f90a3903ee09f91b281ef07c400e8aab16422cec2f48b3e802b068400180270016008c074857d002a022c053941b21660e7409480ad0192079c3ca889101ee48842e040f7834203a42be800b004e000c00a808b073a008ca0d8129014e42cc05680c903ce1e44408821903be168c25a810501fe1bac07d907501020dd43d380c108f206d200ac0f701d2009c0d0800300160b6c00a84c1020e041407f86eb0d3649ec0a3817516da032407d417581d205d40648b49171e1a4c10841758d0a03a41218efd00bf1cd40a6401581ee03a40d080030b460b6c344805f019205fc00a867719de05d43c6835510061fcca3c8c2a82ff068407480c90afa009c16d8bb11882080c13c81bc82eb068407480030b461a2402f80c902e9017e07b81a1004e002c16d80ad16da2d845c280d900be0d540bf4175800603dc07481a1004e0b6c8de85c1028e1cc412180fa81ef000c1e491fd01fe513c07b40fb80161a1434d80270176080c78840f78006168c1e491fd01fe1a2407b80fb034203a40059467015a03249ec8207004e008c0ef8f03011605d40d1880701ce1be437d81fa83ab31042968c448343002c0d08a6b03aa000c2c191a90159068610a82171542009c5458a7501d21cd40d04217800607548f4421580061bac8de42119d6205e47e5932502b63f7a0b9cec3205605cc811420b8bb21212101c027001608065b6867b01d107f60bb8ea8831f063c75641fb85e6099412f9565068d06be9a981490225043607a810c835706ac2db81ad835e06b20fac6ed0c51063e0c78ea683d73aa40b08ea683d322f4056419590420652015c02b000507962608002835b06b47dc411b806e046a0edd2790f4a04420eac0030b06168c08280ff0ff5049e3318126838f167c2c085bd099a51cc27c861b0dea03c465681c6839b07f475241c7882a41fc3a680f0838741140b09038837b04cc14541b5819219ec24c419f833e3f1c0b08fb8835f063c0ac8fb6835b04c47e941ab9f86063c7f2419f82ee063c7da419d9e3a058478d419b808e104c2c094f0818b154c0624197831650120cac42f05f9064e2178408801b1134006418f889600320c5c4b70019061e224800c82fb114c006417b8a6600320bcc441001905de21f800c82e710f4006416f887200320b0c4330019056e22b800c82b311440064157888e063a0a8d353045502061e88080828f561c1ca40d781ae1cba0a2c5950cfd050e00581928273160c8d98043112904de9dc8a9a80132b7406c8a9b184e00246224131888a0032095cc41003a53b454540d992ca000a05cc81500420582011c00b05d1002600480030b421cec05c93ef166e008c2dc40b98f5e1e2a011c0031a0213040068539166d002600185a102560d540f98023071e0d540b783b905b600245e58131017207d400e82eb074a08a418f812901b10026001873b06aa05bc1dc93ef026615e43c785390f1200340de86630106002400e8def026205bc19581a703e6) (q (ReplayFast.packedGroup 6 0x16f400140db8b6a000a06ac583000501860c580e8808b02a404d804500c2021e06d8fa480c3011405480a70002037c08180e11dee03540cf8fb503c2021c03040d5887643e406a82b115e103860018103013602a405380fd000205dc0b080e1029210ec68390f9082a16047b988bd0562186c08d94811fc10386001819f033a002c2558fbc81bf000c0008689035e037606e8fc502c23eda06ec16f02623ed202cc1e100b1011696580030152029c00080450b821a242dd8731035e06aa022c003000203f40818ccf21c210a438e804507ea22f41588ae681b705dc0b08fa325163ea2065c0cb1f8a05647e340cb82de05dc7e9403f807e166c065403f800634040f983d101ba22c43c580db20de224ca538d9d027a00fca1d40dd83e604a404cc003034e467c07880991232048206dc78b20de55dc63b40cb80060e3c1d98581038e1de409488b10f161e3483787f303f206cc49c40b590de000a018c0310006032c0b480b501b6032e0018c4d0b46310405d80cb0116420460880dd126215b42c180e915160cc423d81cf028a311206ec3110196022c0c487df1641032e0018c41189a2ec42cc80dd188a032c26091a90b8203a42c1873108f62a2c97181cf065d032e06e8c45034e032a06ec50303a9036e0018c4502d2036c0bd808a81b7000c0b48c4d0b2a2ec41df85a321021a2460880e9096a1b5c05d80db08f63bb2065c0b5011604d462040b580062ec462683bf0b4607642c091ab285613340658779096a005454580bb01d219b423c839d273609bc06f814316d900c606c8003067a000c62292a101be00c434580e101ba321c04d8a8b039e15fc0718581188203a423d80b5096a062c072c04d28c9038ea11800281c3000c0458c450bde05ea06ec1650d35012600180490436047407c91ab2352160c89f40c788e6031a039c64100c743a4000807300c501be0378108809b0004023804c819f3a640d981cc8187020c0dd81cc800b001426e40bf82fa05bc0988ec8812f449c20a820b09e50136026811280ef0ec41ab8dc6806b15e49718897110e4c54a838601113e1fdc3c68599071e073c1f993b912520f6c01a84e10fce11fc240847b0cfa01dc430408f864a1cdc0784087892203a2042c1c3026205bc819400b8c6e19949da923d0e1a002a03fc6592465011621485d702060004022938e80fb000408940619f7605847e4405786d244a2014c1eb001a05e47da4027a02a0584807402180423b2c0bc9030804300340b08ed2802b1cc42db8342801745c400f40098b0634ac5c48c872b36311400491cd01d2030c09e86c1179d002600e85831a562e246438c770012566c6228357010a03a2004cc8706022904004813b029e07b468b813d283603da004ca4118d615dc180801d0d7a160c6958b890726321c00091f1027a1c544468811006e15dc074867b017e065a000c001014200840148027027a0b6c00a80210052002c03e83910aba0f6c3f988870d7203a2000c02100c2005400080210052009c02b800300fe1ea4004407f804200a46358029002a00842ae80570002009c16d8391027a0f6c3f9878d27aa2a6a03ec02100c3009c0148c4480af015c030817480eb129464d40618006160ca11802900420004055869b1bce0b0a02bc021005231ac09a80008053000c02b80290b061de2014c029004e015c39880251882005456780d9189a0f042ce800100062a2c09984eb2b2e30440b581f50ef1015e06c8027005231340058b6d002a2b3c001859f01d211ec2bd913105de2212014c0d90006167c000801500160b6c014858305721de408291cd00c22b940a683b300ad0186074857b003a0d5c1c883b507ae015c3f882cf019d00a606c80290512036400a802903821cc401280d900021cd463893ef0f1641bc89a8bd680530e4400a80d900060b6c01480610b0201d418e954880eb2b94076947880c300a41c88001002a036416d806115b6142c5724061839e55243f887f320de224c3c693ef137a31c42ce947d294e505ca1d857f021624a40b6803501c500a61c8801501b2000c2cf82db149e2a84aa487f10fe633dc26284cd152e03645508893287641bca3e859d03a2023a012d42b0005008e2c180e0804300a4001802302024734030802300161a14000802102e2140c00a8f531a6a3eac0dc8f42804700042968003004a13040148021002a009c005802300c2349cad140238d0a05c428180231d3e06ec7af4023834e2464011807d1046464c092807501ce4ae41928225269501d622d9464804702cc331802280c3008428180010016080c0439577015a1e643c68cf301d1015624780e880a7057c79e402180a6000400a800b05b600840678055076a1cd402bc01d0f6603a202ac01500022b9429680a115b5014e0298015149e000400a8d270a5a2b6a029c001002a00a40108055025204cc56d86c900a60004192826303450156000839d002a0b6c9dc878d0fe614b456d80a100ae07041ed40538002005400581290266470c56d4029804e008c0018503001600942608663015642f423a8cff03ed00960bd8000804300540138ace800f00840b3400182ea000401280030602022c09387df02d6506c05391ed1d7a001a012c00300021ea40458001004a029c00180970ffe1f7c8f680f100c204ec107814b00a63d6420980291d7a) (ReplayFast.packedGroup 6 0x5600680028023000c007c71d23bd003602c81e500e5001e6838611015100160988031159e12d4074847b00061a2c11f8bb0800704c40088003000a001c006809b011607940078731002a00940bd8c44802b0794000815102925504100802e8023000c0028007001a026c04581e5001e1cc409880590002004401280d902a20524aa0805f005d004687c801102a255040f44011814205ec09e400f800600340028007001e016400080150022011c08480f300b2003400a8051024e00040f28003000a001c04d808b21f2011c09880e9006209d45808a5d07622b1c4008af1022a007200ac0590002000c0068005000e003c05281e521f21054209924b0bb203b415888bd00322ac40718b49003602f422f84d10029006e05d83f4803300040f2800d21f2016492582b1117a04c45b6841300060014003809b0116006409f81870712007403b8b48803304c45b680e903ca00fc535400f8136022c0f28059001e104c00c84cd09de0264007801b0002050422f806e80330794007841301da006420a861b00b213ec92590f900d2007c06d80971b2e05dc6c7401f9fa23f947818f7d0f5a3fb2006c005000e000c009400780b207940314005800e191c0f290e10bae000c002800d002610444148415028a011c042401383ca067a006c1e5000e438400186470bae0034208819e801b07948708005028a007c07680e303ca03f4102804301f2004c20a89ce800f0004003800d01fa0fd2006c0030bae0794006801f8152031a006c0590002175c0f2808d00060794006841110520612003c00303ca001c0228b00800f2c0404585d7000e19140988bb10116000c07481e5000204d40bd8bcb179e057c0ba8bd70d920ed400e8735100229d40979390800f000c0f2817b0c962f3a001c0070c7a18e431d81e50002007c07e800301160fd409a817b179605145e7401f800e175c0f280a903ca18ec014400780b20794000802301ce03840b8801f0e5a1c34096836906ea052c33280a1018a19cc3428061212a1b4408480f1009e001a011c023000201640f286650c22012c08493110051012e0f280230cca183c00080590c1a184c308959f259603f40f281e100b2000400180ef009614040f4404b827252141fa804a8047079405880fd014e024c04e82612596341c08c80230115009e5d88abf179e33145e54023826203a402c81e5000202fc01180e3020a04ec0188091027e0dd4156802707ea2d245d280c906aa3bca013c3f104ba009a011c1e5017e05ac09881e500020fd45d88bd7157e529c011801d06ae021a011c799110e04c45d880e90002008c53a8735139201c40f740bf8d1e06742558f4f03663e92058c05900020424988866103ca00a4054c82901e101660548059020607940149325039202c404540bb84ae04ea054c059020607940064015802a037a02cc1e5000202a4081805902060794997800101523ab40bc8fc6815347e42ec87110bae491487c935321d20b2c0328025099a00540eb836f07020abcac0409b83ca0012021cd350aca010c048c3c903220d72042c9190145018638e868503c2046413485d4801b063c0ad800d1f7101660ad81fc804302fc0104057800249dc12c8110809713c45e5404580060014000804a800b000c00080c721f209d40028003018e43e40789127274a420c01781a900060724078811d00020ac402b80d71bd6020459040058006031c0b3814f0395000e04880a7015201142ac806521d6000c002812f0d0a01640b3814f02fd01660d48084800b0114073800100b2001409480ba800b001404880a9008a0194875854f000203ec04040059a0e011402c8005000204a407380ba800b011403280050006048c04880a921d6029c04d86fb03c2030404240598006048c022806500b2029c0548125012243ac04d928b00c2411c0b0903a818302040d480d1074a0c8a02cc003012202a4022806521d6050c0604005800a000c04880a9008a019487580e70a9e15640a18059018203dc554808101750306060815902ee411a060d04d02de414a02cc0050002000c0878123008a019407180e70a9e156409486f90df6074c554817d010206fc1a58154800b000400180910152011403290eb014e06bc02c819e800701142ad854f0182040c07e800300090306060804501b6567404880a900ca43ac07180e70a9e00040a9811701f7046c0cf40c1814e011406d80a901fa0194073855b001603ec332863d0c72030400083f5005a2cfc5e786d7174903ee307870d0dfd030608180fd24b20d2c060818109b9000e07d80028017002c0014015802a000a004c0090005008e0118002830f47340014185838e000a0c1c255000505fe0cd80028237046c00141398272000a07cc0f9000505f61128002818b03140014175830a000a0b1c163000500de01b800282e70ae400141418282000a0b8c33d000505a60b4800282a7054c001416d8bde000a0b3c4e500050596658800282bf088c001401f803e000a0a6c7470005052e4908002828b1c94001414390fe000a09fcf59000504ee8fe800282631274001412fa7f2000a094d1f10005049e8d98002824b48f40014121a3d2000a085d1ab0005041e2e18002820b08240014101a30a000a07fc689000503de8c5800281db160400140e78b42000a071c5a30005038639d800281bf))) (q (ReplayFast.packedGroup 5 0x94c1fa8026801b03b406a800508ba006c045800302461cc403d8183009200840064025803203a40128fdd09163ee2012c003000a11b400c80e9004602540558017004a3eec7918de526163e1a012c00509163c6c03f930b1f01006600280010006008c08780950156005c00d80111faa3c7c01284631f6e3f4c6f28f8521a2432404481f50dda0124016877f0031008e074800300b6001407a806b08ba004401184a10d363f9c2478efe80473f242478ef6802f000c00280011f2a3e6400b8f97004611a42318f910916180c0188f1901ea3bc401c8193032a1ff2018c0011f26000c2518f9480470004001811102263a8c0178023036e086c79b40178002001400d80030c9a00c408881131d4602dc020808b004606dc00b8f36806300047cc80031f2a0014055809500623e4c01280331f2100c60008f9900063e542518f1901ea0154778401d89163c8a00ccf3b00663cfa009c037000600ec2b6805b02461cc4009801b011600140a68043028e05a40748031003200d40ae8a97150a225c1c885cf06aa221c00e84c90e2e4c54535825b14b900666158355003100d601a8599184626f401e404394ea2f5c4ac8ba5019a00c2009c005000610c40099467013e039201fc0030002044408681128077000c080403780060482008c00300223d4401781b3007d00460178003006e00440218fa68023001404f801b000600440b48121227d0046002809f012a006c001919300ca05cc08f8010806f00dc01d4043800606e479f403f80063e9a01dc0031d5500de00d808b006e000c7a88083000600040888113043623da01bc1b1005f006c04540298c0a0a4416f86910441004e07180128013002454d8c6b15ba2f3c09991350f321e3409b402588ba011c00d80ae804706c47a54021a696023a00fc01d14ba00ec59b401b800200dc0024011802202d2005c00b02da1a6a00ccc7115422424626401587ea2c02009c3c90122081a006c01d01a654040954005800a003493c800b0006032a005c0051a0e002a008c4cd2ac10036002800b0292000c08540058016000c026807d001a001494580b2801b03b49a9400b80060004005812300f60034010811100fa015c03286f90a42086c078400d80060374965800b800606b2003c00302450016001800100da01940ed4003800a000c0f28007008e052420a80a12145001e0038003001a00440f2802f00b2000400290f9056209d40d44007800a0794003400580061a6c00a8013000a07940018015002603640568637002201640008029023222f2002c00302861a6c0f280e102ca03640058011000a016400082b1048a099c040816301e1) (q (ReplayFast.packedGroup 4 0x2c30b809f00560172008c01d0016003c00680130036000c000801121a200544178066803b002c006801d003e1c74917401f802e007407a801909423bdc7e381571f69007600c8075002b001400b80ab0002002c007800d21a2005200cc0030002002c00b800f001a3e6c7eb8fdf00323ef40ab8eff01ea3c942518dc91f9643447c44019800a005c005800f00063f5c0068013003611747e584a30c4e20247928857105e45446b38f54802f005c005800300020444755801900f23aa42508eb1256202ca00cc01300060004088877d02250036001806502e6042c009801b00020064088800d0172028a00cc0050156002c001810b00261a14091873100ca05cc33a800116022974555801f00e244d200bc0170106003200bc01b0186022a005c02f002e030c005802f019e005e005800d807e00ba005c023000a000c0748019001a11a4231800b127622dc252801c801b00640028023004a1174118802300320014012845d0006016c0068f1d09421a6c792400d802e008c00c8005004a11741098003001a022400d808b029a02ac09187310026128c03f8f8300423c5496f934b09524442010caab004203ac014402195562c844f08b3a801b001404a802501d2006c045800300b605340008023021e027c055801301da041c2eb90a3001a) (ReplayFast.packedGroup 2 0x58005002e001c00880ab0df200b400d808b012a4b84231800f001a004c00080031a6a20bc02983f50a122f3a001c01b0016001400b80070022022c23186f9001e003400980030d1e13fc6f3800901ce03fa008c005002e02ac00c80110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36781 : (runProg 6 (evenMask 217) (s36781,get4 s36781 0) p36781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h56 h62 h72 h80 h87 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7560,(R u1 Z3 1)⟩,⟨Z768,(R Z4951 u20 20),Z768,Z768⟩,⟨Z1729,Z5642,Z1729,Z1729⟩,⟨(R u49 Z2527 49),Z6456,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R Z1091 u87 87),Z5131,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5960,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6664,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4257 u20 20) u87 87),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1309,(R (R (R (R Z5336 u20 20) u56 56) u87 87) u120 120),Z1309,Z1309⟩,⟨(R Z2188 u108 108),Z6124,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z6944 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z541,Z4491,Z541,Z541⟩,⟨(R u93 Z1496 93),(R Z5480 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3422,(R (R Z7413 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7700 u92 92),(R u65 Z28 65)⟩,⟨(R Z905 u20 20),(R (R Z4987 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1799,Z5687,Z1799,Z1799⟩,⟨Z2575,(R Z6502 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z181,Z4050,Z181,Z181⟩,⟨Z1132,(R (R Z5189 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u39 Z1983 39),Z6008,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2893,Z6778,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z441 65),(R Z4312 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1355 u92 92),(R (R (R Z5369 u20 20) u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2238 u108 108),(R (R Z6173 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3235 u61 61),(R (R Z7076 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z562,(R (R Z4576 u56 56) u120 120),Z562,Z562⟩,⟨(R u93 Z1528 93),(R Z5525 u87 87),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3467,(R (R Z7433 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7767,(R u65 Z62 65)⟩,⟨Z936,(R (R Z5043 u56 56) u120 120),Z936,Z936⟩,⟨(R u44 Z1827 44),(R (R Z5734 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,(R (R Z4106 u56 56) u120 120),Z244,Z244⟩,⟨Z1154,(R Z5234 u87 87),Z1154,Z1154⟩,⟨(R u72 Z2074 72),Z6050,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2975 124),(R Z6834 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z488,(R (R Z4356 u56 56) u120 120),Z488,Z488⟩,⟨Z1403,(R Z5418 u87 87),Z1403,Z1403⟩,⟨(R (R u44 Z2266 44) u60 60),Z6210,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3309 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4659 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1569 29),(R (R Z5552 u87 87) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6364,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3533,(R (R Z7451 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,Z5089,Z1025,Z1025⟩,⟨Z1851,(R Z5801 u102 102),Z1851,Z1851⟩,⟨(R u124 Z2669 124),Z6592,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z314,Z4195,Z314,Z314⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z5303 u56 56) u120 120),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2146,Z6088,Z2146,Z2146⟩,⟨(R u124 Z3029 124),Z6869,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z507,Z4422,Z507,Z507⟩,⟨(R u29 Z1473 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6260,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,(R Z7351 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4720 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5602,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2511 113),Z6414,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3582,(R (R Z7476 u16 16) u80 80),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R Z7639 u92 92),(R u1 Z15 1)⟩,⟨(R Z774 u80 80),(R Z4957 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1735,(R Z5654 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6464,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3875,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1099,Z5142,Z1099,Z1099⟩,⟨Z1934,(R (R Z5970 u16 16) u80 80),Z1934,Z1934⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6676,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z4266 u20 20),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1317,(R Z5345 u20 20),Z1317,Z1317⟩,⟨(R u44 Z2197 44),Z6132,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6987 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z545,Z4511,Z545,Z545⟩,⟨Z1500,(R (R Z5495 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2382,(R (R Z6310 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3434,(R (R Z7419 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R Z7707 u92 92),(R u65 Z34 65)⟩,⟨Z920,Z4996,Z920,Z920⟩,⟨(R Z1814 u103 103),(R (R Z5698 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6516 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4065 u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1137,(R Z5198 u20 20),Z1137,Z1137⟩,⟨(R u39 Z1994 39),Z6020,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u49 Z2908 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z459,(R Z4316 u87 87),Z459,Z459⟩,⟨(R Z1359 u92 92),(R Z5376 u20 20),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2243 44),Z6180,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3259,Z7091,Z3259,Z3259⟩⟩,⟨⟨Z567,(R Z4596 u102 102),Z567,Z567⟩,⟨(R u93 Z1534 93),(R (R Z5533 u87 87) u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2424 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3493,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7775,(R u65 Z66 65)⟩,⟨(R Z960 u20 20),(R Z5059 u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1831,(R (R Z5743 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z6560,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,Z4119,Z267,Z267⟩,⟨Z1161,Z5257,Z1161,Z1161⟩,⟨(R u45 Z2090 45),(R Z6058 u92 92),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2988 124),Z6839,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z495,(R Z4370 u87 87),Z495,Z495⟩,⟨(R Z1409 u92 92),(R (R (R Z5427 u56 56) u87 87) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),Z6220,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,(R (R Z7201 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4678 u56 56) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1591 93),(R Z5566 u87 87),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2493 49),Z6382,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3542,(R (R Z7456 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1034,Z5096,Z1034,Z1034⟩,⟨Z1860,(R (R (R Z5813 u56 56) u102 102) u120 120),Z1860,Z1860⟩,⟨(R u49 Z2688 49),Z6606,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u39 Z318 39),Z4211,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5314 u20 20),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2156,Z6096,Z2156,Z2156⟩,⟨(R u124 Z3033 124),Z6882,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z511,Z4447,Z511,Z511⟩,⟨(R u93 Z1484 93),Z5458,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6272,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,Z7376,Z3359,Z3359⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4917 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5608 u102 102),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2515 113),Z6426,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3594,(R (R Z7480 u16 16) u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,Z7651,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4966 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1759 u102 102),(R (R Z5659 u56 56) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2551 113),Z6476,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3879,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1108,(R Z5159 u102 102),Z1108,Z1108⟩,⟨Z1943,Z5982,Z1943,Z1943⟩,⟨Z2805,Z6696,Z2805,Z2805⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (R Z4278 u20 20) u102 102),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1323,(R (R Z5354 u20 20) u102 102),Z1323,Z1323⟩,⟨Z2205,Z6140,Z2205,Z2205⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7027,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z550,Z4531,Z550,Z550⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5509 u87 87),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2386 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3455,(R (R Z7424 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,Z7733,(R u1 Z38 1)⟩,⟨Z924,Z5006,Z924,Z924⟩,⟨Z1819,(R (R Z5713 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R Z6528 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z194,Z4078,Z194,Z194⟩,⟨Z1144,(R (R Z5218 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u39 Z2001 39),Z6032,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2933 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z471,Z4330,Z471,Z471⟩,⟨Z1365,(R (R Z5385 u20 20) u102 102),Z1365,Z1365⟩,⟨(R u44 Z2249 44),Z6188,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3264,Z7163,Z3264,Z3264⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4607 u56 56) u102 102) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1555 29),(R (R (R Z5538 u56 56) u87 87) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u44 Z2452 44),(R (R Z6348 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3500,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,Z7795,(R u65 Z70 65)⟩,⟨(R Z984 u87 87),(R (R Z5074 u20 20) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u44 Z1835 44),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6570,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4136 u87 87),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1170,(R Z5268 u102 102),Z1170,Z1170⟩,⟨(R u109 Z2116 109),Z6066,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3015,Z6847,Z3015,Z3015⟩⟩,⟨⟨Z499,(R (R Z4385 u87 87) u102 102),Z499,Z499⟩,⟨Z1414,Z5436,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6238,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,(R (R Z7299 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4691,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,(R Z5576 u87 87),Z1606,Z1606⟩,⟨(R u49 Z2499 49),Z6390,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3547,(R (R Z7460 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1039 u92 92),(R (R Z5106 u87 87) u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1867,(R (R Z5849 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2720 113),Z6614,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4231,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1278,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1278,Z1278⟩,⟨Z2179,Z6108,Z2179,Z2179⟩,⟨Z3044,(R (R Z6934 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z519,(R (R Z4455 u56 56) u120 120),Z519,Z519⟩,⟨(R u93 Z1488 93),Z5466,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6284,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3375,(R (R Z7403 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z722,Z4930,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5613 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6432,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3614,(R (R Z7485 u16 16) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,Z7684,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4972 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1763 u102 102),(R (R Z5668 u56 56) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2555 113),(R Z6494 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z176,Z3883,Z176,Z176⟩,⟨Z1119,Z5177,Z1119,Z1119⟩,⟨Z1948,Z5992,Z1948,Z1948⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z6764 u16 16) u80 80),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4292 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R Z5363 u20 20),Z1341,Z1341⟩,⟨Z2233,Z6152,Z2233,Z2233⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7070 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z557,Z4551,Z557,Z557⟩,⟨(R u29 Z1508 29),(R Z5520 u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6328 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3462,(R (R Z7429 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7743,(R u1 Z42 1)⟩,⟨Z931,(R (R (R Z5025 u56 56) u102 102) u120 120),Z931,Z931⟩,⟨(R u44 Z1823 44),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2603 113),Z6540,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4099,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1149,(R Z5228 u87 87),Z1149,Z1149⟩,⟨(R u39 Z2032 39),Z6040,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u62 Z2952 62),Z6803,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z480,(R Z4336 u102 102),Z480,Z480⟩,⟨Z1380,(R Z5402 u20 20),Z1380,Z1380⟩,⟨(R u44 Z2257 44),Z6198,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u62 Z3280 62),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u44 Z581 44),Z4652,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1565 29),(R Z5545 u87 87),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u108 108),Z6356,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3506,(R (R Z7447 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,(R Z5081 u20 20),Z1018,Z1018⟩,⟨Z1845,Z5778,Z1845,Z1845⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6582,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4174 u56 56) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1174,(R (R (R Z5281 u56 56) u102 102) u120 120),Z1174,Z1174⟩,⟨Z2136,Z6080,Z2136,Z2136⟩,⟨(R Z3020 u60 60),Z6855,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z503,(R (R (R Z4405 u56 56) u87 87) u120 120),Z503,Z503⟩,⟨(R (R Z1437 u20 20) u60 60),Z5444,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z6246,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,Z7323,Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4696 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1629 u16 16),Z5588,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2507 113),Z6402,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,(R (R Z7466 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z5120,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R (R Z5865 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u62 Z2751 62),Z6654,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u72 Z383 72),Z4250,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1292 93),(R (R (R Z5331 u20 20) u87 87) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2184 u108 108),Z6116,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z531,Z4475,Z531,Z531⟩,⟨(R u93 Z1492 93),(R Z5474 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3410,(R (R Z7408 u16 16) u80 80),Z3410,Z3410⟩⟩,⟨⟨(R Z747 u16 16),(R Z4942 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5621 u56 56) u102 102) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6444,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3620,(R Z7521 u92 92),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R Z7583 u92 92),(R u1 Z5 1)⟩,⟨(R Z771 u80 80),(R Z4952 u87 87),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1730,(R (R Z5643 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2528 49),Z6458,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1095,Z5132,Z1095,Z1095⟩,⟨(R u109 Z1917 109),Z5962,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6666,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4258 u20 20) u87 87),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1310,(R (R Z5339 u20 20) u87 87),Z1310,Z1310⟩,⟨Z2189,(R Z6126 u92 92),Z2189,Z2189⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z6945 u16 16) u80 80),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z542,(R (R Z4498 u56 56) u120 120),Z542,Z542⟩,⟨(R u93 Z1497 93),Z5488,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3427,(R (R Z7414 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,(R Z7701 u92 92),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),Z4990,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1800,(R (R Z5689 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R Z6504 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z182,Z4055,Z182,Z182⟩,⟨Z1133,(R (R Z5194 u20 20) u87 87),Z1133,Z1133⟩,⟨(R u39 Z1984 39),Z6010,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2895 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4313 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1356 u92 92),(R Z5372 u20 20),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2239 u108 108),(R (R Z6174 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3237 u61 61),(R (R Z7077 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z563,Z4587,Z563,Z563⟩,⟨(R u93 Z1529 93),(R Z5526 u87 87),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3488,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7770,(R u65 Z63 65)⟩,⟨(R Z957 u20 20),(R (R Z5047 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1828,Z5737,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6554,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,(R (R Z4107 u56 56) u120 120),Z247,Z247⟩,⟨Z1155,Z5242,Z1155,Z1155⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6052,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z2976 124),(R Z6835 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z489,Z4367,Z489,Z489⟩,⟨Z1406,(R Z5419 u87 87),Z1406,Z1406⟩,⟨(R (R u44 Z2267 44) u60 60),Z6212,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7197 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4660 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),(R (R Z5554 u87 87) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6366,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3534,(R (R Z7452 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1027,Z5090,Z1027,Z1027⟩,⟨Z1854,(R (R (R Z5803 u56 56) u102 102) u120 120),Z1854,Z1854⟩,⟨(R u124 Z2674 124),Z6594,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u39 Z315 39),Z4196,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u72 Z1239 72),Z5306,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 Z2150 44),Z6090,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3030 124),Z6873,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z508,Z4426,Z508,Z508⟩,⟨(R u29 Z1474 29),Z5453,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6262,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,Z7361,Z3353,Z3353⟩⟩,⟨⟨(R Z694 u16 16),Z4906,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1654 u92 92),Z5603,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2512 113),Z6416,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3585,(R (R Z7477 u16 16) u80 80),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R Z7642 u92 92),(R u1 Z16 1)⟩,⟨Z776,Z4960,Z776,Z776⟩,⟨Z1736,Z5656,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6470,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3876,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1101,(R (R Z5144 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1936,(R (R Z5972 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4270 u20 20),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1318,(R Z5347 u20 20),Z1318,Z1318⟩,⟨(R u44 Z2198 44),Z6134,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6988 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z546,Z4515,Z546,Z546⟩,⟨(R u29 Z1501 29),Z5498,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3451,(R (R Z7421 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7708 u92 92),Z35⟩,⟨Z921,(R (R Z4998 u56 56) u120 120),Z921,Z921⟩,⟨Z1815,(R (R Z5704 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2586 49),(R Z6518 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z186 72),Z4070,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1140,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1140,Z1140⟩,⟨(R u39 Z1996 39),Z6024,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2921 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z460,Z4318,Z460,Z460⟩,⟨Z1360,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1360,Z1360⟩,⟨(R u44 Z2244 44),Z6182,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3260,Z7136,Z3260,Z3260⟩⟩,⟨⟨Z568,(R Z4599 u102 102),Z568,Z568⟩,⟨(R Z1552 u126 126),(R Z5535 u87 87),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2435,(R (R Z6342 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3495,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7782,(R u65 Z67 65)⟩,⟨Z970,Z5063,Z970,Z970⟩,⟨(R u44 Z1832 44),Z5746,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2626,Z6564,Z2626,Z2626⟩⟩,⟨⟨(R Z269 u8 8),(R Z4126 u20 20),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1165,(R Z5259 u102 102),Z1165,Z1165⟩,⟨Z2107,(R Z6060 u92 92),Z2107,Z2107⟩,⟨Z2992,Z6840,Z2992,Z2992⟩⟩,⟨⟨Z496,(R Z4374 u87 87),Z496,Z496⟩,⟨(R Z1410 u92 92),(R Z5430 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),Z6224,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3320,(R (R Z7295 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4679 u56 56) u120 120),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1592 93),(R (R (R Z5568 u56 56) u87 87) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2494 49),Z6384,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3543,(R (R Z7457 u16 16) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1036 u92 92),(R (R Z5098 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1863,(R (R Z5839 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6608,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4215,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1254,(R Z5317 u20 20),Z1254,Z1254⟩,⟨Z2161,Z6098,Z2161,Z2161⟩,⟨(R u124 Z3034 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z512,Z4450,Z512,Z512⟩,⟨(R u93 Z1485 93),Z5459,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6276,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3366,(R (R Z7399 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨(R Z719 u80 80),Z4920,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5610,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2516 113),Z6428,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,(R (R Z7481 u16 16) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,Z7655,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4967 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1760 u102 102),Z5662,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2552 113),Z6478,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3880,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1111,(R (R (R Z5161 u56 56) u102 102) u120 120),Z1111,Z1111⟩,⟨Z1945,Z5984,Z1945,Z1945⟩,⟨(R u39 Z2807 39),Z6700,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R (R Z4280 u20 20) u102 102),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1327,(R Z5356 u20 20),Z1327,Z1327⟩,⟨Z2209,Z6146,Z2209,Z2209⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7067,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z551,(R (R Z4538 u56 56) u120 120),Z551,Z551⟩,⟨(R u29 Z1505 29),(R (R Z5512 u87 87) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6318 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3456,(R (R Z7425 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,Z7736,(R u1 Z39 1)⟩,⟨Z926,(R (R Z5008 u56 56) u120 120),Z926,Z926⟩,⟨(R u44 Z1820 44),(R Z5718 u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2590 49),Z6534,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4079,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,(R Z5222 u87 87),Z1145,Z1145⟩,⟨(R u39 Z2003 39),Z6034,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2934 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z472,Z4331,Z472,Z472⟩,⟨Z1368,(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120),Z1368,Z1368⟩,⟨(R u44 Z2251 44),(R Z6192 u92 92),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u62 Z3267 62),(R (R Z7173 u16 16) u80 80),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R u44 Z575 44),(R (R (R Z4608 u56 56) u102 102) u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1556 29),(R Z5541 u87 87),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2459 u16 16),Z6350,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3501,(R (R (R Z7443 u16 16) u80 80) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,Z7804,(R u65 Z71 65)⟩,⟨(R Z985 u87 87),(R Z5076 u20 20),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u44 Z1836 44),(R (R Z5770 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6572,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z281,Z4142,Z281,Z281⟩,⟨Z1171,Z5270,Z1171,Z1171⟩,⟨(R u109 Z2121 109),Z6068,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3016,Z6848,Z3016,Z3016⟩⟩,⟨⟨Z500,(R (R Z4386 u87 87) u102 102),Z500,Z500⟩,⟨Z1416,Z5438,Z1416,Z1416⟩,⟨(R u109 Z2315 109),Z6240,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,(R (R Z7302 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4693 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1624,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1624,Z1624⟩,⟨(R u49 Z2502 49),Z6392,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3555,(R (R Z7462 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1040 u92 92),(R Z5109 u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1868 u108 108),(R (R Z5853 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2731,Z6616,Z2731,Z2731⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z4238 u56 56) u120 120),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z5328 u20 20) u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2180,(R (R Z6110 u16 16) u80 80),Z2180,Z2180⟩,⟨Z3051,(R (R (R Z6935 u16 16) u80 80) u92 92),Z3051,Z3051⟩⟩,⟨⟨Z522,Z4467,Z522,Z522⟩,⟨(R u93 Z1489 93),Z5467,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6286,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3380,(R (R Z7405 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨Z724,Z4931,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5616,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),Z6434,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3615,(R (R Z7486 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7692 u92 92),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4973 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z5671,Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R Z6496 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3884,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1120,(R (R Z5179 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1949,Z5996,Z1949,Z1949⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z6766,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z429,(R (R (R Z4298 u20 20) u56 56) u120 120),Z429,Z429⟩,⟨Z1350,(R Z5366 u20 20),Z1350,Z1350⟩,⟨Z2235,Z6154,Z2235,Z2235⟩,⟨Z3211,(R (R Z7072 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z559,(R Z4556 u102 102),Z559,Z559⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5521 u87 87),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6330 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3463,(R (R Z7430 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7744,(R u1 Z43 1)⟩,⟨Z932,(R Z5028 u102 102),Z932,Z932⟩,⟨Z1824,(R Z5724 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6546,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4100,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1151,(R Z5229 u87 87),Z1151,Z1151⟩,⟨(R u39 Z2035 39),(R (R Z6042 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u62 Z2963 62),Z6805,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z481,Z4350,Z481,Z481⟩,⟨Z1381,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1381,Z1381⟩,⟨(R u44 Z2260 44),Z6200,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3296 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u44 Z585 44),Z4656,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1566 29),(R Z5546 u87 87),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6358 u92 92),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3527,(R (R Z7448 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1019,(R Z5082 u20 20),Z1019,Z1019⟩,⟨Z1847,(R (R Z5779 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u124 Z2662 124),Z6584,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z290,(R (R Z4175 u56 56) u120 120),Z290,Z290⟩,⟨Z1201,(R (R Z5294 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u44 Z2138 44),Z6082,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3023 u60 60),Z6857,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z504,(R (R (R Z4406 u56 56) u87 87) u120 120),Z504,Z504⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5445 u102 102),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),(R Z6252 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,Z7342,Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4706,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1630 u16 16),Z5593,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2508 113),(R Z6408 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3574,(R (R Z7467 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z5121,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5938,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u62 Z2754 62),Z6656,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u72 Z385 72),Z4251,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1293 93),(R (R Z5333 u20 20) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2185 u108 108),Z6118,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3089 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z533,Z4476,Z533,Z533⟩,⟨(R u93 Z1493 93),(R Z5475 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6298 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3412,(R (R Z7409 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4943 u20 20) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5624 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6450 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,Z7530,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,Z7591,(R u1 Z7 1)⟩,⟨(R Z772 u80 80),Z4954,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1733,(R (R Z5649 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z6460,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3873,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1096,(R (R Z5134 u56 56) u120 120),Z1096,Z1096⟩,⟨(R (R Z1920 u102 102) u103 103),Z5964,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6668,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z395 72),(R (R Z4260 u20 20) u87 87),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1315,(R Z5340 u20 20),Z1315,Z1315⟩,⟨(R u44 Z2191 44),(R Z6128 u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z6950,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z543,(R (R Z4499 u56 56) u120 120),Z543,Z543⟩,⟨(R u93 Z1498 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3430,(R (R Z7415 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3704,(R Z7702 u92 92),(R u65 Z31 65)⟩,⟨(R Z907 u20 20),(R Z4993 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1812 u103 103),Z5692,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2577 49),(R Z6512 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z183,(R Z4058 u20 20),Z183,Z183⟩,⟨Z1134,(R Z5196 u20 20),Z1134,Z1134⟩,⟨(R u39 Z1987 39),Z6012,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2901 49),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4314 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1357 u92 92),(R (R Z5373 u20 20) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2240 u108 108),(R (R Z6176 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3242,(R (R Z7078 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z564,Z4588,Z564,Z564⟩,⟨(R u93 Z1531 93),(R (R (R Z5528 u56 56) u87 87) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),(R (R Z6337 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3489,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,Z7771,(R u65 Z64 65)⟩,⟨(R Z958 u20 20),(R (R Z5053 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1829 44),(R (R Z5739 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2615 113),Z6556,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z256,(R (R Z4108 u56 56) u120 120),Z256,Z256⟩,⟨Z1158,(R (R Z5243 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,⟨(R u124 Z2986 124),(R Z6836 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z491,Z4368,Z491,Z491⟩,⟨(R Z1407 u92 92),(R (R Z5422 u87 87) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6216,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3317,(R (R Z7199 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4670,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1582 93),(R (R (R (R Z5555 u56 56) u87 87) u102 102) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6368,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3536,(R (R Z7453 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1028,(R Z5093 u102 102),Z1028,Z1028⟩,⟨Z1856,(R Z5806 u102 102),Z1856,Z1856⟩,⟨(R Z2677 u120 120),Z6596,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u39 Z316 39),(R Z4199 u87 87),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u72 Z1241 72),(R (R Z5309 u56 56) u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2151 44),Z6092,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3031 124),Z6874,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z509,Z4430,Z509,Z509⟩,⟨(R u29 Z1477 29),Z5454,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6264,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3355,Z7365,Z3355,Z3355⟩⟩,⟨⟨(R Z695 u16 16),(R Z4907 u87 87),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5604 u56 56) u120 120),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2513 113),Z6418,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R (R Z7478 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,Z7646,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4962 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z5657,Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6472,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3877,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1105,Z5147,Z1105,Z1105⟩,⟨Z1937,Z5976,Z1937,Z1937⟩,⟨(R u39 Z2801 39),Z6685,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u72 Z402 72),(R Z4274 u20 20),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1321,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1321,Z1321⟩,⟨(R u44 Z2199 44),Z6136,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u62 Z3169 62),Z7004,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z547,Z4516,Z547,Z547⟩,⟨(R u29 Z1502 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6313 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3452,(R (R Z7422 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R Z7718 u92 92),(R u1 Z36 1)⟩,⟨Z922,Z5001,Z922,Z922⟩,⟨(R Z1817 u103 103),(R Z5708 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6520 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z187,Z4074,Z187,Z187⟩,⟨Z1142,(R Z5207 u20 20),Z1142,Z1142⟩,⟨(R u39 Z1998 39),Z6028,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2927 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z466,Z4319,Z466,Z466⟩,⟨Z1362,(R Z5381 u20 20),Z1362,Z1362⟩,⟨(R u44 Z2246 44),Z6184,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3261,Z7140,Z3261,Z3261⟩⟩,⟨⟨(R u44 Z569 44),(R Z4600 u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1553,(R Z5536 u87 87),Z1553,Z1553⟩,⟨(R u44 Z2440 44),(R (R Z6344 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3496,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z7783,(R u65 Z68 65)⟩,⟨Z971,Z5068,Z971,Z971⟩,⟨(R u44 Z1833 44),(R (R Z5749 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2628,Z6566,Z2628,Z2628⟩⟩,⟨⟨(R Z270 u8 8),Z4130,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1167,Z5262,Z1167,Z1167⟩,⟨(R u109 Z2110 109),Z6062,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2997 u126 126),Z6842,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z497,(R Z4382 u87 87),Z497,Z497⟩,⟨(R Z1411 u92 92),Z5433,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6228,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3323,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z618,(R (R Z4680 u56 56) u120 120),Z618,Z618⟩,⟨(R u93 Z1595 93),(R Z5571 u87 87),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2496 49),Z6386,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3545,(R (R Z7458 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1037 u92 92),(R Z5102 u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1865 u108 108),Z5842,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2713 113),Z6610,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4219 u102 102),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z5318 u20 20) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6102,Z2170,Z2170⟩,⟨(R u124 Z3035 124),Z6896,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z513,(R (R Z4453 u56 56) u120 120),Z513,Z513⟩,⟨(R u93 Z1486 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6278,Z2329,Z2329⟩,⟨Z3370,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3370,Z3370⟩⟩,⟨⟨(R Z720 u80 80),(R Z4923 u87 87),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5611,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6429,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3596,(R (R Z7482 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,Z7656,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4968 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1761 u102 102),Z5666,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2553 113),Z6480,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3881,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1114,(R Z5164 u102 102),Z1114,Z1114⟩,⟨Z1946,(R Z5988 u92 92),Z1946,Z1946⟩,⟨(R (R Z2834 u103 103) u120 120),Z6704,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z406,(R Z4286 u20 20),Z406,Z406⟩,⟨Z1330,(R Z5357 u20 20),Z1330,Z1330⟩,⟨Z2215,Z6148,Z2215,Z2215⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7068 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z555,(R (R Z4539 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1506 29),(R Z5516 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3458,(R (R Z7426 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,Z7740,(R u1 Z40 1)⟩,⟨Z927,(R (R Z5017 u56 56) u120 120),Z927,Z927⟩,⟨Z1821,(R Z5719 u102 102),Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6536,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z218,(R Z4087 u102 102),Z218,Z218⟩,⟨Z1146,(R Z5225 u87 87),Z1146,Z1146⟩,⟨Z2030,Z6036,Z2030,Z2030⟩,⟨Z2942,(R (R Z6792 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z475,Z4332,Z475,Z475⟩,⟨Z1369,(R (R Z5389 u20 20) u102 102),Z1369,Z1369⟩,⟨(R u44 Z2253 44),Z6194,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 Z3268 62),(R (R Z7188 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z579,(R Z4619 u102 102),Z579,Z579⟩,⟨(R u29 Z1557 29),(R (R Z5542 u87 87) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2469,Z6352,Z2469,Z2469⟩,⟨Z3503,(R (R Z7444 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z87,Z3773,Z7808,Z87⟩,⟨Z986,(R Z5077 u20 20),Z986,Z986⟩,⟨Z1837,Z5773,Z1837,Z1837⟩,⟨(R (R Z2652 u20 20) u60 60),Z6578,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z284 72),Z4162,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1172,(R (R Z5273 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u109 Z2122 109),Z6070,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3017,Z6850,Z3017,Z3017⟩⟩,⟨⟨Z501,(R (R Z4387 u87 87) u102 102),Z501,Z501⟩,⟨Z1419,(R (R Z5439 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2316 109),Z6242,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,(R (R Z7303 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4694 u56 56) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1627 u16 16),(R Z5580 u87 87),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),Z6396,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R (R Z7463 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3850,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1041 u92 92),(R (R (R Z5111 u56 56) u87 87) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1869 u108 108),Z5856,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,Z6620,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4239 u56 56) u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1286 93),(R (R Z5329 u20 20) u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,(R (R Z6112 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3079 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z524,Z4470,Z524,Z524⟩,⟨(R u93 Z1490 93),Z5468,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6288,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3382,(R (R Z7406 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4933 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5618 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6436,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,(R (R Z7488 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7694 u92 92),(R u65 Z26 65)⟩,⟨Z883,(R (R (R Z4975 u56 56) u87 87) u120 120),Z883,Z883⟩,⟨(R u39 Z1770 39),(R Z5674 u102 102),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2557 113),(R Z6498 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3885,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1122,Z5182,Z1122,Z1122⟩,⟨Z1950,Z5998,Z1950,Z1950⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z6770,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R Z5367 u20 20),Z1353,Z1353⟩,⟨(R Z2236 u108 108),Z6156,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3232 u61 61),(R (R Z7073 u16 16) u80 80),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z560,Z4568,Z560,Z560⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5522 u87 87),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2398 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3464,(R (R Z7431 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,Z7747,(R u1 Z44 1)⟩,⟨Z933,(R (R Z5038 u56 56) u120 120),Z933,Z933⟩,⟨Z1825,Z5732,Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6548,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4102,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1152,(R Z5230 u87 87),Z1152,Z1152⟩,⟨Z2041,Z6046,Z2041,Z2041⟩,⟨(R u62 Z2965 62),Z6809,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z483,(R (R Z4354 u56 56) u120 120),Z483,Z483⟩,⟨Z1383,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1383,Z1383⟩,⟨(R (R u44 Z2263 44) u60 60),Z6202,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3297 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4657 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6360 u92 92),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3528,(R (R Z7449 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1021,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1021,Z1021⟩,⟨Z1848,(R (R Z5785 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u124 Z2663 124),Z6586,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4176 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1203,(R (R Z5299 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u44 Z2139 44),Z6084,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3026 124),Z6858,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z505,(R (R (R Z4407 u56 56) u87 87) u120 120),Z505,Z505⟩,⟨(R u29 Z1468 29),Z5447,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),Z6256,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R Z7344 u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4718 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1631 u16 16),(R (R Z5594 u56 56) u120 120),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2509 113),Z6410,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,(R (R Z7474 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3857,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1880 45),Z5954,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2757 u56 56),Z6658,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4254 u20 20),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1304,(R (R Z5334 u20 20) u87 87),Z1304,Z1304⟩,⟨(R Z2186 u108 108),Z6120,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z6941 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z536,(R Z4479 u102 102),Z536,Z536⟩,⟨(R u93 Z1494 93),(R Z5476 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3413,(R (R Z7410 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z750,(R Z4946 u20 20),Z750,Z750⟩,⟨Z1712,(R (R Z5634 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R Z6452 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3635,Z7534,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,Z7596,(R u1 Z9 1)⟩,⟨(R Z773 u80 80),Z4955,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1734,Z5653,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6462,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3874,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1098,Z5137,Z1098,Z1098⟩,⟨Z1931,Z5968,Z1931,Z1931⟩,⟨(R (R Z2785 u102 102) u126 126),Z6674,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u72 Z398 72),(R Z4262 u20 20),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1316,(R Z5342 u20 20),Z1316,Z1316⟩,⟨(R u44 Z2194 44),Z6130,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6973,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z544,(R (R Z4500 u56 56) u120 120),Z544,Z544⟩,⟨(R u93 Z1499 93),Z5493,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6309 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3433,(R (R Z7418 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R Z7704 u92 92),(R u65 Z32 65)⟩,⟨Z908,Z4995,Z908,Z908⟩,⟨(R Z1813 u103 103),(R (R Z5694 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6513 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z184 72),Z4062,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1136,(R Z5197 u20 20),Z1136,Z1136⟩,⟨(R u39 Z1993 39),Z6016,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u49 Z2907 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z455,(R Z4315 u87 87),Z455,Z455⟩,⟨Z1358,(R Z5375 u20 20),Z1358,Z1358⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨Z3258,(R (R Z7080 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z565,(R Z4595 u102 102),Z565,Z565⟩,⟨(R u93 Z1532 93),(R Z5531 u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3491,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7772,(R u65 Z65 65)⟩,⟨(R Z959 u20 20),(R Z5057 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1830,Z5742,Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z6558,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z266,Z4118,Z266,Z266⟩,⟨Z1160,(R (R Z5254 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u45 Z2084 45),Z6056,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2987 124),(R Z6838 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z492,(R Z4369 u87 87),Z492,Z492⟩,⟨(R Z1408 u92 92),(R Z5425 u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2297 45),Z6218,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,(R (R Z7200 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4676,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1583 93),(R (R Z5558 u87 87) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),Z6378,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3540,(R (R Z7455 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1031,Z5095,Z1031,Z1031⟩,⟨Z1857,(R (R (R Z5807 u56 56) u102 102) u120 120),Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z6600,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z317,Z4203,Z317,Z317⟩,⟨(R u72 Z1244 72),(R (R Z5313 u20 20) u87 87),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u44 Z2152 44),Z6094,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3032 124),Z6875,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z510,Z4431,Z510,Z510⟩,⟨(R (R u29 Z1483 29) u61 61),Z5457,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),Z6270,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,Z7369,Z3357,Z3357⟩⟩,⟨⟨Z696,(R Z4912 u102 102),Z696,Z696⟩,⟨(R Z1656 u80 80),Z5607,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2514 113),Z6420,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,(R (R Z7479 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z7648,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4965,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1753,Z5658,Z1753,Z1753⟩,⟨(R u113 Z2550 113),Z6474,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3878,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1107,(R (R Z5153 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1940,Z5980,Z1940,Z1940⟩,⟨(R u39 Z2804 39),Z6692,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R Z4276 u20 20),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1322,(R Z5353 u20 20),Z1322,Z1322⟩,⟨Z2204,Z6138,Z2204,Z2204⟩,⟨(R u62 Z3175 62),Z7011,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z548,Z4527,Z548,Z548⟩,⟨(R u29 Z1503 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3454,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R Z7726 u92 92),(R u1 Z37 1)⟩,⟨Z923,(R Z5003 u102 102),Z923,Z923⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R Z6524 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z191,Z4075,Z191,Z191⟩,⟨Z1143,(R Z5208 u87 87),Z1143,Z1143⟩,⟨(R u39 Z1999 39),Z6030,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2928 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z470,Z4327,Z470,Z470⟩,⟨Z1363,(R (R Z5383 u20 20) u102 102),Z1363,Z1363⟩,⟨(R u44 Z2247 44),Z6186,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3263,Z7144,Z3263,Z3263⟩⟩,⟨⟨Z573,(R (R (R Z4606 u56 56) u102 102) u120 120),Z573,Z573⟩,⟨(R u29 Z1554 29),(R Z5537 u87 87),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u44 Z2441 44),(R (R Z6345 u16 16) u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3498,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,Z7787,(R u65 Z69 65)⟩,⟨(R Z983 u87 87),(R (R Z5069 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1834,(R Z5754 u102 102),Z1834,Z1834⟩,⟨(R (R Z2649 u56 56) u60 60),Z6568,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4134 u87 87),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1169,(R (R Z5264 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u109 Z2115 109),Z6064,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,Z6843,Z2999,Z2999⟩⟩,⟨⟨Z498,(R Z4384 u87 87),Z498,Z498⟩,⟨Z1412,(R Z5434 u102 102),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3324,(R (R Z7298 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4690,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1604 u87 87),(R (R (R Z5573 u56 56) u87 87) u120 120),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u49 Z2497 49),Z6388,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3546,(R (R Z7459 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,(R Z5103 u87 87),Z1038,Z1038⟩,⟨(R Z1866 u108 108),(R (R Z5843 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2719 113),Z6612,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4226,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1266 29),(R Z5320 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2171,Z6106,Z2171,Z2171⟩,⟨Z3038,(R (R Z6932 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z518,(R (R Z4454 u56 56) u120 120),Z518,Z518⟩,⟨(R u93 Z1487 93),(R Z5464 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z6280,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3373,(R (R Z7402 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z721 u80 80),Z4924,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5612,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6430,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,(R (R Z7484 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7659,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4970 u87 87) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,Z5667,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z6484,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z175,Z3882,Z175,Z175⟩,⟨Z1117,(R (R Z5174 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1947,Z5990,Z1947,Z1947⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z6749 u16 16) u80 80),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4288 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1332,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1332,Z1332⟩,⟨Z2230,Z6150,Z2230,Z2230⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7069 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z556,(R (R Z4540 u56 56) u120 120),Z556,Z556⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z5517 u56 56) u87 87) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2395 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,(R (R Z7428 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,Z7742,(R u1 Z41 1)⟩,⟨Z930,Z5020,Z930,Z930⟩,⟨Z1822,(R Z5720 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6538,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4094,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1147,(R (R Z5226 u87 87) u102 102),Z1147,Z1147⟩,⟨(R u39 Z2031 39),Z6038,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2946,Z6801,Z2946,Z2946⟩⟩,⟨⟨Z478,(R Z4334 u102 102),Z478,Z478⟩,⟨Z1370,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1370,Z1370⟩,⟨(R u44 Z2255 44),Z6196,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3274,(R (R Z7190 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨(R u44 Z580 44),(R Z4620 u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1564 29),(R Z5544 u87 87),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2475,Z6354,Z2475,Z2475⟩,⟨Z3505,(R (R Z7445 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z7816,Z88⟩,⟨(R Z988 u87 87),(R (R Z5079 u20 20) u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u44 Z1838 44),(R (R Z5775 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6580,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z285 72),Z4168,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1173,Z5276,Z1173,Z1173⟩,⟨Z2133,Z6078,Z2133,Z2133⟩,⟨Z3018,Z6851,Z3018,Z3018⟩⟩,⟨⟨Z502,(R (R Z4388 u87 87) u102 102),Z502,Z502⟩,⟨Z1425,Z5442,Z1425,Z1425⟩,⟨(R u109 Z2317 109),Z6244,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,(R (R Z7305 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4695 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1628,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1628,Z1628⟩,⟨(R u113 Z2506 113),Z6398,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3570,(R (R Z7464 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3852,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R Z5114 u87 87),Z1042,Z1042⟩,⟨(R Z1870 u108 108),(R (R Z5859 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2742 62),Z6624,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4240 u56 56) u120 120),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1287 93),(R (R Z5330 u20 20) u87 87),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2183 u108 108),Z6114,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z529,Z4474,Z529,Z529⟩,⟨(R u93 Z1491 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6294 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3384,(R (R Z7407 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z746 u16 16),Z4936,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5620 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6440,Z2522,Z2522⟩,⟨Z3619,Z7503,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,(R Z7696 u92 92),(R u65 Z27 65)⟩,⟨(R Z904 u20 20),(R Z4978 u87 87),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1789,(R (R (R Z5676 u56 56) u102 102) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z6500 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3886,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1125,(R (R Z5183 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u39 Z1978 39),Z6000,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2839 u87 87) u103 103),Z6774,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4310 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1354 u92 92),(R Z5368 u20 20),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2237 u108 108),Z6164,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3234 u61 61),(R (R Z7074 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z561,(R (R Z4575 u56 56) u120 120),Z561,Z561⟩,⟨(R u93 Z1527 93),(R (R Z5523 u87 87) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R (R Z6333 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3465,(R (R Z7432 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7755,(R u1 Z45 1)⟩,⟨Z934,Z5041,Z934,Z934⟩,⟨(R u44 Z1826 44),Z5733,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2612 113),Z6550,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1153,Z1153⟩,⟨(R (R Z2056 u8 8) u56 56),Z6048,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2970 u60 60),Z6813,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z486,(R (R Z4355 u56 56) u120 120),Z486,Z486⟩,⟨Z1400,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1400,Z1400⟩,⟨(R (R u44 Z2265 44) u60 60),Z6204,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3300,(R (R Z7194 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z593,(R (R Z4658 u56 56) u120 120),Z593,Z593⟩,⟨(R u29 Z1568 29),(R Z5550 u87 87),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2485 u80 80),Z6362,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3531,(R (R Z7450 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1022,(R Z5088 u87 87),Z1022,Z1022⟩,⟨Z1850,(R (R (R Z5798 u56 56) u102 102) u120 120),Z1850,Z1850⟩,⟨(R u124 Z2668 124),Z6588,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z300,Z4188,Z300,Z300⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5302,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u44 Z2140 44),Z6086,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z3028 124),Z6862,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z506,(R (R (R Z4408 u56 56) u87 87) u120 120),Z506,Z506⟩,⟨(R u29 Z1471 29),Z5448,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),Z6258,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,(R Z7348 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z671,(R (R Z4719 u56 56) u120 120),Z671,Z671⟩,⟨(R Z1632 u16 16),Z5597,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2510 113),Z6412,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3581,(R (R Z7475 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1088 93),(R Z5129 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5956,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6660,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4256 u20 20),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1307,(R (R Z5335 u20 20) u87 87),Z1307,Z1307⟩,⟨Z2187,Z6122,Z2187,Z2187⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z6942 u16 16) u80 80),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z539,Z4486,Z539,Z539⟩,⟨(R u93 Z1495 93),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6302 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3417,(R (R Z7411 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z767,(R (R (R Z4948 u20 20) u56 56) u120 120),Z767,Z767⟩,⟨Z1723,(R (R Z5639 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6454,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3639,Z7538,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36781 ok36781)
