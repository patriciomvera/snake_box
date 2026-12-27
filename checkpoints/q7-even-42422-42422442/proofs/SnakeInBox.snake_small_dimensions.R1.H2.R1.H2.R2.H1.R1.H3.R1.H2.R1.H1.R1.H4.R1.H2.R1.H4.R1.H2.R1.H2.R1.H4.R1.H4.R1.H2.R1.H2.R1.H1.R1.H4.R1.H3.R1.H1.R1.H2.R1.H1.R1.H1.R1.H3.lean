import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s13262 : Store4 := (node (node (node (node (node (lf 1106053) (lf 9002857885867424759956) (lf 16040960233) (lf 16845684774)) (node (lf 95118293049483) (lf 1728707) (lf 3162467) (lf 76974940848136)) (node (lf 87421443301511) (lf 5436448785) (lf 7822284257551779889168) (lf 118756785651726)) (node (lf 3288653833) (lf 942183) (lf 17047289928) (lf 828752499980042276))) (node (node (lf 4630618117) (lf 12416622745) (lf 16443547861) (lf 1130512369261789222)) (node (lf 711647915559436422) (lf 1035937878814244998) (lf 10939924496) (lf 101164197019656)) (node (lf 101715094462613) (lf 64327135043605) (lf 112160387203096) (lf 14496743446)) (node (lf 15772000427) (lf 7852564549) (lf 1130512367248523272) (lf 891813885987192880))) (node (node (lf 11208302727) (lf 2056347) (lf 135256306680024) (lf 1130511270958104632)) (node (lf 79724190736521) (lf 114912455614601) (lf 900827140743299136) (lf 1044909887320358920)) (node (lf 156134677913620) (lf 1108004270019068102) (lf 1753246) (lf 108862791794726)) (node (lf 91277957943850287122169870) (lf 15638257863) (lf 1130534357749841932) (lf 1044953873959944260))) (node (node (lf 110511187370117) (lf 12819226783) (lf 3457297) (lf 1130534361642156102)) (node (lf 99516339626131) (lf 1053954476615417994) (lf 7526956208386795044880) (lf 127552744914956)) (node (lf 3557138469) (lf 1810635) (lf 15033810990) (lf 127556503011396)) (node (lf 35737416605713) (lf 15906726091) (lf 1130494775867523092) (lf 35737416605713)))) (node (node (node (lf 1597573) (lf 3825524759) (lf 15973843176) (lf 16845930564)) (node (lf 95118293049477) (lf 97926681115941660810297348) (lf 3309933) (lf 81372987424776)) (node (lf 118208171532423) (lf 123709085556881) (lf 6346382606463792283672) (lf 1044953870336065550)) (node (lf 3825606693) (lf 1876163) (lf 1835222) (lf 1071975469576732708))) (node (node (lf 11074084997) (lf 1548467) (lf 17114783975) (lf 1130533259983028262)) (node (lf 1187857) (lf 44535120453701) (lf 864780749122306076) (lf 14496628744)) (node (lf 101715094446217) (lf 134704738771141) (lf 7527082315773431414812) (lf 1107967979624464406)) (node (lf 59926672416805) (lf 15906676933) (lf 1130533257969762312) (lf 118760409694256))) (node (node (lf 13355835527) (lf 4094009373) (lf 134155989614776) (lf 1130531062167699512)) (node (lf 114358941221000) (lf 128107132035269) (lf 13423108168) (lf 972885280778911752)) (node (lf 990895282651873428) (lf 123709622509781) (lf 7527136367765052981292) (lf 13153894448)) (node (lf 1071952929991475342) (lf 16577781959) (lf 137998239137806) (lf 1071952929991475342))) (node (node (lf 900803497552822404) (lf 70922862534705) (lf 3350935) (lf 1130531063778312272)) (node (lf 99516071190661) (lf 114912724082885) (lf 6641530507245635469328) (lf 828739301008605196)) (node (lf 1026915284114751620) (lf 1126020867216195738) (lf 109964048269376) (lf 14497218640)) (node (lf 1482805) (lf 13429720636300764741676) (lf 138003206012948) (lf 1482805)))) (node (node (node (lf 1597575) (lf 1515577) (lf 15839592656) (lf 16846225512)) (node (lf 7527046286980976582794) (lf 8412670170696942895236) (lf 3277173) (lf 8559955857719852957704)) (node (lf 963853893275631750) (lf 14027399313) (lf 918821195603345432) (lf 107762072190996)) (node (lf 7046733833) (lf 1892547) (lf 1130484879457419272) (lf 1107976775717486630))) (node (node (lf 13221601413) (lf 1564851) (lf 16577896681) (lf 138001057775664)) (node (lf 26939175854089) (lf 44535120453641) (lf 918841537910636588) (lf 738665108900970504)) (node (lf 972861642219094152) (lf 9003002018649834406036) (lf 864785697058848812) (lf 11006246948)) (node (lf 846771849111306380) (lf 15369543845) (lf 1130481581190922252) (lf 129756868476976))) (node (node (lf 1122313) (lf 12685058221) (lf 140204511772910) (lf 138003206406212)) (node (lf 7748434236364146507923) (lf 128106595131529) (lf 14228676692) (lf 78074720927756)) (node (lf 87421510402190) (lf 14564384969) (lf 15033794604) (lf 16375513136)) (node (lf 3288719405) (lf 1621353597059760200) (lf 1130517865209397262) (lf 3288719405))) (node (node (lf 11476787339) (lf 12953567420) (lf 3195205) (lf 138002668978256)) (node (lf 6641530511650192507012) (lf 8707854109071898132676) (lf 10604380176) (lf 972886380558991372)) (node (lf 126455515504802) (lf 14832804045) (lf 963886881375420480) (lf 6789149506826970382372)) (node (lf 103916265447589) (lf 1067481769849749676) (lf 16845553686) (lf 103916265447589)))) (node (node (node (lf 1335443) (lf 466969) (lf 9224480056519836713138) (lf 16846340214)) (node (lf 3154255887) (lf 118210990497927) (lf 3416479) (lf 8559964864919107715080)) (node (lf 31337759301653) (lf 16309215443) (lf 95667712540696) (lf 7674737328758622568468)) (node (lf 7046897673) (lf 8929278100447367282850) (lf 1130494775062216712) (lf 972885282792177702))) (node (node (lf 4764803079) (lf 1466523) (lf 16443580633) (lf 16846094384)) (node (lf 44531361882121) (lf 57729259970569) (lf 954870335063883822) (lf 6789149491433807593480)) (node (lf 1286299) (lf 119311441748119) (lf 123156980547630) (lf 127554355527716)) (node (lf 8707709974640019669132) (lf 7047274567) (lf 137998104920076) (lf 972885284000137272))) (node (node (lf 4899151881) (lf 532543) (lf 3187075) (lf 1130517868967493702)) (node (lf 46732801155093) (lf 8560262138234951729288) (lf 1835203) (lf 9395634188)) (node (lf 1351843) (lf 14564368585) (lf 7527172397661583638574) (lf 14497022008)) (node (lf 3288719377) (lf 1908965) (lf 1130534357884059662) (lf 3288719377))) (node (node (lf 42333143965709) (lf 581699) (lf 3162439) (lf 1130533264412213352)) (node (lf 7822230220957683957892) (lf 7449747471) (lf 7084333429808762830864) (lf 114358739402766)) (node (lf 3825524773) (lf 123709823844560) (lf 1144026468960534600) (lf 828752495148138532)) (node (lf 134702591025301) (lf 17114718439) (lf 138003206029334) (lf 134702591025301))))) (node (node (node (node (lf 1138821) (lf 9002839869819446395028) (lf 16040960209) (lf 2056240)) (node (lf 95117487743109) (lf 1613893) (lf 3178857) (lf 972854494452875272)) (node (lf 118208171548823) (lf 44535388905489) (lf 1008911879311458320) (lf 972885281181564942)) (node (lf 7046832167) (lf 106994141370981130044981282) (lf 116561923440716) (lf 972885282657959972))) (node (node (lf 4630683653) (lf 12953526425) (lf 16443416757) (lf 1130517866820010022)) (node (lf 783705509597364358) (lf 8486466154191170060422) (lf 864780748853870616) (lf 107761266884616)) (node (lf 101715094462601) (lf 119311307530437) (lf 15033630744) (lf 747680004737122326)) (node (lf 15772016811) (lf 15638241477) (lf 1130517864806744072) (lf 118759604289584))) (node (node (lf 13355786375) (lf 9224227824150015983770) (lf 135256306679992) (lf 1130512370469748792)) (node (lf 114908697059465) (lf 119310502125705) (lf 918839888039215168) (lf 7305739390291907379208)) (node (lf 156134677913612) (lf 972895731106496662) (lf 1835166) (lf 127554489745446)) (node (lf 131403384938639) (lf 15638257831) (lf 1130485979371716622) (lf 1044953874094161990))) (node (node (lf 684626317392527492) (lf 17114325167) (lf 3391773) (lf 1130537660177088582)) (node (lf 86321931657349) (lf 59928820162629) (lf 7822104113566684741648) (lf 738667307924226060)) (node (lf 99517413499013) (lf 2056413) (lf 1008911881727377460) (lf 114362497499206)) (node (lf 4362477585) (lf 16040943819) (lf 1130511268542185492) (lf 4362477585)))) (node (node (node (lf 1138823) (lf 7986421799) (lf 130857723298000) (lf 16845946950)) (node (lf 112711552966797) (lf 8412670172896167502018) (lf 3285391) (lf 7305577260705321746440)) (node (lf 711652314142883974) (lf 14027432081) (lf 7526974227183351070744) (lf 82473304375316)) (node (lf 3288637449) (lf 1876131) (lf 2080982) (lf 828753594659766310))) (node (node (lf 13221568645) (lf 1548459) (lf 17114783959) (lf 1130534359494672422)) (node (lf 9346855575561) (lf 57729259987013) (lf 10940022812) (lf 127552476479496)) (node (lf 119307280490633) (lf 119311307415701) (lf 109961632350236) (lf 7305739397988488773654)) (node (lf 59926672416781) (lf 15906676901) (lf 1130534357481406472) (lf 118760543928368))) (node (node (lf 11208417415) (lf 12953559221) (lf 2089211) (lf 1130534360702631992)) (node (lf 10134659219) (lf 114912455598217) (lf 13423370312) (lf 972886380290555912)) (node (lf 990895282651873420) (lf 14564384981) (lf 7822284272944942678060) (lf 13959299120)) (node (lf 1071961176664260750) (lf 16577781927) (lf 1130504671069667342) (lf 1071961176664260750))) (node (node (lf 900803498022609030) (lf 11806208975238779568176) (lf 3375425) (lf 1130534362313244752)) (node (lf 117110136316053) (lf 121510062301381) (lf 7822122127965194256400) (lf 118756651433996)) (node (lf 1026919682161262724) (lf 15101305045) (lf 963882483328843840) (lf 127557308317776)) (node (lf 31339638464533) (lf 15906726061) (lf 1130531059751780372) (lf 31339638464533)))) (node (node (node (lf 1204363) (lf 466997) (lf 7986913395) (lf 16846258284)) (node (lf 7527046286980775231620) (lf 8412670172895966150788) (lf 3309941) (lf 82472499068936)) (node (lf 963857191877664902) (lf 15101206673) (lf 10604445720) (lf 14496727060)) (node (lf 3825606665) (lf 1892515) (lf 1130485978969063432) (lf 972878685722312742))) (node (node (lf 11074183301) (lf 1564843) (lf 16577798361) (lf 138001863180336)) (node (lf 44531361898505) (lf 57729259986953) (lf 954870334929666092) (lf 6789140484234552836104)) (node (lf 972878684850667668) (lf 9002984002601856041108) (lf 123156846329900) (lf 101166076067876)) (node (lf 1062952877763674276) (lf 9003074085041038983332) (lf 10403020812) (lf 130856380121136))) (node (node (lf 1677860873) (lf 12685058205) (lf 1148555360443678910) (lf 1130531062973005892)) (node (lf 1220629) (lf 119311039013001) (lf 1753251) (lf 972855594232954892)) (node (lf 104464276209814) (lf 119311441666201) (lf 7527136368864564609070) (lf 107764488110136)) (node (lf 35737416622125) (lf 1908967) (lf 138003205963790) (lf 35737416622125))) (node (node (lf 13624270987) (lf 12953567416) (lf 3260741) (lf 138004280311912)) (node (lf 7822122132367603810436) (lf 8117504253868195217548) (lf 6420241635954756255760) (lf 1044953870201847820)) (node (lf 126455045701766) (lf 14832803997) (lf 14362869824) (lf 972868789983297572)) (node (lf 103916265447573) (lf 1957999) (lf 137998776008726) (lf 103916265447573)))) (node (node (node (lf 1597587) (lf 4362543129) (lf 1675403390463279188) (lf 137999849750566)) (node (lf 96216999387275) (lf 127008023044231) (lf 3383707) (lf 90169080578056)) (node (lf 31337759301641) (lf 14430134419) (lf 7084360455804573614104) (lf 8560181044298291658772)) (node (lf 3154485291) (lf 7315726437) (lf 137997836484616) (lf 972891879862042662))) (node (node (lf 4764917767) (lf 2056371) (lf 16443580601) (lf 138004279394352)) (node (lf 44533509398541) (lf 57729796874249) (lf 954862087988478004) (lf 972868788104249352)) (node (lf 1302683) (lf 135804250415303) (lf 11678236718) (lf 134151425392676)) (node (lf 1062952877763625100) (lf 7986798663) (lf 1130512367516958732) (lf 882806690624864312))) (node (node (lf 79791760533807327459983364) (lf 12953575599) (lf 3318163) (lf 138003206422598)) (node (lf 46732801187861) (lf 8560262142083443769480) (lf 5756068777307456864272) (lf 101164465455116)) (node (lf 1368227) (lf 15101272265) (lf 7822320302841473335342) (lf 108864805060676)) (node (lf 35737416622097) (lf 1908937) (lf 1130538755930636302) (lf 35737416622097))) (node (node (lf 42334217707533) (lf 1614019) (lf 3211591) (lf 1130534363923857512)) (node (lf 7822230220957885309060) (lf 7449665551) (lf 1008901983706660880) (lf 14496677902)) (node (lf 2617548809) (lf 15101296856) (lf 963886881912291400) (lf 118758262046756)) (node (lf 134702322458773) (lf 16040911023) (lf 1130531059885998102) (lf 134702322458773))))) (node (node (node (node (lf 1204357) (lf 9002857884217955877012) (lf 16040927441) (lf 12349300792)) (node (lf 112710479126669) (lf 46734412161093) (lf 3211625) (lf 78074452492296)) (node (lf 118207768879239) (lf 14027432137) (lf 14362476560) (lf 972886380693209102)) (node (lf 7046897703) (lf 1892581) (lf 14362968140) (lf 972886382169604132))) (node (node (lf 9463472261) (lf 105565532881048) (lf 1103514964915290292) (lf 138003206160422)) (node (lf 783713206245908618) (lf 1035945575395639430) (lf 900809545872900120) (lf 108860778528776)) (node (lf 119307280507017) (lf 119311307530389) (lf 17046896664) (lf 828744798566744086)) (node (lf 15771984011) (lf 15638241445) (lf 138003205914632) (lf 1044936275599491120))) (node (node (lf 10134610055) (lf 4362575917) (lf 1108019664322756792) (lf 1130517868027969592)) (node (lf 114908697043081) (lf 128106595147913) (lf 12886237248) (lf 7674674271766769500168)) (node (lf 846763051944411276) (lf 1108004270019068054) (lf 7084333445201925619756) (lf 134151559610406)) (node (lf 855780147877691534) (lf 16040911047) (lf 10403037198) (lf 1062977069904658536))) (node (node (lf 7379382255801213173892) (lf 17114325151) (lf 3473693) (lf 1130538759688732742)) (node (lf 99516339658901) (lf 44535388872717) (lf 963853892804870160) (lf 6789140486433576091660)) (node (lf 125906229502117) (lf 2056403) (lf 7822338320538517733428) (lf 14497136710)) (node (lf 12148170899) (lf 9224444023324234301610) (lf 1130512368053829652) (lf 12148170899)))) (node (node (node (lf 1204359) (lf 7986421783) (lf 15973843152) (lf 16846028880)) (node (lf 7526974222789667537028) (lf 7822338331541218279556) (lf 3482023) (lf 7674512142180183867400)) (node (lf 7895918115861830975622) (lf 15101206729) (lf 810734804546256920) (lf 7674521155976508391444)) (node (lf 7046832165) (lf 1925351) (lf 2080992) (lf 118758396264486))) (node (node (lf 10000375941) (lf 1548443) (lf 16577781975) (lf 1130537658029604902)) (node (lf 26939175854093) (lf 40136939708425) (lf 864785697394393132) (lf 134149546344456)) (node (lf 119309428007049) (lf 9003002018649834406084) (lf 7822338307344378200092) (lf 7674674279463350894614)) (node (lf 59926403915789) (lf 16443547845) (lf 1130537656016338952) (lf 118761215098928))) (node (node (lf 13355901063) (lf 12953559213) (lf 2056435) (lf 1130512371275055172)) (node (lf 14161191059) (lf 128107668906181) (lf 13691543628) (lf 1044953869933412360)) (node (lf 105014031999119) (lf 15101272279) (lf 1008911881190506540) (lf 1769520)) (node (lf 1071961176664227982) (lf 15503777959) (lf 1130511268139532302) (lf 1071961176664227982))) (node (node (lf 900803498022609028) (lf 106115624304824) (lf 3408193) (lf 1130537660848177232)) (node (lf 99516339626117) (lf 130306155323589) (lf 774706006990356496) (lf 8707691942095406694412)) (node (lf 385063) (lf 15101305037) (lf 112163071557696) (lf 15571026024)) (node (lf 64324987297813) (lf 15906676909) (lf 1130534358286712852) (lf 64324987297813)))) (node (node (node (lf 1335435) (lf 532537) (lf 16577896691) (lf 16846274670)) (node (lf 7527046286980976582788) (lf 1630279) (lf 3187075) (lf 7305586267904576503816)) (node (lf 963857191810515078) (lf 1008921229187940496) (lf 7527046284777389129752) (lf 118757188304916)) (node (lf 7046897713) (lf 1925283) (lf 10402988040) (lf 8560118003799113007142))) (node (node (lf 13221666949) (lf 2056383) (lf 16577798329) (lf 138001997414448)) (node (lf 44533509398543) (lf 57729796874309) (lf 117660831809580) (lf 972867688592605192)) (node (lf 972878684850667656) (lf 9003002017000365523092) (lf 864786796570476590) (lf 108862657576996)) (node (lf 1062944631225090188) (lf 1892455) (lf 16845471756) (lf 134154915053616))) (node (node (lf 40133852274697) (lf 12684992669) (lf 140204511772862) (lf 1130533261996294212)) (node (lf 29139004497941) (lf 128107132035209) (lf 1753283) (lf 90169349013516)) (node (lf 104464276209806) (lf 14564384921) (lf 7822284274044454305838) (lf 108863999754296)) (node (lf 26941189365777) (lf 15638257865) (lf 1130531059349127182) (lf 26941189365777))) (node (node (lf 7453250302387237781643) (lf 12953551032) (lf 3293509) (lf 138004548747372)) (node (lf 7822230220957885309074) (lf 7449747527) (lf 7084324422609508073488) (lf 1062968268711362572)) (node (lf 1035923583015338118) (lf 14832738461) (lf 15033958464) (lf 8560036937906308562980)) (node (lf 101716973625493) (lf 17114718443) (lf 1130512368188047382) (lf 101716973625493)))) (node (node (node (lf 7158066364012550996100) (lf 106115288703129) (lf 13724904574675183108148) (lf 1130504672680280102)) (node (lf 96217938911371) (lf 1035945575462789314) (lf 89620802043920) (lf 91268592222216)) (node (lf 31337759285257) (lf 8929188018558074372242) (lf 105563317338136) (lf 8560226080294565445652)) (node (lf 11745468587) (lf 7047258181) (lf 1130504670667014152) (lf 1044953871946678310))) (node (node (lf 9597689991) (lf 1400987) (lf 16443449529) (lf 138004547862576)) (node (lf 44533509398537) (lf 110514274869385) (lf 12080930868) (lf 828737101985349640)) (node (lf 1269907) (lf 119311441649815) (lf 123157383200820) (lf 11140464678)) (node (lf 61026184060967) (lf 16040927463) (lf 1130531059214909452) (lf 972891881070002232))) (node (node (lf 84122371432583) (lf 12953575583) (lf 3326217) (lf 1130531063107223622)) (node (lf 86321931657363) (lf 8560262142083443753096) (lf 6346364587667236257808) (lf 114358605185036)) (node (lf 1400995) (lf 15101272217) (lf 109962840309806) (lf 114362363281476)) (node (lf 4362477613) (lf 7449976939) (lf 10403086356) (lf 4362477613))) (node (node (lf 42334217805837) (lf 1630403) (lf 3293511) (lf 1130537662458789992)) (node (lf 87421443301523) (lf 1712209) (lf 7084360451406527102992) (lf 972867688995258382)) (node (lf 7046750245) (lf 15101296848) (lf 14362935368) (lf 1044925280483147812)) (node (lf 6936804533563976614036) (lf 17114718383) (lf 1130534358420930582) (lf 6936804533563976614036))))) (node (node (node (node (lf 1335429) (lf 9002857885867424645268) (lf 15906709713) (lf 16845832248)) (node (lf 112711552868493) (lf 97926681079912863791333380) (lf 3309929) (lf 972855593964519432)) (node (lf 118208171532435) (lf 15101206733) (lf 15033565200) (lf 972891878251429902)) (node (lf 7046750217) (lf 1990885) (lf 14363033684) (lf 1044953871812460580))) (node (node (lf 10000343173) (lf 1564861) (lf 16577880279) (lf 1130531060959739942)) (node (lf 783713206245908614) (lf 1646665) (lf 10939990040) (lf 114358336749576)) (node (lf 119309428007063) (lf 121510599237781) (lf 94568469331996) (lf 118757322522646)) (node (lf 26941055082509) (lf 16443613413) (lf 1130531058946473992) (lf 1107986671322202160))) (node (node (lf 11208351879) (lf 4362575901) (lf 135255501242552) (lf 138003206307896)) (node (lf 114358941237388) (lf 119311039013061) (lf 918844288233209928) (lf 8560117987306438590472)) (node (lf 990878240020267148) (lf 1108004270018969750) (lf 1008901985585709100) (lf 12348489776)) (node (lf 1071961176664260774) (lf 16040911015) (lf 1130494775464869902) (lf 1071961176664260774))) (node (node (lf 900799099506311300) (lf 1581121) (lf 3359023) (lf 138003206504528)) (node (lf 117108525703317) (lf 59928551661581) (lf 83572547584016) (lf 747674507178983436)) (node (lf 810742502000967812) (lf 2056395) (lf 1008916280579260480) (lf 127556637229126)) (node (lf 16308936883) (lf 1941613) (lf 1130517865612050452) (lf 16308936883)))) (node (node (node (lf 1335431) (lf 7986274327) (lf 15973810384) (lf 2056408)) (node (lf 7527046280383705464964) (lf 8412634141899923931268) (lf 3195253) (lf 972858892499451912)) (node (lf 963857191877664914) (lf 123709085524113) (lf 900806797093830680) (lf 101165002326036)) (node (lf 7046897701) (lf 1990887) (lf 1130481580922486792) (lf 1044926379994775590))) (node (node (lf 11074117765) (lf 2056381) (lf 1144050111280365782) (lf 1130538757541249062)) (node (lf 44531361898509) (lf 57729796874311) (lf 918828892922937388) (lf 6125057697579801018376)) (node (lf 828746454143238280) (lf 8117540287063797563540) (lf 14362574876) (lf 91270471270436)) (node (lf 130303739076749) (lf 16443547813) (lf 1130538755527983112) (lf 127557845188656))) (node (node (lf 13356032135) (lf 12953559197) (lf 2056427) (lf 1130517868833275972)) (node (lf 14161207443) (lf 119310502109321) (lf 14228414548) (lf 1062968268442927112)) (node (lf 855771350710796430) (lf 123709622509721) (lf 14362705964) (lf 15570108464)) (node (lf 8781505959233624260750) (lf 1908841) (lf 1130512367651176462) (lf 8781505959233624260750))) (node (node (lf 9597722763) (lf 106115624304824) (lf 3178821) (lf 1130538760359821392)) (node (lf 117110136348821) (lf 114912724033677) (lf 864777999537930256) (lf 972885281047347212)) (node (lf 95668720124038) (lf 15101304989) (lf 1144026468423663680) (lf 747687701318516772)) (node (lf 101716973740197) (lf 15906480301) (lf 10403102742) (lf 101716973740197)))) (node (node (node (lf 1597579) (lf 4362543129) (lf 16577880275) (lf 16846323828)) (node (lf 1171471) (lf 12027736542807803314182) (lf 3219847) (lf 7674521149379438624776)) (node (lf 13745439023113) (lf 14430150867) (lf 7527055291976643887128) (lf 7674674278363839266836)) (node (lf 7046832137) (lf 1990819) (lf 16845438984) (lf 828753599491670054))) (node (node (lf 13221798021) (lf 1466539) (lf 16577667257) (lf 138002668585008)) (node (lf 26939175837705) (lf 44535120437257) (lf 11544059948) (lf 747672308155727880)) (node (lf 972878684850651272) (lf 9003002018649834291348) (lf 900815593589506094) (lf 114360215797796)) (node (lf 1062952877763674252) (lf 7449944167) (lf 1130494775330652172) (lf 135254426697776))) (node (node (lf 4899086345) (lf 864795044384964764) (lf 140204511707326) (lf 1130534361507938372)) (node (lf 46731190542357) (lf 8560262142083443769540) (lf 1835171) (lf 91268860657676)) (node (lf 319523) (lf 15101272277) (lf 1008911881324724270) (lf 114361557975096)) (node (lf 4362477615) (lf 15638257865) (lf 1130533258372415502) (lf 4362477615))) (node (node (lf 24740957921293) (lf 565315) (lf 3342661) (lf 138005085618292)) (node (lf 7822230218758660702340) (lf 5436399631) (lf 1008900884195016720) (lf 9529851918)) (node (lf 3288653861) (lf 123709890961617) (lf 7822338331533634011208) (lf 747687706687225892)) (node (lf 134702591025317) (lf 16040943791) (lf 1130517865746268182) (lf 134702591025317)))) (node (node (node (lf 4630585349) (lf 12953526453) (lf 16443662517) (lf 1130511269750145062)) (node (lf 96217938911367) (lf 963880284776317062) (lf 864780748316999696) (lf 9127198728)) (node (lf 84122774184073) (lf 1744981) (lf 109961363914776) (lf 101165136543766)) (node (lf 11611234443) (lf 7315693637) (lf 1130511267736879112) (lf 1071975469710950438))) (node (node (lf 10134560903) (lf 2056363) (lf 15638143161) (lf 138004682096688)) (node (lf 10035389090457605750796) (lf 128107132035271) (lf 900825489529700416) (lf 118756382998536)) (node (lf 1269899) (lf 135804116066455) (lf 13423067208) (lf 101166210285606)) (node (lf 61026049777679) (lf 16577798375) (lf 1130533258238197772) (lf 972886384317087812))) (node (node (lf 110511187370119) (lf 17114341567) (lf 3408145) (lf 1130533262130511942)) (node (lf 99516071190675) (lf 15772246155) (lf 6641512492847125954576) (lf 14496661516)) (node (lf 1466531) (lf 1810643) (lf 14362722350) (lf 14497120324)) (node (lf 3288702993) (lf 16040960235) (lf 16845537300) (lf 3288702993))) (node (node (lf 95117487743115) (lf 1663171) (lf 3318163) (lf 1130534364192292972)) (node (lf 118207768879251) (lf 5436448841) (lf 7822230214356251344912) (lf 972868788506902542)) (node (lf 3825606695) (lf 15101264080) (lf 15034024008) (lf 8560118002699601379364)) (node (lf 9002857885867424759972) (lf 1144045712696983726) (lf 11007123492) (lf 9002857885867424759972))))))
set_option maxRecDepth 524288 in
private def p13262 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x36c06c84da88b70bb43f641af805e06ba09cc03502710fa622d83e8835f0eac0d78168913303cc1024487887e08021acc0c5004a019a16dc35905b504f60fa8330827304f409c84868fd70ea401582cb0fd50a5e23c8039052d225e1d482c70fd70bb4147438d871a0fc2244c4890fd60a1a44ac07d0285224e08181509123040c0a943e187c209fa447c263039b10ac22a41c9839a08cc0e442e187fa0b82446c10502690b8613182e0828f0dbc0724085810a051a12dc25b038d222e06e831b01a12226023816e910f0c1c1b6837c90cf0dac433488586ba0dea441c36f06260df21f5c3ed07d60e62041c35710f101fe041807e91030d7443c407f80fe007243fc0eb066121f60bd878e9037093440d486d849a21b243dc317068521e6189837e90ef0d3c1bd4875844601b2439c3ef010e06da438c0ef0f8d21be1a6837a90db096c138486b86ae21a61b5837a90cf0d241bd486587920a82431c331065a00d43c248618066059a42fc36f02952176026829e90b70e9401481688f9f01143e748598092208a144c3210511215e1d882c708c105d6023817490ab00bc0b4484d87622132424c0331091214e02587f283f700cc1d781fb02d52146018828c909f0ec401b82928197032c0fa80f6909b00dc14847f586561fd2425c3a305921186018846090930e94423c1f502d51ff6026813e857f0f0415f8206824b04943fe4845875e05aa421c3850fd1210612887d4907f03fc068483d8082204a41dc3a502d120e61d8816a902f08cc0db4327876205a20e1c043102d05d60e18174864b0c9c1924831873a20c20d1c1a3073120de12e8270906b108c196439b873611f2419c39b07a120c623a87f6905f12141e8482d84ca1f323fbc0210fed0a261d08288905700ac413c3a3051d1dfe12787c6891b12343bf877103061de22bbc3210aed203e021829e8ff70f1415147f785ca1fea20ac449082a111a3c2c3a9051d1dd61b78146891b12343be817f0ee912360c281950edd05d61e3817488d31e14154878288b304e422c414984920522230c27b104d09e613c880e852f09e414b445d88d21172140c48d08c1081e13e8206819f0a0406747f584f61fda22fc27b0fe9115e09c845e81a304f40684419889a1062228c44b08a11156225845485c3112c22b427f84fe0b820a2c1390289051e09c814682d705640b5416982b205a20b7c15b02dd0a3613d828c852709ec14943e5889e0f92151c27d05450c76140831c82cf05640b34151827605420a7c13b029d0a3e13d828e851709ec145441d87921072414c04b1025025622580948fbf013c3ef47ed84f61fb2413c2ef051d06ee07e801c836b06d411581ba904b010c411c3c50fd105ce0ad83c702e51f8e02087e288ff0d7c1a0447588fe11d2410c1110026028a0b8c15b079605c23f1c15b0fc5126624c826a851309dc144481d82522072192c32506d1107613e804d067e0a8a1b8c37106610a8613e804305410fa61d08321083906ae0d5839f05ce0fa240fc12b103b009c03442cd87460cac166481b84be09c240cc12b004e019240bc27d07820b1415047dd82b61f7219bc11f00d10cce199835f066d0a4613d829087d30f741f4445b88b611d240ac277003e0a223f8c1210fe10b3613d80350599204e1e187f2859b0b34148481184ca054a243c32b01e511ee238847a88fb11f423fc3d108fe121a3f2c04f0fc90ca61d683290929029e13d80a6901f0eec14b429d824a00fc034410d80020432114c27d0539081e02482a08407081c11482028fbb013c3ee411382060d12087c113001a043a406c6890d5a07b434d480b82b200bc0b34809861a201e1ad837e82ab08b41138154900b032c07b480380de023a24dc13b09360da20a5c1390295125e037808c891f125c247480180de0282248c00f0731122e24584908673056c1e38398819f033c19c831c892b09ec167802b0521105e1cc844d082e0da2143c277050d11e624a84788fff1ffc400874302ee1ce2400c18d03061cba3ffc7310e9e05f439e47fd807e01923fdc277073a0ad414347f98ff202ec05686f88ff31b4405a86dc84eb032c079409584ca115a048c091000602520a9c13b02a503ee225825f08ad03d607a800501f509ce0ac8029075e07dc0b5406d84ea089c139406b80da000403547f7806a0a3200dc31b003600341a2834307920a823fac3a305151fce0ad8172888b108c22247f1819604423f7c27b02b200dc00e4493833a06c222dc45b09251fb61d88037051d1fae23f8474827f0f043f44075827e01d214fc27d053d1fa613e82a08fcf0f141e681c68fcb09f41e682a08fc70f2c0b9417582b605d222fc36f08bd1f860ce81ca81cf0dcc07342a584fa0a923efc15b079a05d2238c49708e11f761e6817281170dd404544538896114a3edc13b027e02823ecc19d038d09b6029869e843b087413647d782ba057c12147d5833a06da3e9c03d00ce000c050449988da118e24c84628fa309440d8449b819e054a240c27d078a013415040e584a603943e344598296051c12980f6814f0eb414840a5814a002c053438388b212041c144678936119a3e7c0cb00391f3609d81548f970c5c198426d849609b23e4c2510365022e09c808b08bf09540a5414980ee050c05f84630932117a073c13901ce05223e3c1390291) (ReplayFast.packedGroup 6 0x1694107833b0b5d079613e823f06ce08bc0ac828900d201d40db801d03ca059a3e5c4e90c211f0e11f836704760d9406180c500ea007405980d1053a19ca274c159074a13a219dc44d08960f2419d43ed889e113413e83ec819700cc06547bf8556008a3b9c037047e08bc42b8897036d13a6227844d04fa13a219dc33b085d1be619e885c8dc310b41a046d98556182a369c6d3055e0ad432646d38cb20aac32746d18cb60aac32846b588c206da343c11f10091a06227844d02b209ec1d88398891310143408313060e1222340c68706260c1c04886810d6a0c4c18380910db20c4c183809103061b5a35ac30d06260c1c04886d90a8a063436a454580821512343c313060e024436c8197060e0c4c202848981221b821d6c3ad0aa1064604a8191030e1cba22ac25f08a90cde12e8152860307dc1804333866621ec01f8027066d06ae01e806480430b9c01084890355098e00682628aa30dac1a487ca8493092444a41bb8d6a06ea0f2c0df03c90fb61e68398815f15440578685016e1b420e5c3ed015b02b434380b70da502d60e580b50d0a02f437c41a5834a0f92277c4ef0d921dcc366476f8ede1b340c186ba8f3b01340a842a3870a0a8a056c0ad01621a0a3c7c0cd01e501c612881b300e206da0f7c41f03de18ec2cd83fb830e186a0ccc3fb03311d3e34f874f030e1cf21fdc3fb0326065c324477d84ea06c2277c4ef0f820ab43e1477385561b2a277c2b305721efa0eec4ef03c607720f2c31b03c91dbe0c081970f3914c61d18290817702ec29841bb8ef61e340bd86be81c3094c0dd820103fe056407046b58ede1aec0bb86b48edf062c0c087728def1a9c3b581910e6d1b061478007073113e61c5839507e107960f2883e871b0e141c644ed83ea13e205ac1cb016202d435341dd89da07742774419805a106205cc3a9051502ce013841900d102be05880ad0d0102ae05c80af0dba02ac35340af815e02cc34046b780861516014806681731be436880b90d09072e37b81cb0e9507c6014816283df07c40f740bb81761b7405b86a6817702ec05e86808a631d2c451869e89e705e439841d189e6074227cc7ed03ee0cca0e8c1d10a8a077c27c44f383c613ca0d6c7b10dd606b43bd44ef8a62077c27744f383ae077427944f5801621c20e8c1d903a213d2358c00d000203e22b1c80b10c20512071c08901c605122abc265039a04422a8c6d90d3e02ac37b40538006014a0b7c00300020282097c02900c5012e0b7846b009604ba1d3c3a70849153600680f688cb109c18c83408843109c21683ea882f0f2420b424f849e20da140c2d3103102fe2328281017d0cbe197833108420a3a2a3c25d049a09c2274c3c10731119e1d2816a87fb00a40b540478786011a1fcc03710710fd610982150ac50dce002800d00c50c06017884484eb0054003808c839702cc34f408f83960ff40474263800203ca0cdc2750335072e0058001011d005e00b854310fe16320cdc1fd060205a20b9c1cb02e6071204ac6ab0d3a05f434d40538002028a00bc01708ce02540cd80530a45066e13184e8812b088404a40ef88460dcc077409f860221540fe409580da0fe41fa858d002e078404f809507e609640cd8522860307f41d78200813f01b400b81e1013d066e10d819a83c307842a3855681df03bc180454783b607542a6430186961f2a0a4c3010291063e0c7878e8a730d941b1832e88cf07640ef8546817f0c0404c80be883f107c3be887d0d81107e20f818703221dba0a0c24701ae050220fc6b102fa1ada084c109029d079e18c8427083e079a229c355068d10a6012806287f706642ce81950b4d06662cd8631033218ea10fc02500c9005e00b8575043e0fea1fec00502210fee00b83f980da15d21f6c6eb0d7e02ac38041c187da0fea0b8c1710fbe05bc0258346802f078c2c681c10152005c45043f583c60884453424580ee1b62069c0d3028106e611981b8833715440cd84670489050e1238142833715840cd855084c705b42b0423d820a0a641a341bb82be2292080c1010375058e01e8066813f14e40548162813b027c04e4163814a1bda038c163092d005e04a826500e2005a11bc41307d103b63e6806f113d005e1fc83f504a2099409d87cd113e005c037825107da05940dc40718f9a01c444f40e181c203b400e41c188a610a41fe8263033a1f5a0cdc19b0381068e11b822b047a068a04ec09d0039106606f801c83cf079c20c43e987d2008a453c2150e8d22960f2801c8faf071c02381ca83471f5c0d1824283c3076c0f08546808f011c3f9480382961f1c01688028ff31fe436c874b015e1bda451c0b90db1005e22582650f9a227c3eb801700e20e640f382429143029437b8539813214e244fc1530f9a011405145c584ca17140a987cd08562086022882090e3004c08844e98d3e1cf4235c04102dd07be0f78242834306841f241c18132070213cc25304f1119e233846a87f709440b2819d03650fde1fb83fb07310a2602184e88047008c144427986e621c201dc03b04f1227612e87cc864f00dc193482b85a220aa44ac4991129226e1b6830706f1091612281e104d521fe1fe80948b8b099422a45b3884621fa0a1c0790285114e13183fd08a513a6160835889bf16cc05585c48923004424840db81b6137c06b84e881b7)) (q (ReplayFast.packedGroup 6 0x8fc226822f02b20ef41cc800902d206dc1788653074a0564226844f077a0e64004816b02d205d430f8491013e01fc11f83630c6606042cf80c1025e039403842d3813e0b4c32742f380ce0b5e09682d685e3027c32782f505ee195c2e6817501950b4e17b85cc853b0bd432b42978872199a025c44f089a0564025416785ee175a0b2c2f70b61012e1d2804a827b07dc29c8424825716a40cb863c824f049c30e81950c35049e0c281830c61032e30f81830c6503161888062813f027c0b28607032a180a04fc0c50c3210dc04f82950ce60ee433980cb02ce1944020836306ca00a4139832d0cee049c2f4881d03ea04a42a64127873a0bca065c6510ce60e74020836306ca0c4416c8273065a19dc06582f30bd1032e01481f502520dcc07b40c5827a04ac304843d013e0a7409380c5063e032c30b83210bbd0316169839d013e0a74062843d077601041788033052e16b42c882f388ea008a14bc815052e11ba178c041070a214c17885ad030e18b2178c39d08260f44242848f08350b4e04f829d024e031421e867d0b4e0e8420982d308e6122c20d831f0642032c2f542d38742010401188150bd60c7c065429d8c2201041dd839d07a2120c23c803b0be1087623e803a8257027c339813d0256059e2d281970c7104f609e860e804300842de413d827a059604f8610827b04f41ce83bb013e01041e8848308f200ec0cc80c50be104f604f86530c820654319412b805219441ce83bb00820d8c1b28273065a19dc1e88485090611c423c87bf007617a42fc81f50d0d031601482d3053900ce0198846813f0f6c1e983a50082113c226815909960e6204dc23f045e026a025c3d707310106025804107f20a9c426805d059a183a020c0410676182c2cb82ad0c1101fe1b3836305e606bc178405d845e0d8c11d83650846121c198404b8c220cec020860b0566165a020c33b054e08fc117802900960174233816707f205ac1d5807f0cba1b4c368804100d6026e06281b680830104310812d030a190a03fc05d07f200a4233804b00820cec153807f0b5e03140358609055618ec339812d013501fe369807e80bb012c01e833b00ba0044227844d02b2027c369812b0cb2173c32e83a50b660e62095c04b0676017404f86d30022113c226815900fe0e941e98398813f0a9c117823b064e1fb442685cb00d603ac04f8639025a059204fc04b0082017414182a7064e1a043f685cb00d604f4095803d007e087404f412b8c4a04b4095409f854e01ac2e185d1055e174c308812d08660ef404f421d827a0a9c02e83270d021fb42e5806b05060bdc17d866b077a18440c2821c827b0a9c19d804b00ba0c9c34087ed0b9601ac01e86590b9e04f432e85b3877a16ca2e5c23f045e21ca2d9c2f90cc102ce17a85d880bb0cec153823f045e017403580c50c1602cc1558609064e1fac0db45938ee60c9a059c33b009600f4020803f0c160044227844d02b2164c2fd85f3074a0e641df83bd016610fc2fc45938c16113c22681590b26189c2e383a507320ef417d862a8b27113c22681590b2617541d28399077e083c2ed45938c16113c22681590c220e941cc83bd05f6185202ec04b007e0104008833b089e11340ac805d0c4217d409e865d074a0e641df820f0cc904f6025833b008218840c28643025a04f202ec04b00820174155821d04220614095c22f0476189430f812b02c90876117823b027a04b4095864102cb0ca4100413d86760a9c1b183650da2191c426827302790176025803d007e010402e8611077e0ef411080b30c7e0bec2e440b3813e17f417d85c2813f027c2e3817f0b95027e04f861d041a18ba04fc2fb02fe192a04dc62702fe192202ec235047e012c01e8041038a0174008844f089a05641cc83a502ca18ec10e81d0809700a419d82a7047e08bc034804b04f60e240b4816b01360d640db809f0da2101c339409f854e01a4117823b0fae10e430886d904f6182204dc2a7045e08ec32d86d30fae10e432e807f8ca60aa4334404b854e00a40338069047e0d9c117823b009602cc03f85b3106e0fe203fc367047e0a9c0148067009602cc0098069067608bc11d81590cb6207c096809b00fe027c0b3409b80520a9c034833b06ce08fc033804b0166196c0968075013622242c986090552182a2c9c6370c8a05fc31140b386b2030c03a404b80520a9c0348067047e08d411d836502b200742c985b306b2030c2d780b301a2048c0b9804b0c72191c0bf86248b670a9c014806906760d8c1b2865b07f216cc426465b8ca2196c15486668b5f08fc117816702d60eac0db4593853a207c068433b8676182415385af0b261adc11f822f100920de19487d690331adc274823f045e194c402c32710e61fb22d7c33b09d216bc32987df89d205641d883ed0f97189c0c0863a8b5f0cec1538197030e16bc3f2861e8b5f05641d883ed0c35164e0ac833b0b3e0ec420bc3ed0b3213a440285a6867709f4227836704820d8c0ac87cb05720cec1f684170fbe013402185930b32083c2d747df8f960ae40ac833b07da0a9c15a87df10171664402c1830b351f7e0ac827d07da08fc1b3823b06ca00a435b81690fbe0a7440f80d1003a01fc03a80c30c6e060c31147df8c72060c31247d7903e04b4100433b8f960ae41538843009a013c02185930b32) (ReplayFast.packedGroup 6 0x166c04f802100b6007c1d8827b089e113419c807e80b7017400f832707ce08fc11781b70d02032c04d83c700b6197431a81830c41016e04d801f064e0f9c11f822f036e030434083c700ba0bdc02d409b803e0c9c1f3823f045e06dc04d80b30183007c1fc803704f608ec1b281590181026e00f832707ce08fc11781b70196026c33040cb803e0c9c15e86b7010e1fb204dc3e7003e0c9c11f822f036e007c04d82bd07f200dc13d823b06ca056417c85cf018300f4060806f1002018c3f781010832034204dc01f064e1fb404386b7029d017600f832707ce08fc11781b700421a041fc84e9077a026c168882b109a021c03580eb00b902ce17b80b28137168403fc2f50b55014622283f8809f00cc198404b80a208fc12082350332065c0f7404185b6213a01cc2f50cf500861f382fd003e1a0401084e9005f0f1420540218042185417a860a8043007c34083c7077a00ba00fc02105fa007c028812b09d200e41e6804f0fca0a941a882dc8073007c09584e9005f05943e5401f80420bf403f801f008208fc1178159005e0e94274864d0b4200a442d84670136197c0db82e300721984169804a8073113c22683bd00720e6204dc01f09d219341d2802105fa01fc020844f089a112c0ac81af0b760b9401c839907aa15e2017c02f0255012e17c85ce805f0564025809b005e16a41d583ed1015027e0c18598805f00bc309827d089e11340ac83ab07da0e641e2863f030618aa017c159005e19541d583ed019500be02083b700420e741e8848508e21fdc021802904fa0bf403f8159005e06bc1d583ed05e100be11783630b7e00bc17c85d68137012c13e802105fa01fc020844f047e113411a81590cf2194c2d381af075616f41f683990c760b9431383c50cf6071c0de8559058619ca025c04b0c2218243ee802105c600a41f3827d05fa01fc020844f089a056420583c507320ebc04d86250c5a010c1b183650586207c2f083350aed026e0218183030a18c431c82c3025a01a2025c09f0b4d00be060806f092e018c00e80dd0f8d008600f80410c1a00bc1f3813d0096026c32e86530b4e0e7c30182890042059a04dc4e90b420b5442d84050136053c330404b827a1834017801f0082113c226836306ca05640b4864d0cba09dc1cf83a5030e212402585e5066a198c011832108de055c268839882af0ed41de83bf07861984332862107ba104c0ab8382830f007c321801f032618d20b4c13d09d218ec0c087dd0c4d027e2cd87dd013d059e16088250c2905960cb83fa827b04f4301404b889a0ebc0fd804a829f00a41f98041047e08d42a2816300ce18842e781cf007e06fc0a78536827b183401783e7025604f4014804305821adc061809b03ca0a8c0b4413d8256065c0c187dd0b3104ae00f860a805f007c020812b0c9a197c1d58635080e197409e85a1005205ac0f481950c8609cc0fa8663005e179209ec4070cba04be0cb86348257056413e84e9025619e41d583ed0c76189c0c085a70052010c16086b70f8605aa095c159025e0fb41d587e5058204aa097c603013f060c300404b887a04f2017c39d00460fa42388381105d007e04f829d003e00bc334804b0cda04bc02081af075618dc0cb81950306168c322862300521f8c01985af0cde08dc2f3412f813e00bc205801f013e0a740178669073a0ee40208637032e060c2d186230fc60f1c3378853043a17da025c637032e06542d182730c8900be00f809f052e027c00f802f080219ac17d85d1008e007c04f866d005e10043358637053a010411f823506c60d9431181c7037a05fc32288490bce0cd4190855b0972012a017c09f081a007c04f83a50082113c11f844d045e08d40ac83bd0732002441d8637036e19c4017864504de09a41ed84c0805f007c14e809f06c60d9442483010bce0cd4336832109a1007e14e809f00fe0104227844d02b2007c01783a5077a12441cc8009107605ac200823f045e06dc09782e3007104be00483630c7a059c0ba8629030216a4060842901ca125a017c29d025e0b8c172802f0cf206bc2de402f803e0a7409782e5005e061c0d78164830f007c14e812f05ca061a097c01f050e04bc0d785bd05ee00bc2d8412f850e007c04f829505e618ec2de82f70baa05d4313818102fe169c324803d018204bc16b81f085e7007c1438187805e0bdc1dc80410bae016c2e483c7032e163c3f188530bb6170c1cd803a805f027c14a817505e200bc0c3861b032e06542cc82f30c39061e017809f052a061c0c181850b3618c4179c03d01820bcc09742f18b72060c2db4287850e027c2084287853a0bdc00f804107560a1c31d82f10baa05d431342f1853a027c03f836306ca06040bf85a70c9209cc019867d066a17ac190858280b717542e481830b8d007e14e809f00fe0104227815905ea007c33f81af07560fc42e082e500b619ec143c3b91061016e226803907a60faa01cc3db098d007e17a829d00820e7c17182f10b5600e400f828708ee11c422e8485062218fc05e81930302016c325862b109220a42f681170bf90c4633d83b910650bc61f382f5013e01fc2058029047e08bc42d846705ee17640db82d3807a00a41b180c1092e0394097423783d208da14ec09f0c9e0bc432982d30caa100414e42d3813e193c14e82d307ce0bc432983a5089e))) (q (q (ReplayFast.packedGroup 6 0x20c043873d031e05ec11183db00d21a7a043c15b000e003c0bb818903161a7439f8223010d020e0ac815b0ffe001c007872f0e62060434d83db10ea01a202dc15b02b21d143a881770e75012e03f805b000e006402580f106de1dfc04180f681e3012c0a6805b10d6129c00c800701e20e2c1cb8425022a13220a6c30f100d04561c58007001e0a9c02c806905220532025c05b0716001c0078019072e2024032804b06ae109407b8291099205340c884a080970e2c003837f060e068c147804b099101fe08a84a100fe020c00c805b000e03c408a84a102ce06b203fc05b000e006443c835701ee01fc0d6c4cd097a016c253838b000e0a4c26780d90e261c441ad828509910456404838b000e016c08a83570522006407b8397084a02a40078065099205340c8c055094d05360ac86a30d1220343568321097504560548007001e2024032839507260e2c1cb837f060e068c0b2804b094a12fc0f1826c818f003c00a81510147054c13080a280b7031c111818306ba0dfc0d780a9000e0574007801902be056400a8809060e068c033808d00b622141af8363035a04c40c88407086a06d41a08257022a090c0a680ae8323056c0ac8094818f0d741bd835d06fe06bc054838b000e003c1cb836b035a109409b80c7089102560c880950e8605ec39c41ad800e00640d641af910212820d6c36b06de03e20d3c37903470e4c007830d0fd1065e003801902be05640ff81fd084603ca0c7c18f032d06660ad81590daa1b5c0bc86da832f056c0ac81958e661cfc0bb8746831f056c0ac84f30e79061e0c386970e5a04743864187830e1a3408d8716830f046408b86c4830b002c000808c83070d7400841078636041c1a2417d841a08243c841738e52082c391410d83d60432016c06100be0072004c06f005a00220b5c049053d05a622582650935059e1b6830906f9002600487ce82cb002436040e1801203820abc00908410276004809c829f00240d1413d80120faa097c00907ed04ae0048398803b002400e412780560a32086c1190a19009e013803f023e0192080c31706920cb2075c71f0d42045c38740d1800a0432065c74f01961aac0c087428197065c0c1869c818312340608189031a05dc3ca40c1818205e40c740c785aa019a004c4d900120d3426a40c38ee21de40c086b281831e2c0be87a4816708c40b9409f84ca073204dc4350821021e1ed8068810b0994448407f86ea021202ec2ad0d55016e3ed84df0b290026004837f061a132a028c4250891013e3a982690e9100461b7837a801301741c4800900a205ac008804f054e01a403f822100b6019c04380c3080a20f404d817f0eb1026e3cf82fb0dfd021e15380090022013c034805100b60e240b583910442021c15487bd0fe605fc3cd40878722004413d87b90fe605fc3cc407f84f61d7c02e82ab0ed9017613e876480b709f413d805b00fe1eaa02dc0090022013c153806704fa09ec3d5805d0186101438082fb0f65014613e876504f6014402d807f8f5e0aac3d4405b80a209ec03f805d054e0024008804f00ce09ec1ac8407061606d437587a900b61ec203fc2a700a20044027807f06b2101c0d6407f84f601763d682a90f510146028805d080e01fa02ec27b0eda0aac3af405184f60174028876c80bb0174202807f80220e4413e827b00fe0aa42348177013501fe1c880110e6e05dc3f9879a80bb013c1538011081a0d640da82a7072209ec028805d00120044027806701860c2c043817700fe026e3f98798810f1e2417d86fc80ff05dc0c4807f0352069c37a407f854e0e44008804f04fa09ec2588285096a12cc19987f308761e4a02ec00900220a9c027806704f6102c3e087870f8a0d6418581a9036a1bcc02dc2e709610146155818d0f0500ce01987a8809f09f413d804b8ebe1d9415686a8808309843e6403984c2054a01bc24b04e100ce15687aa805f1d3435480b10df500863b68769055e1d9200fc02f0042199c01b801f07f200cc21180408067007c0178039076200cc1b1836506622134020c305109d00e600f803705920b2c0cc4037803e08bc1d88327047e116c35a402f805e0084306402f8b26007a010c01f07f20c9c01b822f04760bf4017802100720b3c194832b0fda0804096806900d600f404380c6807300e400f86810082012c1e58126809701040108039079e014400f4041804200bc00f83b106c60d94139804e8043007c42783b1005e1254010832707de19d201cc02f0042007c1d8832706c60d9402582d1059e19e401c827300660cc41f7884e807300bc00f804b05a218ec020865d076209ec227844d0c9205fc31383390071012e017801f07f20c9c3f6884d00b608fc117805d01d6012a02ec22f0476108c100405b803e21343f6802f07620c9c11f822f06ca09cc0198371025a012e439806a8083007c14182bd103100be00f802f0082012c3ef801f0d0219741e1863503021882025c041005e04bc00f83f9008205641d883ed079e012a020c01f005e0ec40ac84170b4100be17e844f003e09ec22683b1005e0ce434083c3081d00be00f8681005e0a5401082fd064e016c1de867907de01043f6405b8042007c19382f50cfe19ec1ed83ef0fd900be1e7801f07f2012c405402185fa007c34083e70042017402d802f0b42008402e805b0b4e) (ReplayFast.packedGroup 6 0x39c1aa8097001e0204004814501c2047c28387d501fa02ec2038050801f0d54032800f005a114c09a829b054101be003806f0856060c2c6406f800e01bc052800700fe0d5403a806501c221bc003806f0a850126082804908a505260d08014813313c404c853a811b06cc0da83b3033e00c4177808c82870194445800e81971f74065403b858e00ea09ec7f3012904ce0a783e4825f10e4101410b8232042a095c387070a10ba06fc10501bd03fe02981aa81f700d414740e98a66058429e40df81be03a400740d986de21ba03ec0d900fa206c292407d81b2148c09780ff00fa145428b814309c101f607f813d012201f429280fb0322122409588090dba04cc272413d827a03fe189887900da10dc21f845501fd050e0a1809103aa050c122850a8287093c28840d9825e148428e80d90a46146418981d710121d2c17f851e827b0dbc437800682670c0c28740d781ae08a2097c2e10a490366292812b0a25035e0b583c50fca072203ec07d00f601e4284407d89b601f426e40d581aa14a406c852c81ab035406b8564825721fc2e24125867e0cf422040ff88220e3407f411b85be069208ac053092d0446088834482270d7c37041118ffa0d02085c11b0d11041e0c2821e81ff103c0cb83fe816b0c5405a4051882a014207ec1b7075606c203ac19f00e903de18b834b106901c600c80708113026429a4071833a21040388409030a0222079c45109020d02078c84d036903b6212844080bb03b407882ab00b903c63b382b90d4903b63ad876105661a8a06dc0db09d6138c06a84fe81c70f8c039827e81c30d7c1a240c788ce0fe416c40c586320d1204ec08100cb041404e40138102004a01ec065024a00f40a840bf86a608f204ec0ff001d025e07f80dd026500b61a9800f005a223203ac08100ea0d84004406f86aa01fc449810308a6041c089804906be003c037800881270124007408f801a000407b408990260722009c089001d001e0038875011e004c282402384c201fc04980230f99024e07e8152811f1624003835d0e99021e015813681070614400407f84aa038a009c1e30ae5001e2c488870a0a020c2b981e30a82001c170858a800f141404185730b0a157c003852f028601e405f40078b12162c008813b089609944168811000e227c076807f0006004c0398775064a03da041c5410a0a020c12e8271049a077c2a740838a821614282824f113a14bc04b808310da05242a74083866e208444e407f84a6217c1b78803011e054203bc5630e6101a61478100809b01343f440638792081a003c36f04aa115c00387c6802f005c283405b85da02e2004c2550295001e0038008805b001c016404b800e055a011c00701390076003813c8033001c0974015800e04aa007c01d000f020c0ad8159000e003c00a818b02b605643c081770f2d005626b815b02b2003c0608007002a006425183db00b612fc043805902fe06243574019800e003c26b8881002a05740ac849f02e6018c02581470f9209441f7877c802b056c0ac82690329003e262800702b605640f184d709420c4c0d187fe800f001c0c782210096135a003c18f002a056c0078159000e107c40e880909ad001e0c784d300460054003800f003210ec21a843f09ae226c08a810b01e60d1c1b781a680b7001c00780691102019a011c4d7002a008c0ad81590182001c00c805b10d603cc070801080b706642624023802a056c0ac802309ae012c110805b06de00441be843f018a107a02dc04b03e608840b380c68047006400780150242001c3f8822503f2135c1a6889b00220454079401589ae008c0078019009600541108111069a004403b84c4802b012c0ad815f02b203040fe820300fe094c21c80771136001c00a8093030205f2011c15902b61ffc0ad8023087e10cc078402382b6056438a877b0f1a1c9c0bd81790d7e1e8c02d843b054e0b4416287b50f521eac01184350f6d016e003800f00d210ec11084bd03da016a0d1c4d7087e0dfa070c007001e00540258439087e03820ccc04b028e01da0c0c4ad095201f426140cf869a226a061c0cf06d1021e0ad8159018606040434197881e0f7c208403b851e0a4417582e906460da2002c00500020442011c03b08f6008a080c36b0201053e119814e83270e941fe408f89ea023a0a7c23f029d064612f81cc80c70644003800f00c606020c8c15b000e003c0ac817f0312064c03186ae831705fc0c487768303056c0ac80c302ee062c35c417d82b6056437186e702f21ba20b9c1e303be12b20b2c323019d034e20181c880ff057c0ac825103f901de269834d01a601dc2558267000e056400a807f032e09440b28259096e226c266809309f201f410b86ed049206a4372416580ee129a069c2110956091c12c80d304d6078c43c84a081a7099c03f80770956091c236846302ca108c0694165899e05042534115872a0e4c1c5839706d6040408a830d02c901de269834f02e6134c133807f044205641a784ab02ba21e444d82750fa209d424e819900ee01e425741738206031e43c80c682cf065c003801902be05641ab843d11310536102843d03f904561a4837881a712ac26980d30aa103c6078811502e61c9208ac20f02fa1e2a078c7a702fa1ca2062c007001e031403440878d7a05ec3c5408382b2056c3ff8007001e)) (q (ReplayFast.packedGroup 6 0xd6c0098023062602da05cc29f00b902de059814700d618242cb80210c21023e059835701660d6c05983630f8e02340ac808f069a0a7c05983630296004c11a87c7011a0564047828104e2017421f802d0c86167407d8640816b0b6406e40b18d521d9407d875e815b00ac05640af8d621fa2056c0310191027e1a781448137016434d86ab031a1a7a046c3130165022e3d086bd02121e92023c0470f550226049811f0eb9020e351810b0d5501fe34880fd0d1501d6088876080e310fc0974069822a1a9a024c04900d21d84079876680d3042c07e875a80af0d7c07540498ec61d7407c876a808f1afc07d87a8805f1ebc3d480f90f55007600e8148804b0c34059400981662024004401786b602ca004c0170242002200bc01703c615b2004c009004a00bc00b807d00aa1a9a017c009002e011c024802f044a02a4003835709da108c1b580a900fe0c5c07780f700d201dc0f98863011a03b42048079091100be0f1802f0012012400b807d00aa0094054805703a201d40ae834d02e202bc04d86ba80af02a4003804905c20024017801700fa0154012834d00ae015407680af00261fb422f80b9037602b40ba840880af01d4057856e805f002402382250092005c03e8055004a00bc0f181df0a9601d40ae834d00ae1dbc36486cd0fba02c202bc0a9080e03640384047808e002400b807d00aa00943504049802e02a418a4017808e009400480a90092015c00b80e880971d543ab81010d41012605480cf000d011e05980a9013e011c44d80b2808f002410c807c805b0864045402581520024035400f81662024004c025001e002401680a90fa61fe2012c0090176003e012802d01ce02cc43a8009009202a4183804b080a101c04180890396029402386c90d9e0b9c076800f0fb102263418083816e02b437782bf0111012e02480b50106012a05ac0490196012c36480b181f21b2a057c0930d91022607d86f0810702dc01086ee80971bcc05b86cc804b00b443a8083016602a401687d3025a039c43a8009009200942018407009602c423580c08097101c05487d30d6e1514069808901790096054802d0fa6039c0da8545004a022437d4049809602a40ee8049060e02a40da80af0f0902c624982270fc1012e3f5804b010702a40ee402581a6067405a4009816621d4004802d0152009404180b3060e02cc073837e804b02cc43a800901ce02a4058802500ce226c0c240bd8e061c1407c8708816302f407380b10d5102260f18088817b02cc43a800901ce02a434280bd0e0e0c1c0c281290e06008407d8709027e1c12094c84b08c20e143f4870902121c1208ac76b00421d72073c0a906aa001a057c16f015d00b6054800702c200b40af80a901ce224a017c0a903c604a2016c161005a057c054835d1136058c08a802e82c71aa405b86de80e70dac18b887b00e60da20b0c87502c2076c2ba416182be1582043c14f006a021a0afc26111220576054800682b70004148415986de21dc003412d8166048c096887910120562070c0e110ed053e0a7876c82b3051400341578eda049c0a740c78056031a0a7c76501f21d7a0a2c87706be0384432834282870d0c1af837a828300ac146836b065d04c61b0837a825315540ec850081cf202407340218572008202bc057004104861818020823f0bfc0104111856e0082085c2b500410426159802082030ac401040fd855e008207dc2ad004103e6155802081e70aa401040f18576008203ac85100e900b6054802c801302a400440518746014203bc3a301f500ce010803308be01da062c4270189015602a802081db077c0f18548810304c404040d787521252050c2610fce028406b82070211016602c802080bf017c148405d80ba008206ec4ef0041024e142802080e701cc049402181ba0082075c111088d03762be81910b0100860108568813f0d3400340218b02008429f809f000d00862bf886b01d616042bf825906262204441852b01ba147c10b80210af503761a680dd01d903ae07581d70ab903b621580f3068903ae170858080e307040f3807081d3089435040e780a6058a072c34d01d903761af83788103020403e406f81d6042c03740c7851e0eb414640bf869e04c2022c811008a20b205ac00f038902ce2a18589013e1632050c7e70fd1027607a832510d101a60348101006a154203dc47f06f5008e1e983d9004501e603c807b0a4d026e0b68552812f0b0c407408b842a084c28d4085844e06e2040c7130d52045c390400d827e1ff40068001026a04c411080f880ff108c2a8403380661afa03bc6bf0f560acc3d74075817203c2037c0eb0d260474385405f87460ea4208405185a200ac148404b836a012618387ec805b093c004c36f01ca0022011c44d089e0052010c24709320502007c227102d002600383550022001c2c68085001207344478227001e03a403b401385de2142007c1e10a0613dc0e984fa801321d400383550022001c0378023033a01fc045825506aa0024216850700961f540d98081001e026c18a80130286028405940138532017c063400f800e019404b802d026a0c54150819307ea003c0f18746801f00842b34009800e022c12a83550012003c06e81210252141c070814b002602fc02480b4801f01fc12a87c7028a02740704009800e01bc03f819d04aa) (q (ReplayFast.packedGroup 6 0x2607380eb0002023401287e50012003c0058125081210741d3805703ee01ac04a400b801a002c09d80c9004a000404681510072006c03180ff00a601cc1a2878f0101003e005802510b21e74411400d845e008a002c003001a032401280b901e6032c22f8005002e01ec1df8407004a023420283d9002a003a00bc00b004a1ff415f8150801f00040358465008e00740e8400d80160094046800d00060974138822f006e04ec00080b901e6032c04e80db00d61a3a006c00b04ba09c411580c9011a227419b8001004a003420287fd1052096c07f8053104e000c058400d80160974138822f045600dc064808d0a8e227419b80250002003437c800f00d60172007c00b04ba09c4117889d066e04ec064802501f2021c0718408801b024409d80b901e60d7c04e800d02c61afa006c0ff01ea02840a7400b8006003c005800d004a005c202808f0161005e0018020802b000c0128405011e0f641e984650031003e000802501921fb4005807d01360324012800108be01dc413807901d2019a006c08d0132023405280030df5002e000808d004a01aa004c38f009a0312000c013011a001c07380cf01b20024093845f0fda0a341458001070a04f2004c00b01b203540758009002e04d2004c0d50012002c05a80d9020a00ba005c00901aa036401f8295029d0026059800901b2035402a83d307b2101c2028875001a070c096800b01e6027c03d846500ca009c2188019003a00a40e88203001e1e8a006c0ef01b2035400a8435001a01ea00ac0d50eb202cc43a8405080e0f641e9800901aa015400781e7002a046c09a80df026d003e10a821309f9002600780eb01ce002400f810501b20354015802d005f1fa420e838f070a015c11080e4805b002406a80d901ce033c019402b81aa039c07780cf01b200340194009803e040c06780d901aa015401f8123004e0a5407580bd01e601b40638465022600243e9802b07b2101c00c80990e0100ae14a802e803f036404f80d5026a036400bc22101de035407380f701c202fc21680ae802702f4001c0d3002e00b40098003087e007c01580430181007e001843f003e00b60098003087e005c03c802d00620334084810101e21d9a018c013002e000c21f8079005a213437b402d81ae1042015c06900ea020a00fc013003d000e00180c9000602a405d4003805a00ac04b807d0006013c10d87ba805b034c00b80790b0e024c2c2402b8026000c036801701a601e42b580890ae1007e00b8048802702340698006800b0234003400381f6005c069809700f200c401d8003000a032403e812700dd001600f80b701a20a44146838705d2030a001c031011a005c069809700f2000c02585308007025c00b8031011a00ac07d803b00f2004c06e805b019a213403680d3005a00d40018001000a028a01ac031016e005c069809700f20a44053828d08860ba40958169102201142ab402d8f9a05440aa804104620214002819b03a200b4045402b805600f2018c09701a600c40568035009700140a8815304c2014a01ac079002e03b2018c0cd002e01e4426806d012e00c402882cd00e200b40254031815a03f404b80cd002e017c018802b006a01fc0b780ab09cd017e00b807900bd03f6069809701a2005c03c8531021502b600b8079015a017a07dc01700f221340698097027204ec087822d047207f42f785dd0bfe043430240cd81a601e400b810680c30184355407f80fe03340c38117023a040439540cd80fe03340c381190d3203f434a407f80fe03ec38d81010e3903ee03f80fb01e21c62085c0d3021601e404b800501db03b4146410b8df2012203ac06901e201d2084c6ab01fa1a92066c6c50d8603f436340c18ff6103a01dc01f016e1fd401a832b05de0ba401d80c1070e042406680d5063903e605b836901f205941c3828a821300d406684590f1d041e14f8229070a056a03fc07f0d19021e043889681f7042407e868c81f3032c19180c080431aa43b680210ebd03061b480b9003f08bc00f408780060f82033c0d10101018635481090ec9006600a8019026500fe01f8061016500fe06a803f008603da030c12d01aa1d640968067005201843ee81c301810186014873500c220f40bc874080c304b403080d5010d019e06a8055004a019a005c0030016019a059c0d50179027e04f80b2817f02fc05940c7818e02ca07bc1430165038607080b281eb0504059407380e602ca072c0e50165033e06780b281e704c4059407b80f602ca04ec09d016503be0c180b281db221c0594011802202ca075c86f016503a643380b281cf21ac05940dd8eea02ca06cc809016503561a780b281a70d3405940cb86d602ca064c307016502f61bf80b281770df405940b986f602ca05bc377016502a61b680b2812f0d74059408f87821f9410381c880f30d5c059405590f202ca011c0b306c60dec00fc08f016e015400f80b306ba0d5c07a834d002e0c1c0118313024e025c06d85eb0bc603e42f2401f8166015405b808f06ba0d5c07a8017003e08fc054830700fa041c0d885df00f2035202ac0b301720d7400b830700fa01542cb40b9816602dc047835d06ae03d418980db0bbd01e603c85b4816f02cc047801f0476053418980b306ba0d5c13180b305020d6c1a6830700461fd405c408f81660d8c0a5808f04f2) (ReplayFast.packedGroup 1 0x4c0128001019201f402c800500060042002c08d000e001400180c9004a039c004815700060014004802500c1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13262 : (runProg 6 (evenMask 217) (s13262,get4 s13262 0) p13262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h27 h39 h44 h46 h47 h62 h80 h88 h91 h103 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u47 (R u45 (R u39 Z2384 39) 45) 47)
  have u43 := (R u47 (R u45 (R u39 Z2393 39) 45) 47)
  have u63 := (R u47 (R u45 (R u39 Z2396 39) 45) 47)
  have u15 := (R u47 (R u45 (R u39 Z2397 39) 45) 47)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s13262 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1356,(R u120 Z2867 120),(R (R Z6300 u16 16) u80 80)⟩,⟨Z281,(R u113 (R u65 Z1705 65) 113),Z3765,(R (R Z6716 u16 16) u80 80)⟩,⟨Z543,(R u39 Z2034 39),Z4852,(R (R Z7111 u44 44) u88 88)⟩,⟨(R u20 Z995 20),(R u49 Z2496 49),(R (R (R Z5788 u62 62) u63 63) u126 126),(R Z7521 u128 128)⟩⟩,⟨⟨(R u1 Z42 1),(R u124 Z1455 124),(R u124 Z2986 124),Z6416⟩,⟨(R Z348 u103 103),(R Z1814 u103 103),(R (R Z4042 u62 62) u126 126),(R (R Z6782 u16 16) u80 80)⟩,⟨Z594,Z2156,(R (R Z5027 u62 62) u126 126),(R (R (R Z7300 u16 16) u44 44) u80 80)⟩,⟨(R u93 Z1077 93),(R u49 Z2530 49),Z5996,(R Z7634 u88 88)⟩⟩,⟨⟨(R u65 Z117 65),(R u93 Z1498 93),(R (R u124 Z3099 124) u128 128),Z6496⟩,⟨Z380,Z1851,Z4516,(R Z6823 u88 88)⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R Z2236 u111 111),(R (R (R (R Z5301 u15 15) u43 43) u62 62) u126 126),(R (R Z7414 u16 16) u80 80)⟩,⟨Z1172,(R u113 Z2604 113),Z6088,(R Z7748 u44 44)⟩⟩,⟨⟨Z182,(R u93 Z1593 93),Z3395,Z6588⟩,⟨Z491,(R Z1920 u103 103),Z4742,(R (R Z6940 u16 16) u80 80)⟩,⟨(R u20 Z894 20),(R u109 Z2315 109),(R (R (R Z5579 u48 48) u62 62) u126 126),(R (R Z7447 u16 16) u80 80)⟩,⟨Z1215,(R u113 Z2713 113),Z6184,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1368 27),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z6312 u16 16) u80 80)⟩,⟨Z290,Z1736,Z3816,(R (R Z6749 u16 16) u80 80)⟩,⟨Z556,Z2071,Z4906,(R Z7152 u44 44)⟩,⟨(R u20 Z1000 20),(R u113 Z2509 113),(R (R (R (R Z5855 u43 43) u48 48) u62 62) u126 126),(R Z7548 u44 44)⟩⟩,⟨⟨(R u65 Z64 65),(R u93 Z1485 93),(R u124 Z3030 124),Z6432⟩,⟨Z353,Z1819,Z4146,(R (R (R Z6786 u16 16) u44 44) u80 80)⟩,⟨Z605,Z2176,Z5118,(R Z7341 u88 88)⟩,⟨Z1108,(R u113 Z2554 113),Z6012,(R (R Z7645 u44 44) u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R u29 Z1508 29),(R (R u124 Z3104 124) u128 128),Z6512⟩,⟨(R (R Z405 u80 80) u88 88),Z1856,(R (R Z4582 u62 62) u126 126),(R Z6841 u44 44)⟩,⟨(R Z720 u80 80),Z2269,Z5455,(R (R (R Z7424 u16 16) u80 80) u88 88)⟩,⟨(R Z1197 u88 88),(R u113 Z2615 113),(R Z6124 u88 88),(R Z1197 u88 88)⟩⟩,⟨⟨(R Z191 u84 84),Z1624,Z3613,Z6608⟩,⟨Z499,Z1951,Z4755,(R Z6971 u88 88)⟩,⟨(R Z932 u84 84),(R (R u109 Z2328 109) u111 111),(R (R Z5715 u62 62) u126 126),(R (R (R Z7461 u16 16) u44 44) u80 80)⟩,⟨Z1307,(R Z2757 u56 56),(R Z6208 u44 44),Z1307⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1413,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z6328 u16 16) u80 80)⟩,⟨Z297,Z1762,Z3847,Z6758⟩,⟨(R Z562 u91 91),(R u120 Z2075 120),(R Z4928 u15 15),(R (R Z7192 u16 16) u80 80)⟩,⟨(R u20 Z1005 20),(R u113 Z2513 113),Z5964,(R Z7576 u88 88)⟩⟩,⟨⟨(R u65 Z68 65),(R u93 Z1489 93),(R u124 Z3080 124),(R Z6452 u88 88)⟩,⟨Z359,Z1825,Z4336,(R Z6794 u88 88)⟩,⟨(R Z613 u80 80),Z2185,(R Z5211 u15 15),(R (R (R Z7399 u16 16) u80 80) u88 88)⟩,⟨(R Z1142 u88 88),(R u113 Z2558 113),Z6032,(R (R Z7668 u44 44) u88 88)⟩⟩,⟨⟨Z141,(R u93 Z1531 93),(R (R Z3258 u111 111) u128 128),(R Z6544 u44 44)⟩,⟨Z455,Z1860,(R (R Z4668 u62 62) u126 126),(R (R Z6886 u16 16) u80 80)⟩,⟨(R (R Z772 u80 80) u111 111),(R u124 Z2276 124),(R (R (R Z5501 u48 48) u62 62) u126 126),(R (R (R Z7431 u16 16) u80 80) u88 88)⟩,⟨(R u20 Z1202 20),(R (R Z2649 u56 56) u60 60),Z6140,(R u20 Z1202 20)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1656 u80 80) u88 88) u128 128),Z3633,(R Z6628 u128 128)⟩,⟨Z506,Z1971,(R (R (R Z4782 u15 15) u62 62) u126 126),(R Z7002 u44 44)⟩,⟨(R (R Z984 u84 84) u91 91),(R u109 Z2360 109),(R Z5732 u43 43),Z7490⟩,⟨Z1344,(R Z2785 u126 126),(R (R Z6236 u16 16) u80 80),Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 (R u20 Z1421 20) 27),Z2942,(R (R Z6344 u16 16) u80 80)⟩,⟨(R u39 Z310 39),Z1800,Z3875,Z6773⟩,⟨Z568,(R u109 Z2121 109),(R (R Z4977 u62 62) u126 126),Z7257⟩,⟨(R u20 Z1009 20),(R u113 Z2521 113),Z5980,(R Z7590 u44 44)⟩⟩,⟨⟨(R u1 Z92 1),(R u93 Z1494 93),(R u124 Z3092 124),(R (R Z6468 u44 44) u88 88)⟩,⟨Z366,Z1834,Z4396,Z6807⟩,⟨(R u109 (R u93 Z654 93) 109),Z2219,(R (R Z5230 u15 15) u48 48),(R (R Z7405 u16 16) u80 80)⟩,⟨Z1146,(R u49 Z2578 49),(R Z6056 u88 88),(R Z7690 u44 44)⟩⟩,⟨⟨(R u20 Z161 20),(R u29 (R u27 Z1554 27) 29),Z3318,Z6572⟩,⟨Z475,Z1868,(R (R (R Z4704 u48 48) u62 62) u126 126),(R (R (R Z6934 u16 16) u80 80) u88 88)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u124 Z2282 124),Z5542,(R (R (R Z7437 u16 16) u44 44) u80 80)⟩,⟨(R u20 Z1207 20),(R u124 (R u120 Z2665 120) 124),Z6156,(R u20 Z1207 20)⟩⟩,⟨⟨Z262,(R u49 (R u1 Z1675 1) 49),Z3642,Z6656⟩,⟨Z510,(R u39 Z1987 39),Z4815,(R (R Z7074 u16 16) u80 80)⟩,⟨(R u20 Z991 20),(R (R Z2482 u111 111) u128 128),(R Z5760 u63 63),(R Z7501 u88 88)⟩,⟨Z1349,(R u120 Z2818 120),(R Z6268 u44 44),Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1357,(R u120 Z2869 120),(R (R (R Z6304 u16 16) u80 80) u88 88)⟩,⟨Z285,Z1712,Z3793,(R Z6724 u44 44)⟩,⟨Z545,Z2043,(R Z4854 u48 48),(R Z7130 u44 44)⟩,⟨(R u20 Z996 20),(R u49 Z2505 49),(R (R Z5800 u62 62) u126 126),(R Z7524 u44 44)⟩⟩,⟨⟨(R u1 Z44 1),(R u124 Z1458 124),(R u124 Z2988 124),Z6420⟩,⟨(R Z349 u103 103),Z1815,Z4078,(R (R Z6783 u16 16) u80 80)⟩,⟨Z599,Z2164,(R (R (R Z5049 u48 48) u62 62) u126 126),(R Z7320 u88 88)⟩,⟨(R u93 Z1083 93),(R u113 Z2551 113),Z6000,(R (R Z7636 u44 44) u88 88)⟩⟩,⟨⟨(R u65 Z118 65),(R u93 Z1499 93),(R (R u124 Z3100 124) u128 128),Z6500⟩,⟨Z386,Z1853,Z4518,Z6830⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R Z2237 u111 111),(R (R (R (R Z5305 u15 15) u48 48) u62 62) u126 126),(R (R Z7417 u16 16) u80 80)⟩,⟨Z1193,(R u113 Z2605 113),Z6108,(R Z7776 u44 44)⟩⟩,⟨⟨(R Z188 u84 84),(R u93 Z1594 93),Z3452,Z6592⟩,⟨Z496,Z1936,Z4744,(R Z6947 u88 88)⟩,⟨Z926,(R u109 Z2316 109),(R Z5603 u48 48),(R (R Z7453 u16 16) u80 80)⟩,⟨(R u20 Z1218 20),(R u113 Z2719 113),Z6196,(R u20 Z1218 20)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u27 Z1369 27),(R u120 (R Z2889 u88 88) 120),(R (R Z6316 u16 16) u80 80)⟩,⟨Z293,Z1759,Z3823,Z6755⟩,⟨(R Z559 u91 91),(R u120 Z2072 120),Z4912,(R (R Z7173 u16 16) u80 80)⟩,⟨(R u20 Z1001 20),(R u113 Z2510 113),(R (R (R (R Z5862 u43 43) u62 62) u63 63) u126 126),(R Z7567 u88 88)⟩⟩,⟨⟨(R u65 Z65 65),(R u93 Z1486 93),(R u124 Z3031 124),Z6436⟩,⟨Z354,Z1821,(R (R Z4182 u62 62) u126 126),(R (R Z6787 u16 16) u80 80)⟩,⟨Z606,Z2177,(R (R Z5155 u62 62) u126 126),Z7344⟩,⟨Z1111,(R u113 Z2555 113),Z6016,(R (R Z7653 u44 44) u88 88)⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1527 93),(R u109 (R u93 Z3147 93) 109),Z6520⟩,⟨(R u65 Z434 65),Z1857,(R (R Z4584 u62 62) u126 126),(R Z6849 u44 44)⟩,⟨(R Z721 u80 80),(R u124 Z2271 124),Z5457,(R (R (R Z7426 u16 16) u80 80) u88 88)⟩,⟨(R Z1198 u88 88),(R u113 Z2616 113),Z6128,(R Z1198 u88 88)⟩⟩,⟨⟨(R Z192 u84 84),(R Z1627 u16 16),Z3614,Z6616⟩,⟨Z501,Z1961,Z4761,(R (R Z6975 u44 44) u88 88)⟩,⟨(R Z933 u84 84),(R u109 Z2356 109),(R Z5719 u43 43),(R (R Z7462 u16 16) u80 80)⟩,⟨Z1321,(R u120 Z2764 120),Z6212,Z1321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u27 (R u20 Z1415 20) 27),(R u49 Z2895 49),(R (R Z6332 u16 16) u80 80)⟩,⟨Z298,Z1763,Z3848,(R (R Z6764 u16 16) u80 80)⟩,⟨(R Z563 u91 91),(R u120 Z2076 120),(R (R (R Z4935 u15 15) u62 62) u126 126),(R (R (R Z7195 u16 16) u44 44) u80 80)⟩,⟨(R u20 Z1006 20),(R u113 Z2514 113),Z5968,(R Z7581 u44 44)⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1490 93),(R u124 Z3086 124),(R Z6456 u88 88)⟩,⟨Z360,Z1828,Z4344,Z6795⟩,⟨(R Z614 u80 80),Z2186,(R (R Z5217 u15 15) u48 48),(R (R Z7400 u16 16) u80 80)⟩,⟨(R Z1143 u88 88),Z2574,(R (R Z6042 u16 16) u80 80),(R (R Z7669 u44 44) u88 88)⟩⟩,⟨⟨(R u20 Z158 20),(R u93 Z1532 93),(R Z3259 u128 128),Z6548⟩,⟨Z459,Z1862,(R (R (R Z4686 u43 43) u62 62) u126 126),(R Z6894 u44 44)⟩,⟨(R (R Z773 u80 80) u111 111),Z2277,Z5533,(R (R Z7434 u16 16) u80 80)⟩,⟨Z1203,(R u124 (R u120 Z2659 120) 124),(R Z6144 u44 44),Z1203⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1657 u80 80) u88 88) u128 128),Z3637,(R Z6632 u44 44)⟩,⟨Z507,Z1972,Z4799,(R Z7016 u44 44)⟩,⟨(R (R Z986 u84 84) u91 91),(R u109 Z2362 109),(R (R (R Z5741 u43 43) u62 62) u126 126),(R Z7494 u44 44)⟩,⟨Z1345,Z2787,(R Z6248 u88 88),Z1345⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u20 Z1430 20),(R (R Z2967 u60 60) u62 62),(R Z6404 u88 88)⟩,⟨Z329,Z1811,Z3881,(R (R Z6779 u16 16) u80 80)⟩,⟨Z573,(R u109 Z2122 109),Z4980,Z7259⟩,⟨(R u29 Z1044 29),(R u49 Z2523 49),(R Z5984 u88 88),(R Z7605 u44 44)⟩⟩,⟨⟨(R u1 Z103 1),(R u93 Z1495 93),(R u124 Z3093 124),(R Z6472 u88 88)⟩,⟨Z369,Z1837,Z4442,(R Z6811 u44 44)⟩,⟨(R u109 (R u93 Z660 93) 109),Z2223,(R (R (R Z5233 u15 15) u62 62) u126 126),(R (R Z7408 u16 16) u80 80)⟩,⟨(R Z1147 u88 88),(R u49 Z2589 49),Z6068,(R Z7696 u128 128)⟩⟩,⟨⟨Z163,(R u93 Z1581 93),Z3326,(R Z6576 u44 44)⟩,⟨Z478,Z1869,Z4733,(R (R Z6935 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u124 Z2285 124),Z5544,(R (R Z7444 u16 16) u80 80)⟩,⟨Z1209,(R u124 (R u120 Z2671 120) 124),Z6164,Z1209⟩⟩,⟨⟨Z263,(R u113 (R u65 Z1695 65) 113),Z3644,Z6660⟩,⟨Z511,(R u39 Z1996 39),(R Z4821 u48 48),(R (R (R Z7075 u16 16) u44 44) u80 80)⟩,⟨(R u20 Z992 20),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z5768 u43 43),(R (R Z7505 u44 44) u88 88)⟩,⟨Z1353,(R u120 Z2820 120),Z6272,Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1358,(R u120 Z2872 120),(R (R Z6306 u16 16) u80 80)⟩,⟨Z288,Z1723,Z3794,(R (R Z6733 u16 16) u80 80)⟩,⟨Z547,(R u120 Z2068 120),(R (R (R Z4892 u43 43) u62 62) u126 126),(R Z7138 u44 44)⟩,⟨(R u20 Z998 20),(R u113 Z2506 113),(R (R (R Z5805 u43 43) u62 62) u126 126),(R Z7532 u44 44)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1460 u84 84) u91 91),(R Z2997 u126 126),(R Z6424 u44 44)⟩,⟨(R Z350 u103 103),(R Z1817 u103 103),Z4082,(R (R Z6784 u16 16) u80 80)⟩,⟨Z600,Z2166,(R (R (R Z5056 u62 62) u63 63) u126 126),(R Z7332 u88 88)⟩,⟨(R u93 Z1088 93),(R u113 Z2552 113),(R Z6004 u44 44),(R Z7637 u88 88)⟩⟩,⟨⟨(R u65 Z125 65),(R u29 Z1502 29),(R u124 Z3102 124),Z6504⟩,⟨Z392,Z1854,(R (R Z4546 u62 62) u126 126),Z6831⟩,⟨(R Z718 u80 80),(R Z2238 u111 111),Z5420,(R (R Z7420 u16 16) u80 80)⟩,⟨(R Z1195 u88 88),(R u113 Z2613 113),(R (R Z6110 u16 16) u80 80),(R Z7818 u44 44)⟩⟩,⟨⟨Z189,(R u93 Z1595 93),Z3455,Z6596⟩,⟨Z497,Z1937,(R Z4745 u43 43),Z6948⟩,⟨Z927,(R u109 Z2323 109),Z5618,(R (R (R Z7454 u16 16) u44 44) u80 80)⟩,⟨(R u93 Z1286 93),Z2731,Z6200,(R u93 Z1286 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u27 Z1370 27),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z6320 u16 16) u80 80)⟩,⟨Z295,Z1760,Z3830,Z6756⟩,⟨Z560,(R u120 Z2073 120),(R Z4924 u15 15),Z7180⟩,⟨(R u20 Z1002 20),(R u113 Z2511 113),(R (R (R (R Z5868 u48 48) u62 62) u63 63) u126 126),(R (R Z7571 u44 44) u88 88)⟩⟩,⟨⟨(R u65 Z66 65),(R u93 Z1487 93),(R u124 Z3033 124),Z6440⟩,⟨Z356,Z1822,Z4326,(R (R Z6790 u16 16) u80 80)⟩,⟨Z611,Z2183,Z5158,Z7345⟩,⟨Z1114,(R u113 Z2556 113),Z6020,(R (R Z7660 u44 44) u88 88)⟩⟩,⟨⟨(R u65 Z129 65),(R u93 Z1528 93),(R u109 (R u93 Z3150 93) 109),Z6536⟩,⟨(R u65 Z441 65),Z1858,(R (R Z4614 u62 62) u126 126),(R Z6863 u44 44)⟩,⟨Z767,(R u124 Z2274 124),(R Z5459 u48 48),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88)⟩,⟨(R Z1199 u88 88),(R u113 Z2617 113),Z6132,(R Z1199 u88 88)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z1653 u80 80) u88 88),Z3615,Z6620⟩,⟨Z502,Z1962,(R Z4769 u15 15),Z6987⟩,⟨(R u27 (R u20 Z941 20) 27),(R u109 Z2357 109),(R (R Z5723 u62 62) u126 126),(R (R (R Z7468 u16 16) u44 44) u80 80)⟩,⟨Z1327,(R u120 Z2773 120),Z6220,Z1327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u27 (R u20 Z1418 20) 27),(R u113 Z2921 113),(R (R Z6336 u16 16) u80 80)⟩,⟨Z299,Z1765,Z3866,Z6770⟩,⟨(R Z564 u91 91),(R Z2078 u103 103),Z4957,(R (R Z7231 u44 44) u88 88)⟩,⟨(R u20 Z1007 20),(R u113 Z2517 113),(R (R Z5970 u16 16) u80 80),Z7582⟩⟩,⟨⟨(R u65 Z70 65),(R u93 Z1492 93),(R u124 Z3087 124),(R Z6460 u88 88)⟩,⟨Z363,Z1830,(R Z4348 u43 43),(R Z6799 u44 44)⟩,⟨(R Z616 u80 80),Z2187,(R Z5224 u15 15),(R (R Z7402 u16 16) u80 80)⟩,⟨(R Z1144 u88 88),Z2575,(R (R Z6044 u16 16) u80 80),(R (R Z7670 u44 44) u88 88)⟩⟩,⟨⟨Z159,(R u93 Z1534 93),(R (R Z3260 u111 111) u128 128),Z6552⟩,⟨Z471,Z1863,(R (R (R Z4688 u43 43) u62 62) u126 126),(R (R Z6932 u16 16) u80 80)⟩,⟨(R (R Z774 u80 80) u111 111),(R u124 Z2278 124),Z5535,(R (R Z7435 u16 16) u80 80)⟩,⟨Z1204,(R u120 Z2660 120),Z6148,Z1204⟩⟩,⟨⟨Z244,(R (R (R Z1658 u80 80) u88 88) u128 128),Z3639,(R Z6636 u44 44)⟩,⟨Z508,(R u39 Z1983 39),Z4802,(R Z7017 u44 44)⟩,⟨(R Z988 u91 91),(R u109 Z2364 109),(R (R (R Z5745 u48 48) u62 62) u126 126),Z7495⟩,⟨Z1347,(R u120 Z2815 120),Z6260,Z1347⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1451,(R Z2970 u60 60),Z6408⟩,⟨Z340,(R Z1812 u103 103),(R Z3982 u15 15),(R (R Z6780 u16 16) u80 80)⟩,⟨Z579,Z2133,(R (R Z5010 u62 62) u126 126),Z7266⟩,⟨(R u93 Z1070 93),(R u49 Z2525 49),Z5988,(R Z7612 u44 44)⟩⟩,⟨⟨(R u65 Z115 65),(R u93 Z1496 93),(R u124 Z3094 124),(R Z6476 u88 88)⟩,⟨Z372,Z1848,(R (R Z4462 u62 62) u126 126),(R Z6818 u88 88)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2224,(R (R Z5242 u15 15) u48 48),(R (R (R Z7411 u16 16) u80 80) u88 88)⟩,⟨Z1155,(R u113 Z2602 113),Z6080,(R Z7705 u44 44)⟩⟩,⟨⟨Z172,(R u93 Z1582 93),Z3359,Z6580⟩,⟨Z486,Z1870,Z4736,(R (R Z6938 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u124 Z2287 124),(R (R Z5549 u62 62) u126 126),(R (R Z7445 u16 16) u80 80)⟩,⟨(R u20 Z1212 20),(R u49 Z2682 49),(R (R Z6174 u16 16) u80 80),(R u20 Z1212 20)⟩⟩,⟨⟨Z267,(R u113 (R u65 Z1701 65) 113),Z3649,Z6664⟩,⟨Z539,Z2030,Z4827,(R Z7088 u44 44)⟩,⟨(R u20 Z993 20),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z5777 u43 43) u62 62) u126 126),(R Z7506 u88 88)⟩,⟨Z1354,(R u120 Z2822 120),Z6280,Z1354⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1359,(R u120 Z2878 120),(R (R Z6308 u16 16) u80 80)⟩,⟨Z289,Z1735,Z3799,(R Z6741 u44 44)⟩,⟨Z551,(R u120 Z2070 120),(R (R (R Z4896 u48 48) u62 62) u126 126),(R Z7145 u44 44)⟩,⟨(R u20 Z999 20),(R u113 Z2508 113),(R (R (R Z5841 u43 43) u62 62) u126 126),(R Z7546 u44 44)⟩⟩,⟨⟨(R u65 Z63 65),(R u93 Z1484 93),(R u124 Z3028 124),Z6428⟩,⟨(R Z351 u103 103),Z1818,(R (R Z4114 u62 62) u126 126),(R (R Z6785 u16 16) u80 80)⟩,⟨Z601,Z2175,(R (R Z5100 u62 62) u126 126),(R (R Z7336 u44 44) u88 88)⟩,⟨Z1107,(R u113 Z2553 113),Z6008,(R Z7641 u88 88)⟩⟩,⟨⟨(R u65 Z126 65),(R u29 Z1503 29),(R (R u124 Z3103 124) u128 128),(R Z6508 u44 44)⟩,⟨(R (R Z403 u80 80) u88 88),Z1855,Z4556,Z6833⟩,⟨(R Z719 u80 80),(R Z2240 u111 111),(R Z5426 u48 48),(R (R (R Z7423 u16 16) u80 80) u88 88)⟩,⟨(R Z1196 u88 88),(R u113 Z2614 113),Z6120,(R Z1196 u88 88)⟩⟩,⟨⟨(R Z190 u84 84),Z1606,Z3536,(R Z6604 u44 44)⟩,⟨Z498,Z1943,(R (R Z4749 u62 62) u126 126),(R Z6959 u88 88)⟩,⟨(R Z930 u84 84),(R u109 Z2325 109),(R Z5712 u48 48),(R (R Z7455 u16 16) u80 80)⟩,⟨(R u93 Z1287 93),Z2734,Z6204,(R u93 Z1287 93)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z1380 27),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R (R Z6324 u16 16) u44 44) u80 80)⟩,⟨Z296,Z1761,Z3843,(R Z6757 u44 44)⟩,⟨(R Z561 u91 91),Z2074,(R Z4927 u15 15),(R (R Z7191 u16 16) u80 80)⟩,⟨(R u20 Z1004 20),(R u113 Z2512 113),Z5960,(R Z7572 u88 88)⟩⟩,⟨⟨(R u65 Z67 65),(R u93 Z1488 93),(R Z3051 u91 91),Z6444⟩,⟨Z357,Z1824,Z4334,Z6793⟩,⟨(R Z612 u80 80),Z2184,(R (R (R Z5181 u43 43) u62 62) u126 126),(R (R Z7398 u16 16) u80 80)⟩,⟨Z1140,(R u113 Z2557 113),Z6024,(R (R Z7667 u44 44) u88 88)⟩⟩,⟨⟨(R u65 Z130 65),(R u93 Z1529 93),(R u109 (R u93 Z3151 93) 109),Z6540⟩,⟨(R u65 Z447 65),Z1859,(R (R Z4666 u62 62) u126 126),(R Z6864 u44 44)⟩,⟨(R Z771 u80 80),Z2275,(R (R (R Z5497 u43 43) u62 62) u126 126),(R (R (R Z7428 u16 16) u80 80) u88 88)⟩,⟨Z1200,Z2628,Z6136,Z1200⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1654 u88 88) u128 128),Z3632,Z6624⟩,⟨Z504,Z1963,(R Z4773 u15 15),(R Z6994 u44 44)⟩,⟨(R (R Z983 u84 84) u91 91),(R u109 Z2359 109),(R Z5724 u63 63),(R Z7489 u88 88)⟩,⟨Z1335,(R u120 Z2776 120),(R (R Z6234 u16 16) u80 80),Z1335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u27 Z1419 27),(R u113 Z2933 113),(R (R Z6340 u16 16) u80 80)⟩,⟨Z300,(R Z1789 u43 43),Z3868,Z6771⟩,⟨Z567,(R u109 Z2110 109),Z4970,Z7240⟩,⟨(R u20 Z1008 20),(R u113 Z2519 113),(R (R Z5972 u16 16) u80 80),(R Z7587 u128 128)⟩⟩,⟨⟨(R u65 Z71 65),(R u93 Z1493 93),(R u124 Z3088 124),(R Z6464 u88 88)⟩,⟨Z365,Z1831,(R (R Z4362 u62 62) u126 126),(R Z6806 u88 88)⟩,⟨(R Z617 u80 80),Z2188,(R Z5225 u15 15),(R (R Z7403 u16 16) u80 80)⟩,⟨(R Z1145 u88 88),(R u49 Z2576 49),Z6052,(R (R Z7671 u44 44) u88 88)⟩⟩,⟨⟨(R u20 Z160 20),(R Z1552 u126 126),(R (R Z3261 u111 111) u128 128),Z6556⟩,⟨Z472,Z1865,(R (R (R Z4702 u48 48) u62 62) u126 126),(R (R Z6933 u16 16) u80 80)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u124 Z2280 124),(R Z5537 u48 48),(R (R Z7436 u16 16) u80 80)⟩,⟨(R u20 Z1206 20),(R u124 Z2662 124),Z6152,(R u20 Z1206 20)⟩⟩,⟨⟨Z261,(R u49 (R u1 Z1669 1) 49),Z3641,(R Z6644 u44 44)⟩,⟨Z509,(R u39 Z1984 39),(R Z4808 u48 48),(R (R (R Z7070 u16 16) u80 80) u88 88)⟩,⟨(R u20 Z990 20),Z2472,Z5754,(R Z7500 u128 128)⟩,⟨Z1348,(R u120 Z2817 120),Z6264,Z1348⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z1452 124),(R u124 Z2976 124),Z6412⟩,⟨Z343,(R Z1813 u103 103),Z4006,(R (R (R Z6781 u16 16) u80 80) u88 88)⟩,⟨Z593,Z2136,(R (R Z5019 u62 62) u126 126),(R (R Z7296 u16 16) u80 80)⟩,⟨(R u93 Z1076 93),(R u49 Z2528 49),Z5992,(R Z7614 u44 44)⟩⟩,⟨⟨(R u65 Z116 65),(R u93 Z1497 93),(R u124 Z3098 124),(R Z6480 u88 88)⟩,⟨(R Z377 u16 16),Z1850,Z4514,(R (R Z6822 u44 44) u88 88)⟩,⟨(R u109 (R u93 Z664 93) 109),Z2235,(R (R (R Z5275 u15 15) u62 62) u126 126),(R (R Z7412 u16 16) u80 80)⟩,⟨Z1167,(R u113 Z2603 113),Z6084,(R Z7734 u44 44)⟩⟩,⟨⟨Z176,(R u93 Z1583 93),Z3393,Z6584⟩,⟨Z488,(R u109 Z1917 109),Z4738,(R (R (R Z6939 u16 16) u44 44) u80 80)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 Z2314 109),(R (R (R Z5575 u43 43) u62 62) u126 126),(R (R (R Z7446 u16 16) u44 44) u80 80)⟩,⟨(R u20 Z1213 20),(R u113 Z2708 113),(R (R Z6176 u16 16) u80 80),(R u20 Z1213 20)⟩⟩,⟨⟨Z276,(R u113 (R u65 Z1704 65) 113),Z3756,Z6676⟩,⟨Z542,(R u39 Z2031 39),Z4831,(R Z7100 u44 44)⟩,⟨(R u20 Z994 20),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z5781 u48 48) u62 62) u126 126),Z7516⟩,⟨Z1355,(R Z2839 u103 103),(R (R Z6294 u16 16) u80 80),Z1355⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13262 ok13262)
