import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964250382408) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 1008893184392658974) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653364932) (lf 9298113886230101524552) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440295513) (lf 639585919782993928) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 92918464454791) (lf 13087801408) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339772698647) (lf 138549740404812) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038111) (lf 1130533257969762312) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 1044913185855569934) (lf 3187075) (lf 3187075))) (node (node (lf 5435957263) (lf 1144050657881211000) (lf 5435957263) (lf 5435957263)) (node (lf 17114341567) (lf 14362705964) (lf 17114341567) (lf 17114341567)) (node (lf 16577798375) (lf 882787998591647766) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1153035866970128452) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 1134986279256686608) (lf 1269899) (lf 1269899)) (node (lf 128106595131529) (lf 12080218164) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007157) (lf 129752774836294) (lf 2007157) (lf 2007157)) (lf 3228021))) (node (node (node (lf 1597575) (lf 13087637548) (lf 1597575) (lf 1597575)) (node (lf 3154436111) (lf 136350046027806) (lf 3154436111) (lf 3154436111)) (node (lf 66526426865737) (lf 1135030259721961548) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754200461544) (lf 936823494653034504) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 9597722763) (lf 1135017070347386952) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220161174) (lf 6715398563727063498796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843877) (lf 85221546967052) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 9076861015148939018260) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 819747500822282256) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 128108474212521) (lf 936839992360697894) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260743) (lf 134148203937862) (lf 3260743) (lf 3260743))) (node (node (lf 1843345) (lf 954855490583167006) (lf 1843345) (lf 1843345)) (node (lf 44535388872717) (lf 9371810780636921724982) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028069) (lf 1062963871671484496) (lf 139104933028069) (lf 139104933028069)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 1116988373153112110) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 819750800967778350) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2056415) (lf 16644751480) (lf 2056415) (lf 2056415)) (node (lf 1153060609606910172) (lf 1152999579327774732) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 95117487743115) (lf 14227767331) (lf 95117487743115) (lf 95117487743115)) (node (lf 2056383) (lf 7822239236948668891180) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 882790748645785614) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 882796792335859750) (lf 3440925) (lf 3440925))) (node (node (lf 12147925139) (lf 7379481334988652527632) (lf 12147925139) (lf 12147925139)) (node (lf 1026930679425286276) (lf 9298113871936450363438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 16845045816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293529) (lf 1108015258624950360) (lf 3293529) (lf 3293529))) (node (node (lf 125356406571176) (lf 7822203200455068467230) (lf 125356406571176) (lf 125356406571176)) (node (lf 130856783577230) (lf 963880284305555520) (lf 130856783577230) (lf 130856783577230)) (node (lf 2023543) (lf 1062977065811017832) (lf 2023543) (lf 2023543)) (lf 107212048007184))) (node (node (node (lf 4765048839) (lf 117659958534198) (lf 4765048839) (lf 4765048839)) (node (lf 16308953267) (lf 12215189558) (lf 16308953267) (lf 16308953267)) (node (lf 8389369933) (lf 747682759421771784) (lf 8389369933) (lf 8389369933)) (node (lf 141304359002337) (lf 140746884317196) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 9731956875) (lf 139652339622014) (lf 9731956875) (lf 9731956875)) (node (lf 8389107757) (lf 7822320301741961707564) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 1130511268542185492) (lf 15906676933) (lf 15906676933)) (node (lf 3178801) (lf 127550328864824) (lf 3178801) (lf 3178801))) (node (node (lf 14429708439) (lf 9150404794865009737744) (lf 14429708439) (lf 14429708439)) (node (lf 57730333745223) (lf 9297978767246163886132) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773485231) (lf 1062957274601717828) (lf 140203773485231) (lf 140203773485231)) (lf 3342691)) (node (node (lf 127005338427527) (lf 8264961087021922041886) (lf 127005338427527) (lf 127005338427527)) (node (lf 16309215443) (lf 1117010368217940032) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421719) (lf 1130538762373087342) (lf 140204310421719) (lf 140204310421719)) (lf 819741998096760862)))) (node (node (node (node (lf 548871) (lf 14362894504) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 116558836432926) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 136352864600136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 675614715594063880) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731907717) (lf 1144019866924613667) (lf 9731907717) (lf 9731907717)) (node (lf 65424633258007) (lf 1144030864859971668) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843297) (lf 1107970729612066824) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 1153056754067488782) (lf 3260675) (lf 3260675))) (node (node (lf 5435957257) (lf 6346391609265000529936) (lf 5435957257) (lf 5435957257)) (node (lf 12819226783) (lf 9150593961442522431532) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 137998776336406) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 1098986069003272260) (lf 3506497) (lf 3506497))) (node (node (lf 1279072875734794252) (lf 9371900831738748370960) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1044949476249731208) (lf 14362771508) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727597867061) (lf 134150821412934) (lf 68727597867061) (lf 68727597867061)) (lf 3277175))) (node (node (node (lf 873778601320824964) (lf 1144021519279570988) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 25841409253391) (lf 9372062969021915398174) (lf 25841409253391) (lf 25841409253391)) (node (lf 778333) (lf 14363033684) (lf 778333) (lf 778333)) (node (lf 2089211) (lf 140746615734280) (lf 2089211) (lf 2089211))) (node (node (lf 7453250302387237781643) (lf 116561319460940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136309) (lf 9297942734051098345516) (lf 66524279136309) (lf 66524279136309)) (node (lf 843811) (lf 1044920335097200652) (lf 843811) (lf 843811)) (node (lf 3244303) (lf 7674728322658879438870) (lf 3244303) (lf 3244303))) (node (node (lf 10134659219) (lf 117659019640848) (lf 10134659219) (lf 10134659219)) (node (lf 42336097181701) (lf 100067235512366) (lf 42336097181701) (lf 42336097181701)) (node (lf 1049465172316979368) (lf 1130531060959739942) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162443) (lf 1108015258624950342) (lf 3162443) (lf 3162443))) (node (node (lf 319523) (lf 1116985077168799774) (lf 319523) (lf 319523)) (node (lf 100344827885064449117683724) (lf 117659958607926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905641205941) (lf 1130538760359821392) (lf 136905641205941) (lf 136905641205941)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 98961147322420) (lf 13221666949) (lf 13221666949)) (node (lf 3154485265) (lf 1135002774884286510) (lf 3154485265) (lf 3154485265)) (node (lf 1728667) (lf 138553498501216) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529086) (lf 882782497476739084) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 774698310208405636) (lf 1135023667417153620) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1400987) (lf 9150404810258172526636) (lf 1400987) (lf 1400987)) (node (lf 1089999768121016514) (lf 1044920335231418382) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3359007) (lf 140748629147686) (lf 3359007) (lf 3359007))) (node (node (lf 14295408773) (lf 9371729694952907980816) (lf 14295408773) (lf 14295408773)) (node (lf 1468213065706651654) (lf 1144031964774252590) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 68726792233005) (lf 138004682096696) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539291) (lf 9076870070726705397868) (lf 3539291) (lf 3539291))) (node (node (lf 1368103) (lf 7084360459103108497438) (lf 1368103) (lf 1368103)) (node (lf 44535388905489) (lf 9371846814931498893376) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975162423) (lf 1130537662458789992) (lf 69826975162423) (lf 69826975162423)) (lf 117660831580176))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (node (lf 31339638579221) (lf 1008911880922333248) (lf 31339638579221) (lf 31339638579221)) (node (lf 16980386013) (lf 882790748243132424) (lf 16980386013) (lf 16980386013)) (node (lf 141304358772929) (lf 7674521152677973508110) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10671480971) (lf 1117015865977405536) (lf 10671480971) (lf 10671480971)) (node (lf 4362592303) (lf 954857684640301100) (lf 4362592303) (lf 4362592303)) (node (lf 1876165) (lf 137998642118676) (lf 1876165) (lf 1876165)) (node (lf 3195187) (lf 140753326932024) (lf 3195187) (lf 3195187))) (node (node (lf 118208171532435) (lf 864770298393133072) (lf 118208171532435) (lf 118208171532435)) (node (lf 57729796874309) (lf 7822284277342989189172) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911023) (lf 1130537660042870852) (lf 16040911023) (lf 16040911023)) (lf 3342697)) (node (node (lf 1035927981128999046) (lf 864777994974527518) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 48933972369429) (lf 136352327729216) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204310323383) (lf 5239505895649074839560) (lf 140204310323383) (lf 140204310323383)) (lf 107212987531294)))) (node (node (node (node (lf 548883) (lf 139649252048963) (lf 548883) (lf 548883)) (node (lf 7315365933) (lf 1008923974879150110) (lf 7315365933) (lf 7315365933)) (node (lf 135254830145746) (lf 1008922871206674508) (lf 135254830145746) (lf 135254830145746)) (node (lf 141303956300021) (lf 74771488768008) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 13490069641) (lf 954873077803057219) (lf 13490069641) (lf 13490069641)) (node (lf 100617327796375) (lf 139652339400830) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457315920) (lf 698136016963354636) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3449251) (lf 882786896731209748) (lf 3449251) (lf 3449251))) (node (node (lf 9731956873) (lf 711647911062257680) (lf 9731956873) (lf 9731956873)) (node (lf 1441187619047702584) (lf 138550008840236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282196222757368004680) (lf 1130534358420930582) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195205) (lf 1153049061109858372) (lf 3195205) (lf 3195205))) (node (node (lf 1288081174635470870) (lf 138548129792016) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12175328511995280900106) (lf 136351522422836) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727329169461) (lf 138005219033158) (lf 68727329169461) (lf 68727329169461)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 900827139535339566) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 900814494748966956) (lf 131403384971407) (lf 131403384971407)) (node (lf 12765696389844770111562) (lf 136353669906516) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 14020088513050675347516) (lf 1044909887320686600) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5167489035) (lf 136352529055820) (lf 5167489035) (lf 5167489035)) (node (lf 1405189058262908980) (lf 963869287846936620) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 548899) (lf 1098963530625744908) (lf 548899) (lf 548899)) (node (lf 3277077) (lf 1153035863883120662) (lf 3277077) (lf 3277077))) (node (node (lf 7748434236364146507923) (lf 6715389541134645952528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926090784102505085681668) (lf 963880283097595950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449976939) (lf 1130537658029604902) (lf 7449976939) (lf 7449976939)) (node (lf 3244369) (lf 1098992666073038928) (lf 3244369) (lf 3244369))) (node (node (lf 11611218053) (lf 7379472335485979164702) (lf 11611218053) (lf 11611218053)) (node (lf 16040845521) (lf 14362787894) (lf 16040845521) (lf 16040845521)) (node (lf 139104664330421) (lf 138004547862616) (lf 139104664330421) (lf 139104664330421)) (lf 711647910458277904))) (node (node (node (lf 1543577607) (lf 12080021539) (lf 1543577607) (lf 1543577607)) (node (lf 167128854790160) (lf 954862088324022324) (lf 167128854790160) (lf 167128854790160)) (node (lf 1810525) (lf 139654620758136) (lf 1810525) (lf 1810525)) (node (lf 141304358953199) (lf 1153029266142167052) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1171471) (lf 1753123) (lf 1171471) (lf 1171471)) (node (lf 4362575925) (lf 864785691555921964) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 1130534357884059662) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 107758045659192) (lf 3162407) (lf 3162407))) (node (node (lf 30238650327059) (lf 98965710602256) (lf 30238650327059) (lf 30238650327059)) (node (lf 1646665) (lf 138550143057966) (lf 1646665) (lf 1646665)) (node (lf 138554371817700) (lf 107760394485828) (lf 138554371817700) (lf 138554371817700)) (lf 3440993)) (node (node (lf 100617059377319) (lf 98966650126366) (lf 100617059377319) (lf 100617059377319)) (node (lf 15101206729) (lf 1116998268757835840) (lf 15101206729) (lf 15101206729)) (node (lf 136905775538391) (lf 1071986464089030764) (lf 136905775538391) (lf 136905775538391)) (lf 13087408144))) (node (node (node (lf 1122313) (lf 900827140743299136) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 954873083440300104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8523620447) (lf 74775045652488) (lf 8523620447) (lf 8523620447)) (node (lf 141303956119745) (lf 7674728318260832927758) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11745353871) (lf 16644595832) (lf 11745353871) (lf 11745353871)) (node (lf 4228309023) (lf 1116987273641558060) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 1130533258775068692) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 1044942872669372484) (lf 3359031) (lf 3359031))) (node (node (lf 7896026205551422750854) (lf 7822320286348798918672) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729259970569) (lf 9371810779537410097204) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986913395) (lf 140750642962500) (lf 7986913395) (lf 7986913395)) (lf 3309933)) (node (node (lf 128104447402121) (lf 9150449838557864919070) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327403610133) (lf 9372062987713613070400) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372063017957968363702) (lf 630578720528236552) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 117660831694878)))) (node (node (node (node (lf 1204357) (lf 107213927055404) (lf 1204357) (lf 1204357)) (node (lf 15906218125) (lf 123155906297886) (lf 15906218125) (lf 15906218125)) (node (lf 135254830145686) (lf 1753164) (lf 135254830145686) (lf 135254830145686)) (node (lf 1153058410315284712) (lf 7674728314962298044424) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1138699) (lf 13422362691) (lf 1138699) (lf 1138699)) (node (lf 135802505322663) (lf 16912810108) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305041) (lf 85221546852364) (lf 15101305041) (lf 15101305041)) (node (lf 3178761) (lf 1153035863748902932) (lf 3178761) (lf 3178761))) (node (node (lf 114908697043081) (lf 9297870661063897497616) (lf 114908697043081) (lf 114908697043081)) (node (lf 581699) (lf 9372080991117006307372) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 882796796832153638) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342661) (lf 1044949469739221062) (lf 3342661) (lf 3342661))) (node (node (lf 1302673) (lf 9372080975723843518480) (lf 1302673) (lf 1302673)) (node (lf 59928820162635) (lf 864791189114060854) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905641320629) (lf 114359611883600) (lf 136905641320629) (lf 136905641320629)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 117659421663278) (lf 9463472261) (lf 9463472261)) (node (lf 131404458745999) (lf 11544100908) (lf 131404458745999) (lf 131404458745999)) (node (lf 2056413) (lf 9372081013107238862932) (lf 2056413) (lf 2056413)) (node (lf 141304224653533) (lf 1153056753664835592) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3020005381) (lf 139651063988300) (lf 3020005381) (lf 3020005381)) (node (lf 11585104751533025017898) (lf 9371756731943835041836) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1990885) (lf 698140415144149006) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 9076861016248450646038) (lf 3277079) (lf 3277079))) (node (node (lf 3556941829) (lf 94567664025616) (lf 3556941829) (lf 3556941829)) (node (lf 117111478853765) (lf 954858784151928878) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726091) (lf 138001863180344) (lf 15906726091) (lf 15906726091)) (node (lf 3539285) (lf 1153049061915164752) (lf 3539285) (lf 3539285))) (node (node (lf 15369314437) (lf 94568603549726) (lf 15369314437) (lf 15369314437)) (node (lf 130856783577290) (lf 136351656640566) (lf 130856783577290) (lf 130856783577290)) (node (lf 9298276040563618382004) (lf 138005219033176) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 774698303698001936))) (node (node (node (lf 2617368583) (lf 1144021519816441908) (lf 2617368583) (lf 2617368583)) (node (lf 12282405043) (lf 1144013272673927220) (lf 12282405043) (lf 12282405043)) (node (lf 794717) (lf 698136016694919176) (lf 794717) (lf 794717)) (node (lf 9445881521099733975230) (lf 8707800028486463782924) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 25840603750411) (lf 136353804738680) (lf 25840603750411) (lf 25840603750411)) (node (lf 4094074925) (lf 9150449846254446313516) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 1130494775867523092) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 114355115524152) (lf 3309863) (lf 3309863))) (node (node (lf 1252030385236402182) (lf 7379517363785671557136) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 40136939708425) (lf 7822239241346715402292) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554371768492) (lf 107762542116932) (lf 138554371768492) (lf 138554371768492)) (lf 3539297)) (node (node (lf 127005875314855) (lf 7084369466302363254814) (lf 127005875314855) (lf 127005875314855)) (node (lf 12470512450370236071954) (lf 9298113881832055013440) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 140204444672183) (lf 1108015261108060268) (lf 140204444672183) (lf 140204444672183)) (lf 1135014318145765392))) (node (node (node (lf 1188989884648439812) (lf 117660629622848) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134152566751380) (lf 116559507521612) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843423) (lf 137997836812296) (lf 1843423) (lf 1843423)) (node (lf 1157564759124213952) (lf 1044913185855422478) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1140973581) (lf 17046683715) (lf 1140973581) (lf 1140973581)) (node (lf 8523341855) (lf 9150539918246993887276) (lf 8523341855) (lf 8523341855)) (node (lf 7986798663) (lf 1130538756333289492) (lf 7986798663) (lf 7986798663)) (node (lf 3359035) (lf 936856480538820676) (lf 3359035) (lf 3359035))) (node (node (lf 1220745) (lf 9371846788543219826704) (lf 1220745) (lf 1220745)) (node (lf 57730333745161) (lf 109963242962996) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443662515) (lf 10402594886) (lf 16443662515) (lf 16443662515)) (lf 3309935)) (node (node (lf 90068884478223274941366282) (lf 9298059819944828796958) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632852) (lf 1117002666804346952) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372058511608756486326) (lf 639585917635510280) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1116999920575774750))))) (node (node (node (node (node (lf 90117) (lf 13087604812) (lf 90117) (lf 90117)) (node (lf 15772016811) (lf 10603823134) (lf 15772016811) (lf 15772016811)) (node (lf 990909030104334484) (lf 9371900862525073948744) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440295481) (lf 1152999579059339272) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 110510650499207) (lf 1116998268757762112) (lf 110510650499207) (lf 110510650499207)) (node (lf 65424767508519) (lf 117661972627540) (lf 65424767508519) (lf 65424767508519)) (node (lf 2089183) (lf 1071941932593037320) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 140747018534926) (lf 3195139) (lf 3195139))) (node (node (lf 1140957193) (lf 1144052852273938499) (lf 1140957193) (lf 1140957193)) (node (lf 12819292335) (lf 1135024765385277484) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 1130511268676403222) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 1044942872669519940) (lf 3375425) (lf 3375425))) (node (node (lf 156136825323532) (lf 116557896908816) (lf 156136825323532) (lf 156136825323532)) (node (lf 128107132035209) (lf 1116991671688069172) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727329415253) (lf 138004547862598) (lf 68727329415253) (lf 68727329415253)) (lf 3277173))) (node (node (node (lf 1204363) (lf 1116987273641295907) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 138549069316126) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 16643981388) (lf 66526963769417) (lf 66526963769417)) (node (lf 1024123) (lf 74772696842248) (lf 1024123) (lf 1024123))) (node (node (lf 13624254603) (lf 1144024264971190339) (lf 13624254603) (lf 13624254603)) (node (lf 1107986125593821334) (lf 783720898263105580) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942181) (lf 137998105100300) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 747680006213517334) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 900812294115098640) (lf 1543675923) (lf 1543675923)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 136904835670185) (lf 1130517866820010022) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293511) (lf 135247849783366) (lf 3293511) (lf 3293511))) (node (node (lf 1843393) (lf 117659019755550) (lf 1843393) (lf 1843393)) (node (lf 59928820162573) (lf 963880283634466870) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104933028053) (lf 1130533262801600592) (lf 139104933028053) (lf 139104933028053)) (lf 3359103))) (node (node (node (lf 1155205) (lf 819754092724666420) (lf 1155205) (lf 1155205)) (node (lf 1071961176664227982) (lf 95668786528302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826971) (lf 16913186940) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703836) (lf 747674507715854348) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 95117487743109) (lf 14227767363) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466539) (lf 963870387358580780) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 85221681184782) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 91265371258918) (lf 3473693) (lf 3473693))) (node (node (lf 14295408787) (lf 783705505100316688) (lf 14295408787) (lf 14295408787)) (node (lf 8412670170696942895236) (lf 9371900848231422787630) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 138004279394360) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 140753863868504) (lf 3359067) (lf 3359067))) (node (node (lf 125355869667460) (lf 95668115193886) (lf 125355869667460) (lf 125355869667460)) (node (lf 130856783528078) (lf 109964048269376) (lf 130856783528078) (lf 130856783528078)) (node (lf 69827109511283) (lf 1130533264412213352) (lf 69827109511283) (lf 69827109511283)) (lf 954842291477438480))) (node (node (node (lf 9597689991) (lf 117660831891510) (lf 9597689991) (lf 9597689991)) (node (lf 16308920467) (lf 1116992774421282870) (lf 16308920467) (lf 16308920467)) (node (lf 761933) (lf 1130494775062216712) (lf 761933) (lf 761933)) (node (lf 141304359002305) (lf 1153049057351761932) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 96216999387271) (lf 15033172003) (lf 96216999387271) (lf 96216999387271)) (node (lf 1024061) (lf 109962706092076) (lf 1024061) (lf 1024061)) (node (lf 1941733) (lf 85222083837972) (lf 1941733) (lf 1941733)) (node (lf 3211569) (lf 130849266401336) (lf 3211569) (lf 3211569))) (node (node (lf 12282159239) (lf 9297978747454954586128) (lf 12282159239) (lf 12282159239)) (node (lf 48933166964745) (lf 9371765743541136310324) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 1130533261996294212) (lf 16040943791) (lf 16040943791)) (lf 3178857)) (node (node (lf 819750800968704134) (lf 100066161770526) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14430134419) (lf 1135024766727454784) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 1130538762775740532) (lf 140204310421687) (lf 140204310421687)) (lf 864777994370547742)))) (node (node (node (node (lf 155659) (lf 123158389915744) (lf 155659) (lf 155659)) (node (lf 3020251149) (lf 9150539910550412492830) (lf 3020251149) (lf 3020251149)) (node (lf 1098999269653250196) (lf 138551887888456) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305946681) (lf 7674521149379438624776) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11342520453) (lf 1144019866924638272) (lf 11342520453) (lf 11342520453)) (node (lf 65424633159703) (lf 1753256) (lf 65424633159703) (lf 65424633159703)) (node (lf 12986944728738600517712) (lf 1130538755527983112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3285391) (lf 81369766494228) (lf 3285391) (lf 3285391))) (node (node (lf 10035389073414974177288) (lf 6641539514444890226704) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 17114325167) (lf 9298167914032467279916) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 1044920335768289302) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 1107993268392230980) (lf 3522881) (lf 3522881))) (node (node (lf 1302559) (lf 14362476560) (lf 1302559) (lf 1302559)) (node (lf 127556839309448) (lf 1144031965176905780) (lf 127556839309448) (lf 127556839309448)) (node (lf 66528305913909) (lf 138005084799046) (lf 66528305913909) (lf 66528305913909)) (lf 3309943))) (node (node (node (lf 1089541) (lf 819750793317302307) (lf 1089541) (lf 1089541)) (node (lf 61026049810447) (lf 9372080983420424912926) (lf 61026049810447) (lf 61026049810447)) (node (lf 761931) (lf 1117010369560117332) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 936823495189987336) (lf 2056435) (lf 2056435))) (node (node (lf 1155085) (lf 14362894412) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 9371729710346070769708) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1130531059214909452) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 882787996242837526) (lf 3457297) (lf 3457297))) (node (node (lf 12013707411) (lf 11275468816) (lf 12013707411) (lf 12013707411)) (node (lf 55531042086981) (lf 7379562416274619760686) (lf 55531042086981) (lf 55531042086981)) (node (lf 9150634525732254580904) (lf 1062940781927301158) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457357) (lf 140753863868486) (lf 3457357) (lf 3457357))) (node (node (lf 352291) (lf 1134999475678314526) (lf 352291) (lf 352291)) (node (lf 100344827939109294114897932) (lf 1008906378532192310) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905641074869) (lf 127553751547992) (lf 136905641074869) (lf 136905641074869)) (lf 3506559))) (node (node (node (lf 1613957) (lf 954862082686738484) (lf 1613957) (lf 1613957)) (node (lf 4362461201) (lf 1144009974139043886) (lf 4362461201) (lf 4362461201)) (node (lf 2056395) (lf 139653010145376) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 7674728317161321299980) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 94567664820362) (lf 1144030862041055299) (lf 94567664820362) (lf 94567664820362)) (node (lf 2056363) (lf 9297978762848117375020) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 1130531059349127182) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 9076861025044543668262) (lf 3408159) (lf 3408159))) (node (node (lf 14295670933) (lf 6715425569931664982032) (lf 14295670933) (lf 14295670933)) (node (lf 12027736542807803314182) (lf 123156980039726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13429720636300764741676) (lf 138005084799032) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3318163) (lf 9076897092324469669996) (lf 3318163) (lf 3318163))) (node (node (lf 10846928735012479320070) (lf 7822230222052832739358) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750395921) (lf 954868679756578880) (lf 53331750395921) (lf 53331750395921)) (node (lf 13798732086666477846630) (lf 1108013062084804712) (lf 13798732086666477846630) (lf 13798732086666477846630)) (lf 1008913528579162128))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864371) (lf 12886278208) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980353237) (lf 882780302010253320) (lf 16980353237) (lf 16980353237)) (node (lf 141304224751841) (lf 7674593210272011567118) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11745222795) (lf 1135030264486920288) (lf 11745222795) (lf 11745222795)) (node (lf 4362592287) (lf 117659287519276) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 1044920335634071572) (lf 1892455) (lf 1892455)) (node (lf 3309875) (lf 140753863868472) (lf 3309875) (lf 3309875))) (node (node (lf 118209782145171) (lf 7822284257551779889168) (lf 118209782145171) (lf 118209782145171)) (node (lf 44535120437257) (lf 963875885453672500) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718383) (lf 1107993270875504708) (lf 17114718383) (lf 17114718383)) (lf 3178861)) (node (node (lf 1035927981531652230) (lf 7822284265248361283614) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327135158293) (lf 138551351017536) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310192311) (lf 7231754255613330292744) (lf 140204310192311) (lf 140204310192311)) (lf 954849988058832926)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297596391964716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315234829) (lf 14362591262) (lf 7315234829) (lf 7315234829)) (node (lf 122060220809366) (lf 14227767372) (lf 122060220809366) (lf 122060220809366)) (node (lf 136905775554793) (lf 936823494652919816) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 110512261177481) (lf 954873085252239432) (lf 110512261177481) (lf 110512261177481)) (node (lf 135801968418983) (lf 15033761888) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401323098192) (lf 698139315498287116) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3514795) (lf 81369766608916) (lf 3514795) (lf 3514795))) (node (node (lf 114908697059465) (lf 7822131135164449013776) (lf 114908697059465) (lf 114908697059465)) (node (lf 17248559295) (lf 139649520484396) (lf 17248559295) (lf 17248559295)) (node (lf 1621361843598311496) (lf 1130537656955863062) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3227973) (lf 9076861041537218084932) (lf 3227973) (lf 3227973))) (node (node (lf 1288081174635470862) (lf 139647641436176) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1925323) (lf 138550545711156) (lf 1925323) (lf 1925323)) (node (lf 112434528969722038816768052) (lf 17181139014) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 95662612439086) (lf 1409392645) (lf 1409392645)) (node (lf 105015105872015) (lf 94569274900524) (lf 105015105872015) (lf 105015105872015)) (node (lf 1827037) (lf 138552693194836) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 140746615881736) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1140957189) (lf 138546787221571) (lf 1140957189) (lf 1140957189)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 1130537656284774412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162391) (lf 1071939182068957206) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 7084324422609508073488) (lf 1220629) (lf 1220629)) (node (lf 97926681079912863791333380) (lf 109962840309806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742795) (lf 1130538757541249062) (lf 7315742795) (lf 7315742795)) (node (lf 3342675) (lf 140751447720016) (lf 3342675) (lf 3342675))) (node (node (lf 15369347241) (lf 774706002426953758) (lf 15369347241) (lf 15369347241)) (node (lf 16040730767) (lf 1117010367546851382) (lf 16040730767) (lf 16040730767)) (node (lf 134705544077493) (lf 130852286480472) (lf 134705544077493) (lf 134705544077493)) (lf 878288798419763216))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 1008905283852566580) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 139654889193596) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953183) (lf 140746884169740) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 17043571204107) (lf 1753155) (lf 17043571204107) (lf 17043571204107)) (node (lf 4362575917) (lf 7822284272944942678060) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 1098963530759962638) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 140750642249784) (lf 3211559) (lf 3211559))) (node (node (lf 30238650327047) (lf 9150395787665754980368) (lf 30238650327047) (lf 30238650327047)) (node (lf 44535120453701) (lf 139649654702126) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233580) (lf 138001863196740) (lf 130307833233580) (lf 130307833233580)) (lf 3473761)) (node (node (lf 96218610196615) (lf 9150395795362336374814) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399313) (lf 1135012667535753280) (lf 14027399313) (lf 14027399313)) (node (lf 136905775538359) (lf 1130534364192292972) (lf 136905775538359) (lf 136905775538359)) (lf 1116971880478695440))) (node (node (node (lf 1188959098322862084) (lf 105558217064483) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148170901) (lf 117661167321160) (lf 12148170901) (lf 12148170901)) (node (lf 6510338079) (lf 137997836664840) (lf 6510338079) (lf 6510338079)) (node (lf 1157564759124410592) (lf 882783598196326414) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 6420178585566483398790) (lf 16912449603) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8523341879) (lf 1135001672419475500) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 1071941933398343700) (lf 7986864231) (lf 7986864231)) (node (lf 3424567) (lf 1098986069003124804) (lf 3424567) (lf 3424567))) (node (node (lf 1237141) (lf 109960827043856) (lf 1237141) (lf 1237141)) (node (lf 57730333810761) (lf 900818886621462580) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852679251) (lf 140754334285892) (lf 7852679251) (lf 7852679251)) (lf 3162479)) (node (node (lf 15637749897) (lf 9298023791147809767454) (lf 15637749897) (lf 15637749897)) (node (lf 64327135043605) (lf 9372081002112122585152) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957968232630) (lf 1152998479547695112) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 10603749406)))) (node (node (node (node (lf 1597573) (lf 117659287257123) (lf 1597573) (lf 1597573)) (node (lf 129753983303820) (lf 9150593953745941037086) (lf 129753983303820) (lf 129753983303820)) (node (lf 1108007568553951382) (lf 139652339056716) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477940) (lf 882780299661443080) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1006739467) (lf 13423370312) (lf 1006739467) (lf 1006739467)) (node (lf 135801968320663) (lf 17047027838) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821469) (lf 137998104985612) (lf 17248821469) (lf 17248821469)) (node (lf 3211529) (lf 1044916484390453268) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 9371657637358869921808) (lf 14026940557) (lf 14026940557)) (node (lf 614467) (lf 7822230230848925761582) (lf 614467) (lf 614467)) (node (lf 128108608430249) (lf 1130511269750145062) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162439) (lf 140751447654470) (lf 3162439) (lf 3162439))) (node (node (lf 1581215) (lf 774711505488019486) (lf 1581215) (lf 1581215)) (node (lf 44535388921869) (lf 963875885587890230) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104664576213) (lf 138002668650576) (lf 139104664576213) (lf 139104664576213)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 11677319203) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 1116987276863143980) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810587) (lf 15034138720) (lf 1810587) (lf 1810587)) (node (lf 139104664527069) (lf 639588117598289932) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5167489029) (lf 117661971939395) (lf 5167489029) (lf 5167489029)) (node (lf 1564851) (lf 7084369473998944649260) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 747682759824424974) (lf 1876163) (lf 1876163)) (node (lf 3326231) (lf 140748628885542) (lf 3326231) (lf 3326231))) (node (node (lf 5704425477) (lf 9150359758868735950864) (lf 5704425477) (lf 5704425477)) (node (lf 125907571875973) (lf 11677564974) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726059) (lf 10402447416) (lf 15906726059) (lf 15906726059)) (node (lf 3178841) (lf 9076861048134287851600) (lf 3178841) (lf 3178841))) (node (node (lf 12148121733) (lf 9150359766565317345310) (lf 12148121733) (lf 12148121733)) (node (lf 122059750981774) (lf 138550679928886) (lf 122059750981774) (lf 122059750981774)) (node (lf 9150688575524852891828) (lf 17181139032) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 819734301515366416))) (node (node (node (lf 4764852231) (lf 900819985864613942) (lf 4764852231) (lf 4764852231)) (node (lf 12148170899) (lf 900819992307105846) (lf 12148170899) (lf 12148170899)) (node (lf 6241820749) (lf 698139315229851656) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 1153035863212032012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 25840603750407) (lf 138552827412547) (lf 25840603750407) (lf 25840603750407)) (node (lf 499765) (lf 9298023798844391161900) (lf 499765) (lf 499765)) (node (lf 15638241477) (lf 85222083723284) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 1044949469739221048) (lf 3326247) (lf 3326247))) (node (node (lf 12282159251) (lf 819734302119346192) (lf 12282159251) (lf 12282159251)) (node (lf 48933703852103) (lf 963870387895451700) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 138001863344196) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 127004935774343) (lf 819741998700740638) (lf 127004935774343) (lf 127004935774343)) (node (lf 14430150867) (lf 9371900858127027437632) (lf 14430150867) (lf 14430150867)) (node (lf 136905775440087) (lf 1130538762238869612) (lf 136905775440087) (lf 136905775440087)) (lf 1143993478645571600))) (node (node (node (lf 1188989885118226438) (lf 1008913531800387648) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1499191) (lf 14362673228) (lf 1499191) (lf 1499191)) (node (lf 17114603743) (lf 1044920334828765192) (lf 17114603743) (lf 17114603743)) (node (lf 1157564758855778496) (lf 936826793724870670) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 44531361898509) (lf 17047249022) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953575607) (lf 9298113870836938735660) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 747682760361295894) (lf 7986798631) (lf 7986798631)) (node (lf 3391803) (lf 8560226106682844512324) (lf 3391803) (lf 3391803))) (node (node (lf 10067542152) (lf 954842291477512208) (lf 10067542152) (lf 10067542152)) (node (lf 99135754527523827993837576) (lf 9150485879449511854132) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577880243) (lf 16845045830) (lf 16577880243) (lf 16577880243)) (lf 3342703)) (node (node (lf 11745468587) (lf 9371846796239801221150) (lf 11745468587) (lf 11745468587)) (node (lf 117112149942421) (lf 1135017065582264392) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 7231763262812585050120) (lf 2039929) (lf 2039929)) (lf 1134993975838007326))))) (node (node (node (node (node (lf 548869) (lf 116559507521571) (lf 548869) (lf 548869)) (node (lf 15771984011) (lf 1116979577060163614) (lf 15771984011) (lf 15771984011)) (node (lf 1098999269653364884) (lf 14362935368) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528440164409) (lf 666607516339306504) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 11342520455) (lf 1135012667535654947) (lf 11342520455) (lf 11342520455)) (node (lf 65424767508503) (lf 14228455508) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826975) (lf 1098963530357309448) (lf 1826975) (lf 1826975)) (node (lf 3219847) (lf 9076861011850404134926) (lf 3219847) (lf 3219847))) (node (node (lf 44531361882121) (lf 1144052856904466556) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292319) (lf 1144031964640034860) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 85222218055702) (lf 16577847527) (lf 16577847527)) (node (lf 3408193) (lf 1062957271447437380) (lf 3408193) (lf 3408193))) (node (node (lf 156136825651220) (lf 9150539902853831098384) (lf 156136825651220) (lf 156136825651220)) (node (lf 127557309112516) (lf 116560312827956) (lf 127557309112516) (lf 127557309112516)) (node (lf 68727329415221) (lf 130852286480454) (lf 68727329415221) (lf 68727329415221)) (lf 3211639))) (node (node (node (lf 1597579) (lf 1135014320024813612) (lf 1597579) (lf 1597579)) (node (lf 7449600047) (lf 139648580960286) (lf 7449600047) (lf 7449600047)) (node (lf 1549304248486494280) (lf 16912449612) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 1040507) (lf 1044909887320539144) (lf 1040507) (lf 1040507))) (node (node (lf 11476787339) (lf 1144024269602144328) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220062870) (lf 963865989312004140) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 827459) (lf 936833944040112140) (lf 827459) (lf 827459)) (node (lf 3244301) (lf 82469278122006) (lf 3244301) (lf 3244301))) (node (node (lf 3422740499) (lf 92368641032208) (lf 3422740499) (lf 3422740499)) (node (lf 1613893) (lf 963870387492798510) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 137999850078246) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342663) (lf 17180590150) (lf 3342663) (lf 3342663))) (node (node (lf 15101075601) (lf 1008898686111711262) (lf 15101075601) (lf 15101075601)) (node (lf 59928551661581) (lf 109963377180726) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028021) (lf 1130534362313244752) (lf 139104933028021) (lf 139104933028021)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 864790088998453300) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 11678318638) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728715) (lf 17047404670) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 1062926485121597452) (lf 2089087) (lf 2089087))) (node (node (lf 774698310208405636) (lf 14228676692) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466523) (lf 8264961094718503436332) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 137998239318030) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 936839987864404006) (lf 3490077) (lf 3490077))) (node (node (lf 117110136283283) (lf 963865987432955920) (lf 117110136283283) (lf 117110136283283)) (node (lf 1026937276495052932) (lf 14362722350) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792478797) (lf 129752774836280) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391835) (lf 9076861061328427384936) (lf 3391835) (lf 3391835))) (node (node (lf 125356406538372) (lf 9371729702649489375262) (lf 125356406538372) (lf 125356406538372)) (node (lf 1712209) (lf 9150485886046581620800) (lf 1712209) (lf 1712209)) (node (lf 69827109511223) (lf 1071984265065775208) (lf 69827109511223) (lf 69827109511223)) (lf 954870333050617872))) (node (node (node (lf 10134560903) (lf 1008913531129298998) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177462849682) (lf 1135007172930797622) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1024093) (lf 85221278416904) (lf 1024093) (lf 1024093)) (node (lf 141304358969569) (lf 9076861010750892507148) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 9731956871) (lf 15033172035) (lf 9731956871) (lf 9731956871)) (node (lf 1564735) (lf 9150485875051465343020) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 137998641971220) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 17180590136) (lf 3244337) (lf 3244337))) (node (node (lf 14429642887) (lf 9371765723749927010320) (lf 14429642887) (lf 14429642887)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718439) (lf 1071964473856475204) (lf 17114718439) (lf 17114718439)) (lf 3211625)) (node (node (lf 1035927981531660455) (lf 9297978755151535980574) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1744981) (lf 1144031965982212160) (lf 1744981) (lf 1744981)) (node (lf 135805995245751) (lf 140754334679156) (lf 135805995245751) (lf 135805995245751)) (lf 900827138461597726)))) (node (node (node (node (lf 548875) (lf 1597608) (lf 548875) (lf 548875)) (node (lf 7315234859) (lf 9298113863140357341214) (lf 7315234859) (lf 7315234859)) (node (lf 135804116164759) (lf 139651399532616) (lf 135804116164759) (lf 135804116164759)) (node (lf 66527500640313) (lf 747672309632122888) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13490004101) (lf 109956263641123) (lf 13490004101) (lf 13490004101)) (node (lf 93694038668630720082395158) (lf 136353804517496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1585320401457348696) (lf 140747891343368) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 140747420925972) (lf 3293443) (lf 3293443))) (node (node (lf 79724190736521) (lf 6715326490739862650896) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325151) (lf 9371954890327439704108) (lf 17114325151) (lf 17114325151)) (node (lf 1621361843598311524) (lf 1130531059885998102) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3547567) (lf 140750642413636) (lf 3547567) (lf 3547567))) (node (node (lf 1288063580368977934) (lf 123154966773776) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 127557309112456) (lf 123157382692916) (lf 127557309112456) (lf 127557309112456)) (node (lf 68727329300565) (lf 135250333057094) (lf 68727329300565) (lf 68727329300565)) (lf 3342711))) (node (node (node (lf 872488965) (lf 819750794189783086) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 819749701456150572) (lf 96218744414351) (lf 96218744414351)) (node (lf 778323) (lf 1135024768069632084) (lf 778323) (lf 778323)) (node (lf 2056427) (lf 8560226073697495678984) (lf 2056427) (lf 2056427))) (node (node (lf 1140957195) (lf 622659) (lf 1140957195) (lf 1140957195)) (node (lf 66524816023605) (lf 7084360466799689891884) (lf 66524816023605) (lf 66524816023605)) (node (lf 876611) (lf 1062934733606715404) (lf 876611) (lf 876611)) (node (lf 3178773) (lf 82469278236694) (lf 3178773) (lf 3178773))) (node (node (lf 14161191059) (lf 1116985076229275664) (lf 14161191059) (lf 14161191059)) (node (lf 46734412128261) (lf 105564793733166) (lf 46734412128261) (lf 46734412128261)) (node (lf 1117020816129196200) (lf 1130533259983028262) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3178833) (lf 1044949469739286608) (lf 3178833) (lf 3178833))) (node (node (lf 417827) (lf 1144006674933071902) (lf 417827) (lf 417827)) (node (lf 16040730827) (lf 12214435894) (lf 16040730827) (lf 16040730827)) (node (lf 139104664461525) (lf 138004279394392) (lf 139104664461525) (lf 139104664461525)) (lf 3539327))) (node (node (node (lf 1105927) (lf 117659824316468) (lf 1105927) (lf 1105927)) (node (lf 4362444817) (lf 819754099502661684) (lf 4362444817) (lf 4362444817)) (node (lf 1663131) (lf 9298276029010826690656) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 882782498684698636) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 94567463469188) (lf 1144030866671910996) (lf 94567463469188) (lf 94567463469188)) (node (lf 2056347) (lf 9371765739143089799212) (lf 2056347) (lf 2056347)) (node (lf 7852597349) (lf 1062934733740933134) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 107756837699640) (lf 3490079) (lf 3490079))) (node (node (lf 954862087049461892) (lf 7084360451406527102992) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12027736542807803314182) (lf 9150593962542034059310) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104127639725) (lf 138005219033144) (lf 139104127639725) (lf 139104127639725)) (lf 3375457)) (node (node (lf 10847144907794593103878) (lf 963869286907412510) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750363153) (lf 117660629696576) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798705064518622167094) (lf 1130538761970434152) (lf 13798705064518622167094) (lf 13798705064518622167094)) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 1135014320695902262) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 1144019869743693888) (lf 64325255864341) (lf 64325255864341)) (node (lf 138553499295956) (lf 1130511267736879112) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304224751809) (lf 936826793187803150) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10671480967) (lf 16643981347) (lf 10671480967) (lf 10671480967)) (node (lf 8523358271) (lf 1008900880974053420) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 1130531059751780372) (lf 7449944167) (lf 7449944167)) (node (lf 3326259) (lf 936856480001867844) (lf 3326259) (lf 3326259))) (node (node (lf 118208171532423) (lf 105562780467216) (lf 118208171532423) (lf 118208171532423)) (node (lf 57730333745221) (lf 105565196386356) (lf 57730333745221) (lf 57730333745221)) (node (lf 1144045712696983726) (lf 1107993268728021060) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3195245)) (node (node (lf 11342766217) (lf 963875883977277470) (lf 11342766217) (lf 11342766217)) (node (lf 64327403610181) (lf 139650862661696) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805189939383) (lf 630578719320277000) (lf 135805189939383) (lf 135805189939383)) (lf 954870333990141982)))) (node (node (node (node (lf 1106053) (lf 819749693805658147) (lf 1106053) (lf 1106053)) (node (lf 11611234445) (lf 1117010365936238622) (lf 11611234445) (lf 11611234445)) (node (lf 1108007568553951382) (lf 1117009263874179148) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956300009) (lf 140746615619592) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 13490266249) (lf 117661166534723) (lf 13490266249) (lf 13490266249)) (node (lf 135801968418967) (lf 1117015864165466208) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101321425) (lf 698140415009931276) (lf 15101321425) (lf 15101321425)) (node (lf 3547567) (lf 936830092259754004) (lf 3547567) (lf 3547567))) (node (node (lf 14026940559) (lf 86871082516496) (lf 14026940559) (lf 14026940559)) (node (lf 17181450430) (lf 9298276000423524368428) (lf 17181450430) (lf 17181450430)) (node (lf 1621361843598295112) (lf 1130538756467507222) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3260741) (lf 1153051260133146692) (lf 3260741) (lf 3260741))) (node (node (lf 10671546511) (lf 9298275985030361579536) (lf 10671546511) (lf 10671546511)) (node (lf 1663115) (lf 139650057355316) (lf 1663115) (lf 1663115)) (node (lf 139104933028083) (lf 17180876870) (lf 139104933028083) (lf 139104933028083)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 107214061273134) (lf 4630618117) (lf 4630618117)) (node (lf 131404458746023) (lf 954857690277511212) (lf 131404458746023) (lf 131404458746023)) (node (lf 1810643) (lf 139652204838996) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 1153049057083326472) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3020038157) (lf 138551552344140) (lf 3020038157) (lf 3020038157)) (node (lf 1007677) (lf 98967589650476) (lf 1007677) (lf 1007677)) (node (lf 1892581) (lf 1107970729880502284) (lf 1892581) (lf 1892581)) (node (lf 3211543) (lf 1098960780235833366) (lf 3211543) (lf 3211543))) (node (node (lf 3556941843) (lf 7379472327789397770256) (lf 3556941843) (lf 3556941843)) (node (lf 97926681115941660810297348) (lf 9298059828740921819182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 140748629696550) (lf 7315742763) (lf 7315742763)) (node (lf 3391829) (lf 8707908152260916215888) (lf 3391829) (lf 3391829))) (node (node (lf 12148088965) (lf 7822194193255813709854) (lf 12148088965) (lf 12148088965)) (node (lf 16040681615) (lf 123157516910646) (lf 16040681615) (lf 16040681615)) (node (lf 9298276040563618513108) (lf 138004682096728) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 92368640696336))) (node (node (node (lf 4764803079) (lf 1135006070465912884) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 12080971828) (lf 3691421747) (lf 3691421747)) (node (lf 6510321741) (lf 698134917183275016) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953151) (lf 936825694213242892) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 17043571204103) (lf 1753283) (lf 17043571204103) (lf 17043571204103)) (node (lf 532541) (lf 963875884916801580) (lf 532541) (lf 532541)) (node (lf 7852564549) (lf 140747891392526) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 5906153528) (lf 3227943) (lf 3227943))) (node (node (lf 1252030385236402194) (lf 9297969740255699828752) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 48933166964805) (lf 9372062977818008420398) (lf 48933166964805) (lf 48933166964805)) (node (lf 138554371817644) (lf 936856485035114564) (lf 138554371817644) (lf 138554371817644)) (lf 3490145)) (node (node (lf 127005338443943) (lf 9297969747952281223198) (lf 127005338443943) (lf 127005338443943)) (node (lf 123159329702032) (lf 116561118134336) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204444672231) (lf 1099008061853302892) (lf 140204444672231) (lf 140204444672231)) (lf 1134986279256350736))) (node (node (node (lf 9740205138888510980100) (lf 105558217089088) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702322573461) (lf 13423149128) (lf 134702322573461) (lf 134702322573461)) (node (lf 8523603999) (lf 936833943771676680) (lf 8523603999) (lf 8523603999)) (node (lf 1157564759124410560) (lf 936826793187917838) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (node (lf 4228243487) (lf 1144008871808434220) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 1098963531162615828) (lf 7449927751) (lf 7449927751)) (node (lf 3178809) (lf 1107993268392083524) (lf 3178809) (lf 3178809))) (node (node (lf 10134659209) (lf 9150485859658302554128) (lf 10134659209) (lf 10134659209)) (node (lf 48933703852041) (lf 7822320306140008218676) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577896691) (lf 114359611818054) (lf 16577896691) (lf 16577896691)) (lf 3244399)) (node (node (lf 127554691580040) (lf 9371810767442782191646) (lf 127554691580040) (lf 127554691580040)) (node (lf 102762974726248130400632900) (lf 954873077803089992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9150697582724241866934) (lf 5534662808028219293704) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13087522846)))) (node (node (node (node (lf 1138823) (lf 1008913530458210348) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 9298167906335885885470) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 15033172044) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708437736) (lf 8560172030501967134728) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2885804043) (lf 1117002666804314179) (lf 2885804043) (lf 2885804043)) (node (lf 855784546461073558) (lf 1135043456814514296) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17248821457) (lf 882790748511567884) (lf 17248821457) (lf 17248821457)) (node (lf 3227913) (lf 1071938082557329428) (lf 3227913) (lf 3227913))) (node (node (lf 14026940553) (lf 783718703803252752) (lf 14026940553) (lf 14026940553)) (node (lf 680003) (lf 963869287981154350) (lf 680003) (lf 680003)) (node (lf 136904835899593) (lf 91269867552806) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211591) (lf 127550328864838) (lf 3211591) (lf 3211591))) (node (node (lf 1843359) (lf 819747501761806366) (lf 1843359) (lf 1843359)) (node (lf 59928551710733) (lf 105565330604086) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664576181) (lf 1044949473161969744) (lf 139104664576181) (lf 139104664576181)) (lf 3441021))) (node (node (node (lf 1122437) (lf 11677491246) (lf 1122437) (lf 1122437)) (node (lf 1071961176664260774) (lf 1135001675372658732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827027) (lf 1117015867252473952) (lf 1827027) (lf 1827027)) (node (lf 1153060609606975724) (lf 7674485122781442850828) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5167751181) (lf 117661972848724) (lf 5167751181) (lf 5167751181)) (node (lf 1564843) (lf 7379517379178834346028) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 85221681070094) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 882796791127900198) (lf 3375389) (lf 3375389))) (node (node (lf 5704687637) (lf 9297933711458680799248) (lf 5704687637) (lf 5704687637)) (node (lf 1026937276696404162) (lf 963886880167460910) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040943819) (lf 16844898360) (lf 16040943819) (lf 16040943819)) (node (lf 3211609) (lf 1099005860212703320) (lf 3211609) (lf 3211609))) (node (node (lf 15369412781) (lf 9297933719155262193694) (lf 15369412781) (lf 15369412781)) (node (lf 130855844003982) (lf 139650191573046) (lf 130855844003982) (lf 130855844003982)) (node (lf 9298262528114529304756) (lf 17180876888) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 900827137522073616))) (node (node (node (lf 2617434119) (lf 900827140072210486) (lf 2617434119) (lf 2617434119)) (node (lf 16308936883) (lf 100066833039414) (lf 16308936883) (lf 16308936883)) (node (lf 8389369941) (lf 1130484879457419272) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 1044912086343942156) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9961448974183116652550) (lf 138552827994236) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8389107765) (lf 9371810775139363586092) (lf 8389107765) (lf 8389107765)) (node (lf 1908965) (lf 137998641856532) (lf 1908965) (lf 1908965)) (node (lf 3309867) (lf 1098992666072973368) (lf 3309867) (lf 3309867))) (node (node (lf 14429642899) (lf 7822239221555506102288) (lf 14429642899) (lf 14429642899)) (node (lf 57729796874311) (lf 8264961099116549947444) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648378493627318318) (lf 1044942876092203076) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3195235)) (node (node (lf 100617059360903) (lf 7822239229252087496734) (lf 100617059360903) (lf 100617059360903)) (node (lf 16309199059) (lf 1008923977160851520) (lf 16309199059) (lf 16309199059)) (node (lf 136905775440055) (lf 1099009161364930670) (lf 136905775440055) (lf 136905775440055)) (lf 1144021517400522768))) (node (node (node (lf 1188989885118226436) (lf 12885426211) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 31339772796951) (lf 123156577386572) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827031) (lf 1130531058946473992) (lf 1827031) (lf 1827031)) (node (lf 1157563659344150720) (lf 8560226076996030562318) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1140973577) (lf 1135043458626453624) (lf 1140973577) (lf 1140973577)) (node (lf 12953575599) (lf 9371900847131911159852) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 1130494776001740822) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 8707800059272789360708) (lf 3506491) (lf 3506491))) (node (node (lf 1302683) (lf 9664299024) (lf 1302683) (lf 1302683)) (node (lf 128107132035269) (lf 9298059832039456702516) (lf 128107132035269) (lf 128107132035269)) (node (lf 16309182643) (lf 127553751547974) (lf 16309182643) (lf 16309182643)) (lf 3482023)) (node (node (lf 11611234443) (lf 954849988058906654) (lf 11611234443) (lf 11611234443)) (node (lf 121510330671253) (lf 963886881912291400) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393817) (lf 639585918575034376) (lf 66528440393817) (lf 66528440393817)) (lf 1135014319085289502))))) (node (node (node (node (node (lf 155655) (lf 116561320149076) (lf 155655) (lf 155655)) (node (lf 1053937981860438154) (lf 963886879093719070) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1098995421161226388) (lf 1117010368754810952) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306077785) (lf 6124994647185017716744) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13490004103) (lf 1135014321366990912) (lf 13490004103) (lf 13490004103)) (node (lf 65424633258023) (lf 1135023665605214292) (lf 65424633258023) (lf 65424633258023)) (node (lf 17114587295) (lf 1130537656016338952) (lf 17114587295) (lf 17114587295)) (node (lf 3227907) (lf 9076870019049658892302) (lf 3227907) (lf 3227907))) (node (node (lf 5435957261) (lf 756691608480759824) (lf 5435957261) (lf 5435957261)) (node (lf 17114325175) (lf 123156845821996) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 137998776188950) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 1071964470836396100) (lf 3440961) (lf 3440961))) (node (node (lf 156136825651212) (lf 9298113855443775946768) (lf 156136825651212) (lf 156136825651212)) (node (lf 114362699776136) (lf 1008923976355545140) (lf 114362699776136) (lf 114362699776136)) (node (lf 68727597867093) (lf 138004682096710) (lf 68727597867093) (lf 68727597867093)) (lf 3252619))) (node (node (node (lf 1597587) (lf 1144008871808172067) (lf 1597587) (lf 1597587)) (node (lf 7449468943) (lf 9298275992726942973982) (lf 7449468943) (lf 7449468943)) (node (lf 1549304248956297288) (lf 17046683724) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2072827) (lf 1098953083654291464) (lf 2072827) (lf 2072827))) (node (node (lf 13624270987) (lf 116553870311491) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558581) (lf 95669054717996) (lf 35737953558581) (lf 35737953558581)) (node (lf 843843) (lf 85221547114508) (lf 843843) (lf 843843)) (node (lf 3162383) (lf 140747555143702) (lf 3162383) (lf 3162383))) (node (node (lf 5570224147) (lf 954855489643642896) (lf 5570224147) (lf 5570224147)) (node (lf 46734412161093) (lf 8264961095818015064110) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425576) (lf 1044926383417786406) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457353) (lf 140753058463814) (lf 3457353) (lf 3457353))) (node (node (lf 123158188507280) (lf 11275583518) (lf 123158188507280) (lf 123158188507280)) (node (lf 100344237589254090412032012) (lf 9150485880549023481910) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905641205973) (lf 1130537660848177232) (lf 136905641205973) (lf 136905641205973)) (lf 3408255))) (node (node (node (lf 1220741) (lf 900818886352986164) (lf 1220741) (lf 1220741)) (node (lf 4362461229) (lf 1116988376374771758) (lf 4362461229) (lf 4362461229)) (node (lf 2056403) (lf 136354475212896) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 140746884055052) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 79174300680324) (lf 1117009263874179139) (lf 79174300680324) (lf 79174300680324)) (node (lf 2056371) (lf 100067101294636) (lf 2056371) (lf 2056371)) (node (lf 1990851) (lf 936833944174329870) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 1153035864956862502) (lf 3522845) (lf 3522845))) (node (node (lf 12147925125) (lf 95667175669776) (lf 12147925125) (lf 12147925125)) (node (lf 1468229558448218178) (lf 1117010367009980462) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 68726792429645) (lf 138004547862584) (lf 68726792429645) (lf 68726792429645)) (node (lf 3490139) (lf 1153055660595642472) (lf 3490139) (lf 3490139))) (node (node (lf 125356406571140) (lf 6715425577628246376478) (lf 125356406571140) (lf 125356406571140)) (node (lf 53331750395977) (lf 9298059838636526469184) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975260727) (lf 1130534363923857512) (lf 69826975260727) (lf 69826975260727)) (lf 117657408397328))) (node (node (node (lf 11208302727) (lf 12214255651) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 1144014372185554998) (lf 1482805) (lf 1482805)) (node (lf 15101305045) (lf 137997836550152) (lf 15101305045) (lf 15101305045)) (node (lf 141304358969537) (lf 7674512145478718750734) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11745239183) (lf 15033983072) (lf 11745239183) (lf 11745239183)) (node (lf 4362592311) (lf 9298059827641410191404) (lf 4362592311) (lf 4362592311)) (node (lf 2007269) (lf 85222083985428) (lf 2007269) (lf 2007269)) (node (lf 3309873) (lf 1108015258624950328) (lf 3309873) (lf 3309873))) (node (node (lf 14429905047) (lf 7379562399781945344016) (lf 14429905047) (lf 14429905047)) (node (lf 48933703852101) (lf 864790089602433076) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773452463) (lf 1098986071620747332) (lf 140203773452463) (lf 140203773452463)) (lf 3309929)) (node (node (lf 1035923583082487942) (lf 9371765731446508404766) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 64327403610195) (lf 123158187999296) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310323415) (lf 140754334695542) (lf 140204310323415) (lf 140204310323415)) (lf 86866519416862)))) (node (node (node (node (lf 286739) (lf 138551552704636) (lf 286739) (lf 286739)) (node (lf 59926403964941) (lf 9371900839435329765406) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804653068439) (lf 9298276015816687157320) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466033208) (lf 7674593206973476683784) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11342585993) (lf 109964249628744) (lf 11342585993) (lf 11342585993)) (node (lf 93696104730989123407855654) (lf 138552827773052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585320401457348688) (lf 140754333794312) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326211) (lf 7674728321559367811092) (lf 3326211) (lf 3326211))) (node (node (lf 9731956877) (lf 7084261372214724771856) (lf 9731956877) (lf 9731956877)) (node (lf 1581121) (lf 136350985551916) (lf 1581121) (lf 1581121)) (node (lf 1621353597059760200) (lf 1062934734277804054) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3178821) (lf 9003056050843736145988) (lf 3178821) (lf 3178821))) (node (node (lf 1288081172555022350) (lf 136349106503696) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1044949476249731208) (lf 9298167918430513791028) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727329300533) (lf 135248185573446) (lf 68727329300533) (lf 68727329300533)) (lf 3424633))) (node (node (node (lf 1409359877) (lf 900815587817930787) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971431) (lf 864785697729937452) (lf 131403384971431) (lf 131403384971431)) (node (lf 778315) (lf 123159530176596) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 1153035862943596552) (lf 2072701) (lf 2072701))) (node (node (lf 3020005387) (lf 1597516) (lf 3020005387) (lf 3020005387)) (node (lf 1405158271937331252) (lf 810742496027377708) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 942147) (lf 1071941932861472780) (lf 942147) (lf 942147)) (node (lf 3195157) (lf 936831191771381782) (lf 3195157) (lf 3195157))) (node (node (lf 12013723795) (lf 1144006673993547792) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115943860034904130) (lf 9371810776238875213870) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1117020815994978472) (lf 1071947981182058534) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211601) (lf 1062963868517204048) (lf 3211601) (lf 3211601))) (node (node (lf 12148121769) (lf 6641602572536254922782) (lf 12148121769) (lf 12148121769)) (node (lf 14027415695) (lf 116560447045686) (lf 14027415695) (lf 14027415695)) (node (lf 139104664461493) (lf 129752774836312) (lf 139104664461493) (lf 139104664461493)) (lf 107214463729699))) (node (node (node (lf 1006706695) (lf 1008913530995081268) (lf 1006706695) (lf 1006706695)) (node (lf 1369129474180087824) (lf 900818892795478068) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 9224371956932425629850) (lf 138555109113976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 8560172032700990390284) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 94567664820356) (lf 123159665205344) (lf 94567664820356) (lf 94567664820356)) (node (lf 1126004372394033306) (lf 7379562415175108132908) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7047258181) (lf 1071941932995690510) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 936856480001851448) (lf 3522847) (lf 3522847))) (node (node (lf 1237015) (lf 7379508356586416799760) (lf 1237015) (lf 1237015)) (node (lf 1468229558381068294) (lf 136351119769646) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 139104127590573) (lf 107762541969476) (lf 139104127590573) (lf 139104127590573)) (lf 3408225)) (node (node (lf 10847144912192639614982) (lf 8264952079822667284510) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513254010118275088) (lf 12885524544) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 140204444672243) (lf 140754334580840) (lf 140204444672243) (lf 140204444672243)) (lf 9664225296))) (node (node (node (lf 747680011046158471) (lf 1144021519950659638) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11363716799950966136882) (lf 109962437689416) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1826911) (lf 85221278531592) (lf 1826911) (lf 1826911)) (node (lf 141304224555201) (lf 882783596988366862) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11745222791) (lf 16643981379) (lf 11745222791) (lf 11745222791)) (node (lf 4228309039) (lf 11543347244) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 1062934734143586324) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 107758045675588) (lf 3424565) (lf 3424565))) (node (node (lf 118209782210711) (lf 900799095412162576) (lf 118209782210711) (lf 118209782210711)) (node (lf 48933166948361) (lf 9150449850652492824628) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990771) (lf 1130538759554515012) (lf 1990771) (lf 1990771)) (lf 3244397)) (node (node (lf 15637749927) (lf 105563719991326) (lf 15637749927) (lf 15637749927)) (node (lf 48933972254741) (lf 9298276011418640646208) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372063017957968363734) (lf 7674476113383164837896) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 117658347921438)))) (node (node (node (node (lf 1138821) (lf 94563100811308) (lf 1138821) (lf 1138821)) (node (lf 15906218155) (lf 1144031963700510750) (lf 15906218155) (lf 15906218155)) (node (lf 135254360342678) (lf 123159664394316) (lf 135254360342678) (lf 135254360342678)) (node (lf 141303956283625) (lf 882780298453483528) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7379454313395251101828) (lf 117661167542344) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015642742935) (lf 16644374648) (lf 105015642742935) (lf 105015642742935)) (node (lf 17248821471) (lf 747682759690207244) (lf 17248821471) (lf 17248821471)) (node (lf 3383707) (lf 9002947938064399990804) (lf 3383707) (lf 3383707))) (node (node (lf 9731940489) (lf 9150296708473952649232) (lf 9731940489) (lf 9731940489)) (node (lf 565315) (lf 9372062976718496792620) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 137999849816102) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293509) (lf 114355115524166) (lf 3293509) (lf 3293509))) (node (node (lf 8191210140077751713934) (lf 9372062961325334003728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772246155) (lf 7379562420672666271798) (lf 15772246155) (lf 15772246155)) (node (lf 136905641320661) (lf 17181925446) (lf 136905641320661) (lf 136905641320661)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 954858784151855150) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 1008900885806055468) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810635) (lf 9298276022413756923988) (lf 1810635) (lf 1810635)) (node (lf 141304224719085) (lf 9076861008551869251592) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5167521805) (lf 139646433067075) (lf 5167521805) (lf 5167521805)) (node (lf 1007679) (lf 9297969755648862617644) (lf 1007679) (lf 1007679)) (node (lf 1925349) (lf 698139315632504846) (lf 1925349) (lf 1925349)) (node (lf 3227927) (lf 140747555405846) (lf 3227927) (lf 3227927))) (node (node (lf 5704425491) (lf 7822194185559232315408) (lf 5704425491) (lf 5704425491)) (node (lf 97926681115943859833552900) (lf 9371846805035894243374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 107762541953080) (lf 16040960235) (lf 16040960235)) (node (lf 3424597) (lf 9003056057440805912656) (lf 3424597) (lf 3424597))) (node (node (lf 15369412777) (lf 8264916051025648255006) (lf 15369412777) (lf 15369412777)) (node (lf 16040845455) (lf 9298167919530025418806) (lf 16040845455) (lf 16040845455)) (node (lf 9298276040563618513076) (lf 138005084799064) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 92368640958480))) (node (node (node (lf 1543626759) (lf 1144013269854871604) (lf 1543626759) (lf 1543626759)) (node (lf 92487031301390908245950482) (lf 1135006073419169844) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389402717) (lf 1130480481410842632) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106334) (lf 8560226075896518934540) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 25840603766799) (lf 136353804124227) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389140541) (lf 105564659515436) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 747682760227078164) (lf 15906709733) (lf 15906709733)) (node (lf 3260711) (lf 17180442680) (lf 3260711) (lf 3260711))) (node (node (lf 1252030384766599174) (lf 9371756716550672252944) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 57729259987013) (lf 7379517383576880857140) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135037413930598572) (lf 1130517868833275972) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3514795)) (node (node (lf 100616656707719) (lf 9371756724247253647390) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 9150539929242110165056) (lf 1728595) (lf 1728595)) (node (lf 140204444672215) (lf 1130537662727225452) (lf 140204444672215) (lf 140204444672215)) (lf 1134986279256612880))) (node (node (node (lf 9740205138888510980100) (lf 954868679756505152) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16443154581) (lf 1135017068535447624) (lf 16443154581) (lf 16443154581)) (node (lf 15101321431) (lf 85221278679048) (lf 15101321431) (lf 15101321431)) (node (lf 9482770506747171569856) (lf 78071231725582) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 9346855575561) (lf 17046683683) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341871) (lf 116559775957036) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 1130537656821645332) (lf 7449927719) (lf 7449927719)) (node (lf 3277113) (lf 140750642266180) (lf 3277113) (lf 3277113))) (node (node (lf 1237129) (lf 9298059812248247402512) (lf 1237129) (lf 1237129)) (node (lf 57729796874249) (lf 963880283500249140) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443662547) (lf 138002668585030) (lf 16443662547) (lf 16443662547)) (lf 3285391)) (node (node (lf 1400875) (lf 109961766567966) (lf 1400875) (lf 1400875)) (node (lf 102762089264516544363790356) (lf 13422395464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372063017957162926262) (lf 6124958618387998687240) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1116979577060089886)))) (node (node (node (node (lf 1204359) (lf 11543085091) (lf 1204359) (lf 1204359)) (node (lf 3154468879) (lf 9371954882630858309662) (lf 3154468879) (lf 3154468879)) (node (lf 66526963769429) (lf 1117015860944044108) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754200477928) (lf 1153029265873731592) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5033287691) (lf 1117002671837872200) (lf 5033287691) (lf 5033287691)) (node (lf 1107989974220161190) (lf 1144050656069271672) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1153045214564942032) (lf 1130511268005314572) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260681) (lf 140747421188116) (lf 3260681) (lf 3260681))) (node (node (lf 936828446616682632) (lf 810740301567524880) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1614019) (lf 98967723868206) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 137999849930790) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227975) (lf 130849266401350) (lf 3227975) (lf 3227975))) (node (node (lf 1581201) (lf 864783498035593246) (lf 1581201) (lf 1581201)) (node (lf 59928820162629) (lf 9298023804341949300790) (lf 59928820162629) (lf 59928820162629)) (node (lf 134706483601589) (lf 1130531063778312272) (lf 134706483601589) (lf 134706483601589)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 13087653934) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 1144008874627416108) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1827019) (lf 1144037465016746080) (lf 1827019) (lf 1827019)) (node (lf 1153060609606975708) (lf 639588118806249484) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 81000834017446539126980612) (lf 1008922877850550356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564827) (lf 819749695282135084) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 137998239203342) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 7674728331454972461094) (lf 3391773) (lf 3391773))) (node (node (lf 10182981059645083369476) (lf 9371720687753653223440) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 954873085387358340) (lf 116559910174766) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040943787) (lf 138002668585016) (lf 16040943787) (lf 16040943787)) (node (lf 3277145) (lf 140753058463832) (lf 3277145) (lf 3277145))) (node (node (lf 98967590600836) (lf 9371720695450234617886) (lf 98967590600836) (lf 98967590600836)) (node (lf 1071978771065159822) (lf 7822320312737077985344) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298276040562678857908) (lf 17181925464) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 79169938022416))) (node (node (node (lf 4764917767) (lf 954863182198366262) (lf 4764917767) (lf 4764917767)) (node (lf 12282388627) (lf 1008906383364194358) (lf 12282388627) (lf 12282388627)) (node (lf 761941) (lf 698140414741495816) (lf 761941) (lf 761941)) (node (lf 141304359002361) (lf 1062926485121859596) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 96216999387275) (lf 139652339056707) (lf 96216999387275) (lf 96216999387275)) (node (lf 499757) (lf 900814488574951468) (lf 499757) (lf 499757)) (node (lf 16443613413) (lf 882790749048438804) (lf 16443613413) (lf 16443613413)) (node (lf 3326251) (lf 140751447654456) (lf 3326251) (lf 3326251))) (node (node (lf 12282224791) (lf 100065222246416) (lf 12282224791) (lf 12282224791)) (node (lf 44535120453641) (lf 100067638165556) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718443) (lf 1130531062973005892) (lf 17114718443) (lf 17114718443)) (lf 3228003)) (node (node (lf 127005875364007) (lf 963870386419056670) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916691) (lf 14362869824) (lf 14295916691) (lf 14295916691)) (node (lf 136905775308983) (lf 1108016360619688046) (lf 136905775308983) (lf 136905775308983)) (lf 878296495940796446))) (node (node (node (lf 9731907719) (lf 12885450816) (lf 9731907719) (lf 9731907719)) (node (lf 65424767508531) (lf 1376332) (lf 65424767508531) (lf 65424767508531)) (node (lf 17114587351) (lf 1062934733338279944) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 1153035863346249742) (lf 3162371) (lf 3162371))) (node (node (lf 44531361898505) (lf 1144050653250650179) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953575583) (lf 1008923975818674220) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 137998776074262) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 9002947964452679057476) (lf 3522875) (lf 3522875))) (node (node (lf 1269907) (lf 1116971880478769168) (lf 1269907) (lf 1269907)) (node (lf 114912455598217) (lf 9371846808334429126708) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224480056519836713138) (lf 138004279394374) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178869)) (node (node (lf 15772000427) (lf 117658347995166) (lf 15772000427) (lf 15772000427)) (node (lf 134704470204565) (lf 116561655005256) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440393785) (lf 7674485120582419595272) (lf 66528440393785) (lf 66528440393785)) (lf 1144021518340046878))))))
set_option maxRecDepth 524288 in
private def p31961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c388878b066a128c2e6503b80c242b2347c5df082d0d3627e806103520c6481d834d0d1d0d0e18f8342a17b0d2c85dc0dd0d521c7a85cc5010a4d42de222843f082142d6161823a9fe306a427e8281216a073a368cff10da142d636d834d8e021c941a646b38f261aca859c2850b9942c614081cea15f11142085083863e01141a044f9894a128c25084f9050a1c8c84185cca15b41b4831807d835201f2855c5310a9542a626d8526a14f048c0ab50a5898200a2851c319051613e48399063a0c61c8a850c41900f141a623e844e8e37401c834871aa13f13d42ae509d89ea0d2a84dc041018d42662818526a12f1b443c986990001425602a834aa127173c264509180aa41b2847c579059d4236241865ca1170a4c14c82cea11312847f750878d464216380878ca1071d2c3c550818d3601d283fcff900e941be02a906f00e940260d4805300fb13ec804407b8a6e154a000c07b000201f283ec31700620cd282ad0550aa141ee2ba86370b6941e635f86caa0ef080c1674ff99ff21c4283ac03120a541ce0d484fd039d40060d48281200201ea838c221039941be35187010e4a401a836c31909f1143628686daa0730a04304826d0dea40e2835d05100f141a63c990678d3201e2832cf950e39418e3a586d8a0c31414328901720bf130c2b6505d8a22416e1a590599fca1d8a82bc2230399415626185b4a0a70c5c26a83ed0669414635187010e4a0d2a827c07b08331a8c380872506930c641a44417882e10f420c504d809205ea825c3db082941262ba84e50991411e1f78334a08341040ab475b863e1d6a822c03100f1410e02090128ed30a2c81c450d8e021da428650418d721c8227cc4f9069940fe8118055207b1d9c03c82a58e961a82151c2a305760a9281dc0570136004a81cc1a9206540de0d48283039e3fcc28946d58daa1aa63c386a8a06b06a40e68fff00f140ce278805d039d40c60d481230502073c0ab902f8dae1ae63bb86b8a05b189423882f90c9640ae7a981909f3b11f420845bf86163e722dcc37d09b614922acc5bf097216e22aac559096e1552814c3c10772029c079502389de14421fdc3fb089d3b76181829c9db73b7476d90231e59409e25a9025896e15b276dcedd1db5408e3058f36a0431c043b44edd9dba3cc43048ed89dbb18343038edca03f15d480b45f7814203ca064c0a1019117ce2f984bf0bed407628481eaa0370bf47cf50198f5a1bfe15c870d0dfd1bce3c886f2a02f141432885f0a02b17c42f7829b0825404e05080c6a0230604063500f87ba15fa806c1fd0051402e328856c9fdf01547f750098506073a803c4fd06970c641a547838eee1e0a802c259059d400e28384c8a003073c7ffc70b0d313ff623c83ba9ff7018c7ef4ff98f2a1a6a372c7870dc93fde2878ff5839a3fce38587629fe31e4c3704fef86320d2c7f6c0770e361e4c34c4feb83f608ea39bc7910e6d3fa62b580f307753f9e27f85268f1f0b5418846918d221e3a199c31706650d1e18c83469fcb1e4c38d4a5b8506296a318c62305ba18c22bbc62b0aed3f8e18b84cf06d20cca2bbc577089d3f86267836d0a211bd615886d10f261bd27efc1fb014a03ca7eec5b10c7d3f6e0b08481032d033e243830d0cb5032e0658017019d3f66314847f0bd619627ebc5ad0b361322215c2e10a9218d21d5c7550eae1c221d4c3a908560eaa7eac453083a122a7e9c62708d6168c3214fd18602196a7e7c48d07e206127e6c3930c5a120c2af865b057a1502320c6270c7e19042ba84df09911a16024833e8d07004c34286829f97123c3268fc98f461d327e3c30b0cb93f1626d833c9f8713740f785289f8313b42894fbf8bd619ea7dec489034d08b6052822d01e53eee13082ce9f7316ac30e473f84b20a7a345c68b0e7e109232ec6290cb91bde3bb86f6868b0c7c1a24fb7863e012c0144f8b800e00047c546af8f2a1aba3b9c7930ee533466688ccf089d3ed6274804b06811c5e3a587169f1704fc7c584249f6704ac16740a9830202a27d8c7770e7d3ebe0d880289f4b07a4281838a8d933e943644fad8ab6090234bc6c90d2e3eae3a6848e9f5318a40f585070a1219727d3c50903d13e963d2874c9f47050c0a480289f4303c47cfc1fb04813e7631484830ad6196a7cdc7130d4b1e1c3524f99983a198461246b18eee1ac23b7c7870edd3e2e7c586ae9f2f189c3204f958f2a1c427c9c6bf0e9d3e463cc874e9f1f148c1c74f8d884a1c447c5c7950e793e2637787910d813e1e291861e9f0b1c443ca87649f070bb417b8b2a9f03162416e86329eff1bbc3c8879c9efb07ec11e452f8a021492296c52d096a14ba7bdc2cf04a609ba7bcc6930f3d3dde05585431edd3dd628285f09ee71e8c3cb4f718f323dae16d8f6a9edf07ec10d4f6d92e609345714f5b8c463d6a7b5c62308ca16243194f699eba0c427b3c7050d7f1e6c35f4f6586420c8c22747bd8f7a00a27b1c2591ec307ec1674f5f88ca06127aec7990e093d6e23286328eb713941a1470b8f261b4234ac6950e151a06340875b09653d661ed84048f331e6c3cc4f578e063d563d286c89ea71eac366c7570d991e8e3d287a29ea302ac10d46c58f461e9438146938d261b12249c45905aa0612248c47305d60642214c493085212427a7c5410592113a7a6c3930771) (ReplayFast.packedGroup 6 0x3d1402e84f121620a0430686d70e161ae43b18fe11e263edc0908156869b0d3474283fd0f6e07b488e47b780c61ed601e809687fb3d0475c834d1d0a018c04a83fd082e24a21fec351020e3cec892838302f23ca47898f451d42017c01a84ef20ca0ff21a6c7bb1d723d040bc8ea1024600cc7738087012a02341a880f90136015c6ed8dd90f6a3d148968f29069a3b2a3dac60d0f6e43743da867ea1bb0d4486e512d8a061374895c1e903ce07147b181c2a25313a40e247bb8f76447a893c2bd04351eee0198eb9024603e404d8057007a1eec04b8067223b3ca488e8eca8f773b9c75c81ed03e63b2c1518f45050213c43dd5125807e0dfc04b512389d2070a890c7310d171a2c39041bf807a06fa88fc1791d41447627e817702f23b9c75c90311d41446e02990daa23313f403082231f0108de11b850703d53d3e11b8f4e8e63017c1a544a38c0a128a2e6c57120a617343988714a1e31d34246475d80b60d243e4871f1fe21aa43ae90f08e5f00d41d0872ea0f71234375874e8e5f0f3c397872d1f2a3f9483d50bb80b6427411390baa22f14240f3500f84c2403a88ac22f059d444e10184c8a223110c22683baa0bb13bc267905ca21f12f42a8510d890a065a7cdc4d3013600d410980bf1f360cca885c4ff09ae149a884c4d90a02184c293510780ba42c2882c4670805440e7f29006a203133430485109fc700d47f150ff89aa0cd287ec1cf20c60d2a87dc485060a065a343c68701b91b5611086d4a1f3183428a50598696416428a50f78146031a87ac6af0d6943ce0f88067012d430e2808613218543c628381e90052097c09850ef89420cca343c6a90d0d4196832834aa1cf13f481850dd8ec6145628a84a10a251d6e1ff875a8f23180c3c850d789fe14a2856c4db0681428e24381968f7706a43dd81cf0d1a1b6283dd0ad0665412626b8528a07f016486b503789e2073281ac4cf0a1d4056803906320e53f8e1d08fe29fef18842ba861e9f033e048034ff589c20d027f8c43d088a0eea36ac0dd0daa07327eec05b1f9f401c27e82211f031c9436d81cc9e9f141c0f3479b88661e6a358c6b100251e963068f848f3710dc1dd479588b23f3a3c9c50920291e4627890368f13014c81a478786ca40fa3bec4f11fed1dde2788ff48deb014c37a44f980be13e23b6c0611fe11d863168f4e8ebf0d8486e4757809e435a388c2830e211d56029876c8e97014c8384749863e41223a3c06121451cf6030873c8857188c21547458c4e3f72197c317065d0cc618b8330866f0c5c19b41cd83520732324c6250c91193e312864e8c97189432546478c4a191a3a1c6231f0118ce3118632869f0c641a746358c4618d2326c6250c991d061b690e68e1b184483d46cf8e1a1b3a363c70d0d8d1bb63ab86ec8e031d5c3aa46dd8e021b72344c7010d111a8e38086a28d1b1d2c34647338e961d02391c74b0e451cae3be872a8e4f1df439346ab8efa1aaa377c7910ddd1bae3cd86ea8dd31e6c37446fb8f4a1bea378c7a50de11cc63bb87888e531e1c39846df8f2a1b7a1c8c793072119fe3c9867e89671d8425946fd8ebe12ca218c74908611bee3a184308ddb1d1c21846eb8e8a10c21ecc73307b10e46394839085731bf415c46e98df60ae212bc6eb04ad1b7e37482568dbb1bb412b41f98dba07e2344c6df03f1004e34480128d0f1a1c009467f8cfe004a346c68d0025427602d909ca0e70184839509186c64242807c62b201d401e03090069fb705f47ed4685863e1a127e8c6291fa13f1618f8fc49f87140c7e1422d80d608b2098c17f026115fe315857e8caf18a432b46598c52196232dc6290cb50cfe18f833e8a8318b42a0463f8c4e18fa31ec6270c79065e0be81968c87189c3214f5b85c63d6a1a0c31f06810cf618f833c853701b414d50cd890643327ecc3071fb1033e31480ce9f6b0c7c7da50ed85860af414f50eb87b610427c2c36d1f0940ce1ca844ea05f01740d490a7205e40ca1fec36d07f943a604d80dca1cf00dc1fe50e58a6e1542871c4e121053d8e1818f628db71c0436d4ff583523f041118ff49fef06a41118ff6a10b14dc7a64fa788fe3f1a7c2c0371fc23e141fe46bba10a1aea14dc29b1f4d411e82d850e8e6b1e6c39a43fd862e133c823412d825a113a1fdc3fd07f50cd618b8334839f06a40e750b1835213c485850e181ee01da86fc06d0536407283dc4df20f5437626686072045436e0178078a1b303ac01450578352415a86bc4f120e1435626784ed0a1d434e277905aa1a314e422750218d46408428750cfa0421a8a866c56b1f8d432e265850e8d4301cc10986a104a21d2c37350c981fa01ca818c05d2061431e0b382a28017002c06e471180a613ec2ff87109f9711c47e5400f89e6003a3b6c26d0bfe1bd21e0c7950ed90ef61de843f07811bd614186f500f942ae06e86a78f261a9a3bac7870ee91e1610984d3074a42aa3bdc55d0db61c043bd475d8132037237cc7a50df20ae2007c5310b9a1e143c687950e021d7435d84b3001e055a0e5c1a901fa08840008fff039541c60d49070a18b11e424f50c38aea17ba860c4d700f542fe13683f3027d42b6250834a9fe30c647f8473d850241ca251c31709451c4603e85710b9a421436d440b8bbe0a8a203c407086a102a251c3ef006e109439e87410f2a)) (q (ReplayFast.packedGroup 6 0x86a79dcf7f04e13ca622e85870c653c4e2c38f5a9d973dcc3194189817a0622751c2fd0481116e17983a98b8a192a0c4c32703123a8c1d442d99d460e9a0c4c2d908b602f409e81889d471cac3614ea1880239960248ff49c6f137c2db84c30aa138360a785c1054138260e8823a9c0f13740e04ddb9bb63824030805f1c0d38266ed8e0d00ba38226edc05100a60154751471b80a60d8c38d43fb87de00dc7c68334876f1374094c03d0385048626c909c81ff013c8644003a1fe399407f8003024238dc6ed8dd9076e0ed4094802b006200bc7898ea109ba0fec1a141298252000c07f8f29024238dc1d98f3b06be43f489d4129800603fc79481211c6e0ecc79d835f1cca04a434c8fe5200e3b2a87fd0fd06a23ca420c90fea277042403b50ff9cca43fc1be8f3b06a2048471b8109000144be27e81cca1ff048471b8f1300623994094835101fe000c1d98f3b1e5204247f784fd1d9707bc76550fd824243f471b4e65824238dc73290fd80aa3ca2732ce651e513d1609582649ccb048471b8f45005600c4789802f1d4200b4732812901fe04840fa806b01420c7c01481431e913d160908e371e8a0d94277905121f908de0358236a1fb048403c8e36a13b13fc30b85269e9f11ec32c41298006048471b812906a23ca41b28f451e8313fc773c4dd0a5104a679481211c6e04a4750802f000603fc7428ecb00a61c6a75cc3f321fd04a60018ee7024238dc07f8e851d96014c75c81291e9e1a647a08078a0e309ec87e4f4f800603fc742912e9e8300c40168f131cca02847db4ee781fe01a479481211c6e3d047a283651d73000c07f8e851d963ae43b68ee69e83000c07f8e851d963ca40348eb9002a13740e282671dce1cf414086d70dee0ac42fd8fe69d0b01ac7a741cb89e218347f040ff9dce03fc0908e371d0a013c84e8ecb1e823ae414081ca9e8305cc83840ff81fe44ec78940ff81fe3d027a5c6a3000103fe8aa8e651d0a048471b91531e8a44d479d80ff227a3d2a8a9c1211c6e3a141bc80fd1e973d2c84e8ecb024238dc74286990e16454c3ab8f44a2a71a647f291551cca427476591351e7644f48a951578d4601d28aacf41024238dc7948363213a3b2c27e8e85009e4144289434d805e0dbc1a65153a00e3ca2838cea1024238dc84e8ecb005e3a1402780fd00e61a64385907109fa3ca28a8c4e90679427684e8f45024238dc74280fd009e3f0c1a8800108323ca28a7c1ef038944ee090913b1c6d42b62bc8264a13b3a1484e90aca293079c7b181e8a15b048471b80fd00020a94856512d808e139c13b81c4a1c303f48964f4b8242000471b4f4989d2012c1a247bb854a1d9c28a453f8e0a0c42103c53f040d144e016804f21c1000e7a08f4b054a1d9c8a48f4900063d1427687bb0a253d2e8a48f4b1cca048471b914d820600028a5d02100ed4276090909d1c6d45260908e37000642747a24f4b80063d140908e371e9642761bc8f409e973d2c79450478ece0a940004f4b9e92000c7a284ed024238dc02a904701ea0d2c7f7872300561d9c7a55047824238dc02a8f4900063d14276909d008a3c4c2679046a13b048471b80551e92404c742909d0e4a1c8c351876700f23d2e0018f45024238dc018802f1e263a84274834507fe3d043af8f4aa0cb13b48234003824238dc00181091e76040c73291351e2600c479490651e9213d48a2c05520d544d626d837d2105000e0908e371e52000c1b18f4080073d24794800322323b2a001d1351e26000c6ed8dd900d6012c855475b80921d6a89acf491e5213d40908e37225b00c47f750ab83de44b282bc4f720ad000e74281211c6e03f47a491350056000c0188f1309ba42ac34c800106a20d02855c1211c6e03f4113804f215544d689a8e65024238dc07e8f49009e451434c8fe51e52419484e514789b2185c2925135824238dc07e8f49044e013c016809b226a451609080731c6d450e1ac834aa283052c13c513f84b20a82881d1030d3141960908e3720ca0d640228f12a27b048471b83751e8144ee1b78f40a2730e841e751378e460d2a89ad0ab0d3103de01680f7226941960908e3706a20d648325135809e3fb484e513386ba143a898c059224944be8818eca839f017414081cea24b026c07c86d4a0bb0d5c02f905ca23f139c0e2511d84b20c0c15050dd88661052858c14b1eb11cbe0ae81308db707cc01e80672259048636d8f29024203d47a08111023a045c7428f3b1cca016c1ad872f1f6a3c4a7f9d0711fe63f8236dc1210db63ca485881210126020c1a8803d1bb637641e28385225a3b2c7ee81111d0942c61a883811e8a13bc8588e8500b60d2c39190ad8ece42b2858c111024142b67a087bb0a291d761ed90688db7047479d434d87de0cd2090c1771e523ae40908e85069a399401c8f41082e1b6c3ae8ecb00ce24a60f680968ebb015c01c822109fa1d747a2892906960d54832d0ad1e251d7627e83611f011b6e1a88eb91d0a015c36d8f4509de0d2c38e8f950eba3cec1bf8f130e82447a3ddc60d1dcd1d76742810113151b6e1a88eb91d0a015c1c18f3b02020d2439283bd0db613fc3dd8ecb03e2019c1de81e702f208743ae49298e4a1b6c3ddc73d1dcd04860908417151504867a0834d024239921fec4ff0a49048675c80a100c607b40f98ee71d96) (ReplayFast.packedGroup 6 0x325c371c1ef1d09143e08483b3194903fe19b80590056040c28786e301fe1dac3b983b319911dce02a84cb06ca13bc8a5476b8ed61dcc0258d5c8ee7040c1ac83c08ed7132c1b284ef2042144a07fc02b1afa1dac34d83b301fe330a3b5c4cb02fe06047ca8fb71a9e0e941b883328dcf0a9437346e586ee35f2371c21300b20b2410d8aef0096476a350c6a11aea0dd46bc46a186be0d8c6cc450f866e040c109805900560b2410d817f087611240c086a10dc63edc02384dd036a1dac28783a51a6e346402980730d321c2c03e8d6b0aea184c20185ba8a1f13fc21d8aaf0ee63e5c8a383510a1e335c66f80530dc9143e21d84490a1d1dce557843b0892143c55782bf058a337c66d877315e216dc1548575053e2afa3b9c52315be0dbc673476b8876112432184090ed62abc5798ae90b2204f467a476b874a34dc6b38cdf04da2ad2372c4d320fe0cca371c2130592086c51c46a184260cdc02c82c9043605fc162818103de3edc02384dd1c0e09e4519909d074a35c21e0c3a51f350cde19b805907821a7410e86a10a6200f462a87850ed61dcc84f8c6e8d4300f4641469d809600f463443c1866e087402c817f03023edc1e08103195e1b8c2988ca109ea01542ae834b0e461de21e0c047030205fc7db821d00560f0434e86a10dc732741ac8ca08d3b06040bf8fb70d3a01da1e0c18102fe3edc1e0469d8d361a747ca86e504a2084c1a6cc9d1926134c1a68ca6878301546508d850426094437183c10f0a353a40cc47323611dee226844307851dc608a80f2822706040be81128e2f089c07c8250866f0164164821b02fe10ec22481811f6e011c19b8d65195e33cc1d28213146606d4557850f827a100c5744337830205fc7db8059007a0b2410d8531066e1c5c64e8c5509a6143c64b81e70a063284654835900aa419238bc21314710cde023803d030205fc7db802b036a1dec109833718d2040c38b8d19044613dc02982510da2073238bc18102fe3edc0f78d5d09da1c5c86590cf22991c5e1bc8d58866f084c1d284d30f0a2a8c557877104461c5c1998337027a335c62d81ef06e233aa3bdc531007a06040bf8fb7193a3154269850f192e07bc65484ed23a5143e11184f700a61dec0e640598592086c0bf82bf030201647db91e1005220646e882130a1e32bc64b823d044620fa6e8c2c9057e32b46e88d611b0244dc11e8d2b044602f441a513789ea00d40f681ef18fe370408183591f9f015403b8cd1a19e40d240cc2c9043605fc0c091e49027204c11382211a5d204e22684430876112465d822319a10166164821b02fe0afc0c091d7226e478c11d8fb723c2204c64b8c91193a328402c8fcf06ae0d6465481f318a9204e109881310320e9468c8221198147964108028a3c305fc0c091e0a3c744dc1d9817f03023edc01491db115d47860e191df897600a28eec2eb062120660bf8181103200a28edd1db07460e7c64e51db994a0e946aa513782fe060401482c90436475c6568d2b1b0213f418f8d61006a12ec0e191371b8207cc63f810306b23fba89bcd2b1b02018427e831f1ac20d5c26791d9226e018427e818102fa1b643b3903f039a44cc666821d1b42044e08980f2a3b3142c0fa51d782fe0604014831f0976143c6568d611b0200d40e181ed03de31fc6e0810323ab0dc481ec4ef1fdd143e25d831f0a1e084c410450f993a328426981c303da07bc62a8ca900620dc402a84ef207a143a409c17f0302204c01451d3830205fc7db8c9d005600f462a83710a1e1d9c15291d180f20154650474588d61d12345c68b20d9473e05e8186a39b07440fa51cb829605ea4bac41d083e25d28e4c983083e263a8e3c3230825471627084df08011c1e379870682db18b429e844e82d305a40b68028a38711c431284590dd547061ed8402a37f080412051bd8b3a16bc26451bb88e20ea47e4848ca37311648d443a985e60ea28dbc45923523e4c24651b588b246a48d9cf93091d10fe222843f082946c60c991af8d9212328d6c7a31eaa0be48c481930ab603441e151ab87b611f47ce84130b82053c81651a985be02d40c351a788e211cc4fa42ff85fe0c3433d51a589ce071a8d1c47d078546862b5823ea33f0c2c121c5d708fe196211fc243057a08fa8cec47d02ba10528c5c5d721992e9e0e882a296f717ac8c54b57974e2dec1558b56974f0ab41538ba6a33707448ccd0ed0479465e23d8665232b0c2c32d51938b12162c60051918a1207928c7c4570e8546361f1813083c701ac0f1518b82ce0a828c4c2f908ea19328c3c47f1fa146161ca80a8a27704cc89d505f897e417a80cc6250b8a095480c864a9f5b03447d651838bb219621d4c471075110ae230842a9e77164479d518183a600a28bfc66b22fb169431f517b872a0384054517983ba3b728bbc5811eb545d6176864aa2e71e84789517185ba1644319516b818645aa8b6c1fb01ce15ac8b6516f83f645b61858240a2d70304014516984b209e222dc47508b5459e335916588d218fa8b1c14b080945860e4828e9e770b7479d8632a2bf13941a0515d8a0e07928adc7a30c9945661ef81308e731b1c39c51558436454e27181c4a27b0f6c209513b8b0209e287fc06b005143f60b2841696eb161c2c48b7489171e7c380848aa1930be43258f5303253dfe0558f738a86))) (q (q (ReplayFast.packedGroup 6 0x60426b802b1f6e03dc62a8c8318d2062463781e7036207bc0148c61047a088c2768a33106216e462c41e7990613d40c0817f1f6e31a401a82c9057e14a42938351146631dc62c85b9047a07a413d81e70f5e32220f3c5270bf614a41a885cd190a44b463284a318b50626641818102fe3edc16482bf0a0614041e08c61047a011c1118c5b18d2110c21d844918ee104420183ef167903de07b805b0ef503de0c0817f1f6e0cd407b40ff805a00c464e40f7830205fc164802b1f6e082402c84d700b60afc162817d022a03cc10e823d0a063f0c0f783d10a4e3e940d385fb061e0c5430a82a102e603dc081914d0dce093a07bcc9d1942329c65a8c9300aa0fbc345407b928e25b4027c247127100ae02c85550876013c31f818102fe135c2a984c5005200ac25e80ff0eae016c1e2854305920afc224850f008e01ec0da823d081203dc292866d09ee204c5998aa7163e2cec0c48b3e81ef0d442dc8ae900021a6c7ca80f7193a079c65840f78d3a079c6b28d4f01ee330234ecd891bba03dc66941e79d7241d4673404f80b2155415f817d0c6e013c0f38115062a1a722dcc18102fa0f4c07941e78592016c15f824100b2135c2a984bd0b72079c4098a448b73013c02d82bf088601642aa86370cb606040bf84d70aa6131401484c301fe10ec29185b92186011c0da91c10b7516e615f80590aaa06040bf84d70aa613140148443058a11240be84110a1e0a7c0b884fb808e05ea027c0590aaa18dc0c0817f09ae154c2628029005612f429286130a1e013a27bc335022a3db45e1404f80b203fc3ab805b05920afc0c0817d047a1dc457484f71bbe34bc66784fb009d13de5748d3509ee3354027c04f0e9616e436c809b054a329c64e836f00ed16e602786d481ff135c21d844906fa399419e85530aaa12f407f85b88eaf016c02c85551906135c16482bf0a1e08f426b850f18c2088c646863718ca31a421d8449190a01ec3ab8047036a316c20483f304da2c6a3abc17f030220fc014407b858a381c03d91e08a1f0b1428181ef0a4e381c8f085a500f7011c13c405b80b2016c271807a80b7070402d87571952143c0818d7d005a01543e4c41900ed1d5e27f805b00b214dc2718443057e10ec3ab8af10f92196455785510c7e16542d284c90036453a3e4c4490886104427f805909c614dc16286170afe13246688aaf07663f0c57483d30f91334602c84e30a6e197c2a84af18892110c20884ff030205fc7db84e30a6e0afc21d82c502fa149c0f781b1035e0a7c0b88551155e196431b8401029a05ea557c2c9057e15b41d9823a8eaf13fc02d805909c606040bf87570a4e14940d8802907660f4c57487d08eaf016429b84e308761854309863f0aa1016e0e080590a6e138c287818102fe3edc62a8c6918f613fc6378c770eae00a426480470362316c29383ef0bf6016c63080610f5e31dc637868b1911016e2fd8c7718de07a474285d318b2322402d868a8eaf13fc271875718c207bc29387850f5f18546464785888611243bc47578eae31ba3bcc41111a91d5e27e8c65207632243c28c8c8a1f06040bf8fb7066a31bc63484ed86aa31da19ac33506b20dbc6bc43359a9e0d8c6ac41c183820cd41bc83651af10cd60e08c6f06c231da0e0c1c1155e1de4276818102fe3edc8a682a50ece36cc86a8d5883832abc0e084ed020600b40c0817f1f6e016427185370a1e353c18b84cf0766330c04d804f0a261a6c34c8f950e161a9c19a875701ba0f9468e821d0aa6141c0f381b1035e00a40a68ce3026e04f43d786828a1f2abc276810315e113b60c0817f1f6e3274276850f195d13b60c0817f1f6e327427690d50ec632847f290948a1f00c4650903d0a1e2ba20e0c779194e2abc0168af302fe06047db81c1207a353a0e0c02d038235d42778fce838307047f14af38212040c6524af1805a40f2574c0fd02063242557c77918ed2a8e226844307711df6030877c9467026c07c90ba8f0b14dc2828651076615b462c821d013603e402d90bc8ef305fc0c087790f0a1eee7db8c688f0b1e1451987bb193928ce0bf81811f6d1eee3dd914c8f0b05fc0c0860d1f6e34da3bcc7790c1a319402c87790c1a1e1430086070d363e5466884ef0062133c19a870d87ca1c323c2c0311932040c03b80551a751de6267817f0f0a14447c287650ece3e54152877918aa316c01a833520a60f9464280470f7b09dc0a6478589de14543b382a518de1de6018914d23a11dce29b90028e1b36346c9870d1b111dae08e87bc8d3b0f440d343c182fe060485241c18e321a8c8a640ff8b46101202cc05901fe070401e8c7e869b24d405b8ade866f0d546d741c181fe0b2410d805900963584656802b020607046e091d51b0107066b0834d09ba0cdc34c869f1fca1bdc6c090071a5607bc28181c103d2099c6a2827b056217ec293434d86b2360219bc3371b5d01ce0288072866f45341b18d8081ff016401e805901fe0d3419b83a50d390cde07f80590592086c1a6833718de31dc109869d06aa2b7a19bc35100b20cdc07f834d0ed60ecc62c80f907821a723b5c2130592086c63a83a315dd0d3601e8c5481ff03fc65080ff066e01643b58c91069a0d8c653434d805603f402a80770d363e540bf81811f6e011c1a6476b8056143c3b98ca9076632941af8fef09fa) (ReplayFast.packedGroup 6 0x1a6c6e08337020a36846d7838318fe0d443878d611baa41d438a8fb107da3514212c60b08491a6e3878d61066e05fc221843b0892060434d8c7f1b5e1d5c6ea840107da1dac04381750052471c45e476b9b5e1d5c6ea86070e1e35846c084ef1f0a33ba3abc3370d3631fc6d7870f1ac2133c1a88d450c1a1d5c1fd8cee8eaf0254896469b9b0213bc02a870f1ac200c419b835120ce0154387869b1ac11c3e0828da10eae32b408d870e8eaf04146d0833706fe31fc0168d8100aa0df46e084ef06a241aa38fc3ff0f790cde19b8d610e3e00542748340866f1d5c6c0833709de3f0c6e043378e3e1d5c6c0806b199a0cdc03390e118fd1d5e3ab8c7f006234ac63f8d810e3636ba3abcd2b066e1c7c1648443057e11240318065199a08ec209822116610cde19b8d808e3f01640828da102361b9a387c04520211b9e0c08043018d1a6e7f29142820b0f142268443077604146568043021e4042082c0ab0e1e333438f86e718fe04143878ccd078a02ac02c8053039201a434d471f9a5601ac01546e78e1e333405586e68e1f03441e291108e1b11d40c946e780c60162372c35f0dc91b8e6c28d2f0e3636ca36ac46505c618d2368cf5706211ac618781a68d3b000486790ca8d3734ac6878d811a8a368427e835f200117361118b28869300ac1a48c5900d200d42218449082603944c54349869231ba2dcc29d0502290227cc6b1027d0d2663b80d1089a110c1dd802b0b72318403684430892104c62a82c90b9a08741138c830d3600ac34e834903de31ea1a4c53700da317c026802106c213bc1a487230ece1d7c64284e3200631942ba860d191213e4288469d8a0e14dc2b6806d18be013401082c50892457413d869d06921c8435c90a718b6138c89690030bc615fa34ec35106c21b422e6c02b0b72318403684430892104c62a809b006a01342e681d303c21a7406e86a90e3e0d3c1a484ef06a21b468248c7a8d3b3154164869b843631fc1098b008b9b00ac03684430892104c01a89450b9a31ec1b083d3166117362218449005601b42098035128a0f4c7e145b9805613f462a809b006a013436a44a38bae104201ac035094603e407e8c54894700d401584a318aa324403580691942325c64a8c99194e13de1b1876c894700d408184a318b113b627e834e894700ac0358069088611242098103006a317c63082bf058a319414e8281016e2ea201ac02b00ca019c0318035094605e427680f9197a32ec8738cb689db326464b90e71925128e65080f9198500d664a80f9197100ae0158035012a13da01ac02b006a022c27b41138946044c1ab836d1af1128e6a78d5d06c23562089c4ed1af900d60bf818123be00ac27b81f3030205fc01484c500b2154c2dc818102fe00a402c802b006a143c27b844d0592110c15f820903da17340898d4f1a3213bc03084a30a1e34641d99125198117366938d7d09fa01842e683b3224a33222e6c44d0592110c15f84a282270b2415f85cd047a044c409883106ae34746618d85207e1b4438b45cd876617341ab8d1d198613c489845cd82fe060444780b70ed516e602c802b006a143c27b8c9d194207b40f98c9719523264278806106ae133c3be8caf0766329c648860d1fe5143e270803f06fe0d0227bc02b007a05fc0c0880d005113b61aa8daa894708f408983c2806b00d455184a31d0a4442251c02b03da00d21e0ccc90442349a198c65f0c7d07064b780bd126900d62268443077600d40c0817f1f6e00ac01e802903820cc464e8c9706a6044427e8061030205f4079821d1f010cc60c0817f007a00a4083824f82221f420e0c02b1942353c08383a10f82044468e82c9057e08ec6618221106900d66ba8d21194a00ac0c0817d006a03d407c8cc701e6087427e806102fe06047db803d1aaa073436c8723200e0d441ab809703e6367201ac035005611342218111077500d6015817f030200f43e88028805700ac01a8c751aea0f0457981c1049e113422183b907760cc483786e31a410cc601580350d4231d201ac1c10056093c226817f0886060401a833115e60f041dc83bb1f6e0cd437184a30742353c8378d18894732848378c96878305fc0c08fb701fd0cc601a817f030231541d087ba806b01640e0802b049e135c226817f088606041988c5518de3edc634803506a62a8c29b85510776323431b8c8509aa0ccc3878fe5200e1b8c630433180561a840158af30662328402a817f03023edc07f8c9d00ee1a6c7ca908906650cc6016802b15e601640e0824f02fe06047db84a31a9e0f040f78d1d1a76014c03b869b0d323e543858333066201f426a870c878306040bf8fb70781128e015802d15e601547f6802b15e607041278055030205fc7db802d09da128c803834b21de3462251c18102fe3edc25144ed80aa41fa251c3871f850f061c38a6e849f05fc0c08ca918f636746be802d15e60d7c18c8055049e0f047db83891aba223444780af0052011c67590811f2a1a0c09b8330878332a463d8d9d1afa2bcc127805506be00b40bf81811f6e0e246ae8adf111e00a402381bb19d62dcc09e80751ff20cc2127c17f03020e847db8d5c83cf16542bf418988ea432207bc16702f5016e03b8fff20ad00ae0e0802b18f632a4081802d00b637146be84f51b560d8c7f7402b80b60164164817f057e)) (q (ReplayFast.packedGroup 6 0x101a657c6bf084932b60a58406995311948d44ca78992174c0ef829e8ba7174c2ee84c8994b11f41df4ca186a6434a64ec6251f950ac61ab82b080a7014c03c4c9989de44ca64bc4e50679013e125804e992b01548a14b7b860e2dea649c3e3233932461bc911a87b30c741ec4257835a095a36ec1ad0db91b7e0d686de83f306ac0fc468983561a221c8c31b0721323616f8c7a98b711d462d477185c61dc22eac4830ba91ebe28287ae99130184897445d88ba45c2642c36f20e92bc601b8eb884eb121457841c789c6071a095c2750255320e0259122876f07cc1db4c7f85f23d543d1847518b606442e0814f082931ee23191ce98eb118c1888f67239d319624e83d498c311d43cb8f550f46064c62fc2272311316e17c864a98b30b8c23286bf0f32061489d8f5a98ab052c2d882789753074476e4b3d88f60c1c32c4b1b88be46a2579c4751eaa1e8c0c882850c951096231842495e30c24078819695d311c42464aaf8b561012551c25b0ef928ce8c5896f8cfa16fa48ec16f21f50a1e3d18649050e1be227cc09b006613e2447c48d111b3f24325483586063822418c487061a1962409c433087a16ac8b147c18756123a3dec15f060a0a723ddc5a50c791df611e8241014243fa3bdc2d71e511dc623281868bab15942ea86568ed7061c3b4c6c70f4218d238cc5d70c351c3e035901c8d43116424745138abe1322226c6970325109605b8186878317548494349849625ca19bc30d2145071e0218219038d0ac601884ef20d5043e0879042825704ac85641e582fe060438c411389be415203bc5a30c7d016e0348170809b01340899110809b013402d80770691044e089804d00b61b9c1a44113809a016c0878348820b04146bc8d7506ce353a082c1051ab20d6c6aa410586aa0d4c6cc405b866e041402d90110055016e04381e5005600d415f80670592018c11d82b100b6000c1e08113010a248a089c1130a1e1c3c1ae83731af10ac6042891c80b7079401580031026016a0f2c105202103fe0bb8414819b01843b440778dce013408d834880b71134221806307850136001877b009a016c19a87bb0d410136001805b0ef6109406680ff0a2600ac01a804d00ee1a6438581e500d6347482b83b31b09079607f800300b61dec2128513019a00d4015804d00ee1a7c37b86990e16135c3b88d8520ae347428181ef229e0794293826704f617ec1588d3a884b10943bd87c0884b03fc0158035009a0084001805b09ae328401680770d321c2c888806b1a3a415c6c2853709fe1544264876b0f7903fe3be883101fe3d24418877d005a00bc64980ff194e00d464c80010d3e3ec41f283ff084a32c2418c00300b61dec3be80cd0f83113422187c1202103360c087bb019a03fa3bec77b0efa4044226844302361f023e4c02109911dae29b843b0ed61944320477d80aa00d43e447718056135c27f80210a6e132416482bf0ee208ec3be47718056135c27f80210a6e1324162844903de442c3b8857f0b32453a3b8c4d709fe008429b843b0c2a1dc2409c02109ae0b2415f853709fe13242948525102615b43de83b303a608ea409c443057e0b1422485cf0cb2451c2bf47bd889a110c3de856c8f83043c1dd47bd81de0eea3ddc37d1fe91dee00a804300551da627e8f808e33010c01446e59e961c6202dc6e500b51d2e82d91008dcb010c28946e3a08e4352289c0030302033610c80cc80b700ac01a804d0a2601ac03486e50ef6016c3718c971a3a33ec01684ef00ee1a643a3cfe50e611b8e015851300d61b943bd805b00d2013401a84f10dc600b464a900119311b8e015804d006a01dc34c870b206e088c015806b0dc5016e015804d006a32a46938dc5005a016a372c513076600ac289806b006a1b943a38d7d1952349c016906e8e8f1b9401a90970a261b943a580030a6e00ac034806b004200d421d876909de3fbc07f802d09c21d1c28287ba8ee319042a847698a261b943a58003005601a40358d1d1a0a1da46c685050f5e364a3a5c02b01c600d4038838d12e51b963728d9d06ca35d23a3cca9192a325c65a83650e8d144e015804d004200d400184e30e9635f46618ca101361dc428986990e161a9c81f8d1d01ba08741138d850a6e141c80185370efb417c2a88537004210ec3b587af0c811dae22182bf058a11242bf86370cb11d2e015804d006a1d2c277836520a200023a5c02b009a00d46548cc9005a1dac03b86990e161df4685806d1a4e13f43a5477d80063324654802b0ed628cc6e28537006a013401680770d323f94271802100e210ec0a7906d00de372c283877d043a1eee3d7864121c91ebe29b900a8efb1dac026802d00ee1a6435390e88ef71dac6be877186f235e23b5c36506c636aa3abc5eb08351c3e6908221198d079616482bf00d609040f2469b80861a6a005c00b02ad1a6e271821903850cde08b807f0055041600a8039005501660bf8181098a00a2001c003002a010c02c40038e1e358419b8351020a368434d8dc1070631fc6c0803100aa1d5c001912d03de1dac03c4003820a368419b869b1b820e0c63f8d8100aa0d44677800303de436c3b5d1031a55000e19b83510d3637040828da11b5e36041c18c7f00aa1d5c677870f1ac20fbc00184dd1a8a1a2c85c8dd88d17181434540038bf6184c34580028eaf) (q (ReplayFast.packedGroup 6 0x504100912f005235ac143c1d300dd03162a1804d05fa0a1c89280c5019233543b9823a8423312c663911b04210316012801b018908468778cc701ea032c108881d066e0b0c12d81b51af90cde07a8cc7019600d48778b0b15d9084607a8cc7019605a489d90ef1b4239141088bb514320cdc835c27f0d7936865da8a19066e2bce1798af30d792bb60b490ef198e20744db8ac516122bb46d085c508c61e9c0c486bf01a241ac099827921f616748de85e91a39450e23a82f9032144ee2d8846b0c8544de17c8af2a26705e4898470d85f21c32898c03d038544be467847d1ec93e6e23e8f9a999333245f351158ab6034411f50cf898612f42fa422f8ca208ba83bc201230940f61c9875c9c8711fc32e41c3a1f6070a6becd6b047646148c04d35976a312c13f8a189a3b075411f4b0b8c5a41da117c22f053d17a62b1856909910a1e021828684ff1e8c832862505e23d543d1870d0512034413f86f8850f0bf40649125048109fe0fb824082d337648778cc702d209645498ba904fe40f42c08d1c84ff0bf412c81d1053e0c5440e827f0ce618a432885e30bd208f40db8d2084ff0bf412c81d1053e2ea418a86110c2a09e40ba81f482d3331c0b48b0b207a31245da8c471a6a16042c3862305c21da435e8c2f041a066c0a58a1904f20bc46be4169a19e00d487782fd062a331c33381690ab62c2c6248c4b176a34d431182e105e602d43b486bd041a1e8c37c82870c92094c13f8e43193644520b4c169016a2c2e6638b0682d343bc17e83150cce331c5858581160e312462588e7176a188c69a82e105e61da435e820d1eaa1e8c37c8253187609e40238289143203c413a91bf02d10a26179847518b60a240c850cfa1de0bf466380f5219e2a4c8928043019215ac12050cf81ea331c87782fd0086032406291bf0ab6433c0cd8a18a19f31246258d35219e462266ac62b19a92c2e81e8b0aa24b08040da80c4a07b35746244b0ba07a2c2a891c2410476141c0f443318b4a0cc288dc0b5016e2bb2103c0a5040d444e1f1844e9b9711d417c8f550f46372a87fc307230543ee2738278a1df331c874d0bd1695439e0cd89b6a1c31e8c62d50d99eba3d6a86ac5eb227d433e34987aa8d5b1ab409f50c984b22dea85ec249160d35766ae8ca8943f0bd417b8a1ea17709f437c50a58866100a851c4470872100a84fc6bd05ee3d546694487890e3d92810c4ff204142767b38310a0df157c83750978bee00548094245a30a15a401481e10489424e0318067047542260b19178a103141c2b6507f8cc60c5283ac4830cb619642af8cbca0df15948de45af8b5e153c31e506d9b5615b26e8c5c1029e374225cc501097217c2835c0b70305419e1718424a0cb156c8c4505ba0aa1b1c3d09176a0ab04cc829c2e31ebd16661f085d10b323462828c177082d37666ec8be6a08715ac122502b85f211d48159188a07f15ac866850919cd3d4e17c8f529b670b8c6d94e8984b20a7271cce8901fa38e23b5c2e308ca1daa81ecd5d0ee140de076910ca043140432e4fdf9fbe17dc10d50018f5e105a7ffc47d0771382623e8e089ff30b8c7af86c722e53fce0318097002e03ca289c4830baa144c32d44b98972149a67ac1ff19e93fbe099817a9fdb141482f85f09b5f0b8c6d7464f8b82193a7f1c6e700693f3e0348fde9ea707ec11d8f7d01a2156c7a9870c9f97019c88b4fc7848208ec2838fb180ce07a27d6c62b09913ea6033901c9ea73d4c8c44cef861633ba7d3c3ed1da53e961848f609f4311841d186349f373fc42094ca7837a3d8c3158ca6832f121c18681969f030b5c3194f7f8bd619727bbc5c118b53d2e0a78416994f09647b183030c5a329a75cc65f0b7d39962b38fc699df159c2b08cee9c1b080c67a4e0999d6104a703c3930abe1502661cf650c812c6e8668ce70a1208f219bcb07163630ba0cbc337032e330a6efc2d5084937762128c1e9bb3331c6644dd58a4618826d0cda115892a8e15d82c3154537468158c5a9b97316c70681909b3b0bb46ce4dc5a3123eb43864dc182c209d26d9c7990d7e11943b88f770c6934162b58d049b5f1e6435f846518b21dc431a82c31efd36ae31681ff059d3686584845b136d334e23a8cd29b3b1e5c3d08d8d95e632da6c4c063012d36162ec8d269a6b32a45834d2f9a6a2d2a076c0ed1a5d360607a81a69afb094c37c4cb9997225ba6bac2f5032535ae07790d89acf05fc12d8f609acb11941718d5d030935867638eb105023b7a6aecf791eb52eae2128baa9ab306ec8094d4f858608f26a2c15f04e934ee64184069a6f053c0bd4d3581ae2862697c0e900510cde86f8fa900d60cda695c24b1695065e11b8fa900da065a693c4830cb1348616182c919bd34760b982789a3309742bf4d0f84f2011c0e14d0b91ce1322682c30b1f4133ee2eb8fa699eb0e4c2a04cf384b600a2677cf6104ba13223b4c2e108ca1da46544cbd8bd232f2675c4450771339e11e8cd70481338e18586290bd2178c66fd113059d336e17582e713c1335e03581e899ab09741674cd381ae064a608c4251821334625c84b50be9333e16781ff099129f62128a7c999b120c32b4cc9849a2c1a663c1af1525330e243830d0cb933062b384c8997b178c2644cbb87ba100265cc5d9219932de34a8310996b3d6c658c1330b02) (ReplayFast.packedGroup 6 0x4ac68286ee943f165431f46ef9a561bba50ec5370f3b138c2a846ef83ee2f9a138c2db04e244a2318c3070906294c2af865c85df15342a78cbc84df175c82541f7825607dc1088231025607dc1778a93018a2e343188301134a07ec31482db04de31345db8c21143a0954154842505e21af437890cd0ad617048b08f7c84df0b6c62385891ed61e7c3498bab0ee202ac01a82a904dd18c62b5853e85df08c40fb8d05025507de095830120fe04ac50f81f684df0b747bd821b0dde150c3ce863083ef31246ec82e3134a07dc5a68b270b123dac12a82a90f3a1bbc13741f785c6188c180862914be10943b880ab006a307c2c48f6b0f2e1e743778bab05de095415486f903ee3dea52fc6c70f42474a50fca1f1bb1294e24184c9197a159432e4a1f8256066c62489a521d22d2c6978a19188e30bc17a8f6b0f2e3d540c9818d187611bc0a78a018bd6412a4d2c3010cce0c52432cdb30e0904ae0958c4a8afb15f41f18264825708c450f81fb018a04ac52982db10ca26945008a6914fa1af435f870513c20c0c52f8aed854e4492500c865134a08c40628a5305b607ec17e8a7d13c21af2475ccc10c7921ee17e917290cb066c0628a5305b629a46a28a5f054e449438286bf14f909fe2e28aa2825709fc0958d808cef098414f457983a20c0c7a9453f83a20c0c7be4309a032193213ace7f01fa38ba0acce5b020638ba095c17d143e0c2411881fb0a7e189c1678253025609fc062867b1822153c6a28a0101e23e7c11d87730af615e413a863f029e05dc2358fdb1c7205645768b5c8a7f03141188a1f04fe04ac33b83091a8a14fc0fd81b310f63e7c11d81d503da219418485e90af63f6c5da8aed1c712196184817d16163eb4167412b943e0c240be823103f603144328627059e04ac7b7854d0a9e06c46a28a0101e23e7c11d88eb200504ae06280f51a8a03c409541598c4a0b6c0ac86bd176a0bcc8f082a717b904ae0fd8309047605f431382cf036207bc0f6812b018e008c50dc2650af61872095d0ad025604bc0bd48eb84c635f243dc0f1143d219613f8a1a8a7f213c43d88eb10ca0b6c1768db3054e14fa50dc8e70cf2287c184823103f603c47cf823b036607bc7fb85e884c718ac13182ce9403131c0138264939f008c00c80c684ff287c118819b04fe0bf40628c7b171a07ec16d89cf13c21af46ee86f3175527867aa87a31b89273e16d89e11436280417982550552171421286bd0f461bc4324828f0ab607247be427f85fa2c34062827f171e45cc4e7427f85fa2c3463d8cd305b63d7c50e8c2104fe2c227afd1731431334e4f09173176d31ee85e8a18982318f47cb81b30af2475a50fca1f18952ace1688ab2943f2d2c63d8c11143e334c36586bf018a307421282db1719304663d8a1882b30b6c8948c1082ab03e4386400782b2001c0aa4d279ebe3d6c0998d26a21b1afc89450e9a2523de422e50e782be443280cc2e30f4e1eb465bd0c3196d33261d9910c98f7066c6958be680ef11ac03b4b0d8cda0c52584c6bd084909c609e8270958b00e406349b7896a15b2118c23121d226dc1088cc8936f26dc6644ab385da28de1568310936f31ec58680c515660b6c51b90e904620bf480c8ac5033639144db866d16121bce2e286f2a0332c3485e90e69a6b02540bd478986c613f43c44c7b98f633223d4c04102991bce17982a904aa11d462d818920321ea406881f70de6458411d4c7b95260b7c11891e30cc643a417e819b143230746258c7b217a34d435e51e58aea17c28f1ce4521d1478637886f9051a07dc0e4823a9eff0c1c7bf51d788d616ea118c231189108be0e88835047e0b0c11751998a4607d285ec30303a242f436687ab18b646242e0855b233142f617c84750e1a0644068814f1a9f478c41a4d278b023d62358c18f029e2e9c5d486511a9d08c658382311a4e03d43584d85860e3612693c2311a4e42f45f38ca90d8e1e848f091d523ad47861248b4aa17b42f45f38b4b05fa32a435e82e31a69349e69391e0a3c70b0c5d44d2797ce32a436387a123ae0c1c2ec86671a4d478665486bd046242f450c8b4b060645e462550c385c6430a8efc25f175108c60cd8cc8840f08c410351d7a3a637628eac6670b7d191e2ad85c10c8d474e7b58c46a303138c8c051d183ba08ea8e7c25f059d46767b78043230b13740e2516f8ad645ba8c1c2fb0629460601e81c4a2f33d543d18dcb058637128b9c1fb1b661e9c3658dc4a2e3177c8b1c167082d457602181c4a29f059c23e904aa29713642de4cd78a06335a897c5a70c4144a616d845f027a061279dc465027a3cea892c2e7062140fe17e903e9b8b0be46e2503f83f640fa88fc7970e8540fe81f856b1ef9446e63f86bca1df1afc0c250e1809644a2861c6bf0f323d7c7c4c26d1eb5391617e831484e33e241384dd9818a2e326d0c5a70991330610d8043223d30f6191831f08012bb62e28c3c95474384381481d8ac2330219bc5e9154505a629c83c2818b37648778169018a084633185be818b43bc17e8a93018a09645d481d102ee05cc0b3829f239a430c13c40c581ea331c877816915260bf40cd83150cda08440da81b7018a189c2a1804d0c720cdc161825b225e35f219bd0ef02d22a4c17e819b062a19b41088637036a189c2a1804d0c7209e4167817302f2))))) (q (q (q (ReplayFast.packedGroup 6 0x14142b64ebb9dd23aec6b781cb1b713aee30182831d76133c80a8d529dd3347c68d8d330c063b5a3c8c62d0c560c7c27484c90a0a1e4468b8d330c0614523c8c79121f2353430085148f2335ec0308d410f2236e26dacdb51a7a361c7e0860d1af536d67748d4921f236d2774cfc122323ba2775cdb10a1e366a774cd170c1a3492266c4cf099a35a2494c067007a24a2772c4e524513b7e4c8854912f93b5e267835720453aee27885109d4f017c1a74e8d85da115c9124cef8c5233ba70ac47308ae11323c1c46922fd1dbe38287090e2b1afc3cc870109ab1e547ad4381855644921a1c343070238a2255c6150956135438a8ef703e60d0a38ac6150956135438a835506de07cc714471583e60d0c792454b809200fc0bd44d586a23ed202dc115032a016a255c35108331374280852883e307c478d8ef706ce3c921c0cef706de3c921a1c3431c660d64786434386aa0d8c70f41f183e23c341a98f3283e30d6c766402d89ba140401683510a5200b430a8ee503e638541b18ed6805b18540168e1503e205dc75341f18c2a12ac0168e151dae137477286131dd60e041a185010bf614a40f88ebb09fa4482016c61509aa3a9c028854b1c8e00b420c810300e9106630a84d51d4e3b5c02884188a97185426a8ea71dae01448278615095644d40848ede86870f941f8834300923a3226ac6151dae18542a584d51d75152e0f7829a89ab1854881805509a912ae30986151dd63b942fd8ed31f4e48e42558e151f1a321226ac17321b63a32255d2390c2618547758ed309aa3b947d3923d1dbe12ac72383a1065e1c4c3948107227112ae30a803909563ba40f9869a8957185491e8edf2472184c7758ed309aa3b947d385fb073e0cbc38987150ede1e0c91f854b0956164c13381f3230948fe10483b6a47b1374280838303e614a2766cf0106aa3c6a708ced51d9a0dbc708523b883a3cca7d3cfa71dd548e630a8ee51da60d5476b523788ce10027e4c473091e3f2462d523595ee1524609523388ee44f2918c43d093d48be9178973078e25f2917c3cd07962fda916c471111948ae193841d1e1948a62338f58a1a347142a8862d21a1489e83c8190a44b0b5c574888f0e9e1d643cc86951f0217fc188522384b2450219bc25d066d48862d28642a43f19b403b521d8aca120c1dc521b8a2e0e1290cc2d1146d485e16d818485630154158501f8c22407a83bc0eb20ed38362b18e0c9ee70b247b9804ca35b11d48d64b2185e62c8284ec2d52139098e0bf826298c30ba4630515b88e2456c2465215a22e45cc70d83691c61484e1708632a4230b7c0c3520f88e211cc4d6520d912e482e20e88bca13b42740c3472f82821cba5f0c50117c148262388473142d481e2388473123548167bc842a9ea31afc62c877105863d423c7c2eb0f1d480e113870c9aeb035c6ba4def81fa03e40808deea40311f42094de98212041c6f44dd1887a3742364c6c9091d47fe23986bd0d7e3d543a791f9832604042474e3fa3f238040818e3e840b08142a04e5b9cb647ec0848e00a3fb29cc20e8a82a3f7396c73d51d3a22e386c8e98e30a3f303e407e8df0a3ef111421b8404a3eb0b7c0c2488d911a123a8add15b0e9947ce2389174a1cf0c1487350afa15e0f0a6accd59043547c61768c9ca3df3ed420341e380d6078a8f6c44108960ee2540c45708aa2a020a2c01904b605140e151eb8376031a8f4c2f9149531d616f8c74a3cf011420351e38646131c26085f10821478634b870ca3bf17c420d51db85aa061a88bd1171e060d6478e51d7a22e386c8e9c3571c45445e1b283711ddd2ce622a84531671266e4cf899b120d1cbe1f1872e83c7078c88b913e9d131154229897a99d7059c7444be199d6106a50ac5c517c1281e50a841f140d46f612d8170a36346f4321488f88e2223a8d7c4730d2e063a094c4e302511cbe12d872ea2f3005c00a80f2a2e73c5c79683651c55000e8ed8002a2c3138419e499d933e26a4155899c8bc70c1c2f186768d931b240c850bd88e646bc0c85025828e05040764fad8282051c6b54f7b82c2104a7b4c06900d63a224cdc24d13353d7e22b8f809ea70f345fd49758e02123a4b8c975130a108c4b84e7f88e6123a72dc0fd020238aa71cc06900c605ea717c77b05ae3da26eec47305d61132502ca0517ae10745e24bbf8da2064a502c423083e2efa4fec9fd083e28126ecc47305d646c26e8c4450785371626384c10be936863d18f5503f60c0c6e24cbd811e146465e4d81886a15fa00fc01f002a0532114c2f50451165e2cb8da09afb11ac7eb863e8de3077c2b4823e851b3f9c27f902484e3162c13842299eaa1bc437c818d04520a32697c3db18fd334e0e880e70475058e0b181dd054532f60ec81f498f70c0418a4c4d89ce16da60fc22d21151f263e484c898230744876883497bb01b40f5429587aa0ef202dcbb700b504be14a812e976f008c00f80f28f931f2401280f29757153c2d0863c825f04bc5d4c57b04c92e3e235840096bb137c2de4b4d82b6477a593c5ab22811bce16d86f2961b0c0c8bc4b0984aa09c253ec47d18fd29a630785bc94bf0b5c31a4707873e2fda377c3e1089d183e2e883e108210a3e2e0860e83ef0c0c0e882f908ea2ea46e8829e825707dc07a812b034d08c612a82e7224a1c1c147412b8462) (ReplayFast.packedGroup 6 0x35fc0188d77044603243718d86819318b431590030fa2016e1e9889a80a301e4029822303de35fc69e80010c56189c02d80c9035e076c28a87650ece3e5415286d900a20f9468385bd02e6362c1f98ce483b718ac31385fb0c1231346c540c980f2088c0818ca3008603f466280f50191016e03c82230206328c02180fd198a03d40d980c880a301442fc4001800201e46a940018062088c03c805303de11041638447197e07540ec81db0a1234f46bf8d771b22180c20885150ece0a94000914d01fa328c662810f0142016c0988fb68063088c03c805303de34f46bf81090062354c65f85091b22180c351403180a609dc27380790712360c0f78d7f04460424316862700620e842ab8219194500c626780310dca0cca1c4c05303de01e41e281cf0d3a0e243838d528d3b088c0298079021207bc6bf8cbf09d61a7213bc277044601e43928d3d1b16042482391008e4b01e402981ef1afd09de03c805303de35fc02981ef044613ac65f81cf04ee0f14316862b02121c9427184c90712226a392cd470e26375a13bc2771a72357c6b481090e271824351d0470a2909de2508031073e0ccc389872902120f3a111c079039e31ca03cc05303de073c03c8c7d18ce13bc1118c790c1a14543b18fe5068d088e02981ef039e01e463e81c786c231e203cc05303de01e4111805303de01e46a18055038e32fc2848dcd1b5a1a2c1f28f48838f015403c805303de357c01890a080f3014c1b28079197e14240e38bb31931071e0298079197e14241b284ef00aa35346da905880f30ac43a58d6906ca13bc02a834b0e4a1c8c351876700f24534865802f193e358c6708277038d1d2e1b284ef00aa0ac43a58d38865f1514197479186ae2bc238dcd690c0e356a36cc4cf06e241f2111c3631b59014e0e7805303e901f631586290be209ec80a405380fa1e4422082c1058e111c02985190a02146c27f829f0446104416086d9062a301c5d1862905562f2450a8de68db3189c3148673069f068c33a428b96ae2e5c5b282a91789088e16382c1053e1104223828b1b221044111428b86c60d7c6df86270c5219cc066c49d1b35014e26e807d0f220a2c0e7862d0c5632fc26480cd1aa600c42e6862b0c52014c38d86151b2d014e68f8d9120121b641528052819b1104223834f06b2318c06688630a46104444b4863a07618a44318cfd120218146924cfd8882111c2e2841111b1218e16382c1053e1104223841110c5033669980cd22323782631c34f06b210e42238c630c2a184c2918401112636fc1f68de498c718ac314871b8bde059c2f8434f8c5618a468d84fd069e35bc38d85f104f61734839906321291c6e30a8d72869f346c80486d90e4642446ad407d8e361e440e78c7d18e601f465f8cfd18d901f663184fd00c21404645807d0db21c8c1a74cfd864a31cc6318cfd1916173427e80610c5618a464790710be1323e30a8c8e99fb31cc6318283202a0c942e64bb386ca0154869471f80961c7a3c8cd3d0f2234e465f81cf18ce1c6c6a1850109fe353475d86d90e4642446a04791839e07d40e78c671a7a0d6468b8bb309fe1e425d9cd17019a1e4688c8d48819b18b4314856d043a033238dc1cf23b117e61b8904487ff36b41b28c7885170b1c160829d039e110422381f509ba0ffc2fc84eb09fe106c1458c8b1a9a34cc68a8d9109ee36e2145cddb05820b1c14e828b0e36088e16582c1047a347c6c3828304451c6e16582c1047a1c6c67e828517611c6e03e82830db21c8c75382231a210a2e16582c1047a0b1c14e8d1719fe352414582228bf30b1c160829d039e07d426e83ff0c5a18ac65f84c9058e0b0414e871b18ce345c6a08d3d0bf234e238dc441088e106c38d8cfd1a660a14431471b8b9a1104223841b0e363e9c68a471b8502218a2fcc0310e3517362e68c791af60d646ad45cd8b9a31b41b18d528b9b0d541b78c7287ff18b431584410c5214042fc91c70991073e0f681cf0f2205dc1ff82c705820a74165862b088218a42238f8d08263ba42f985f90bf6141411e8fdd1766347c6838d87050217325d9c36106ba34947758fc117653f766a083611a793aee68b8d491d76415a5d9c0610e7a415c68843ff82ee1e440e781ed03e61104223841b1f1a0b1c160829d06a23ba47ee8d7b22a234f468f8d070c020a048188bb319ca0ffc30e422384462c92300c6010c1a35327eec36106ba34946a08db91dd60184301807d1f83132c2864ee99dd20d5c1b08d5a9dd335ec1b68d528f2305dc0f981ed1a52350c6868d7f09fa05e48188cec839f07cc0f681cf0f221c2c6a18d291dd205dc6864ee98e7a35fa0e7c7911fca1c2c0f682c1058e05dc14e8ee909e23f040e787311a793f0631584410c52111c67f8fa71a2a341c20980610bf2415c2828d109f4f40ec6834ee983da05dc3c88fe519fa3e343988d1e9d7734f40308d169b8f348c0308d769b6b180c3008d408f231d8c0f681f30f22350c6948d7f207607cc0f687630f2234a46bf80cd03e637340f68d290c5a18a410e82231dd2371a65fc62d0c560c7c27484c89933145430686031b711e4616582c11b6a1e447c68cbf043a08ec75d8d1f1a36133c64c83b31a453aee06690351aa532fe75d8d3d1a2e34e42678c991a7e0ecc7ee8cbe9f1b13bc2788d1e9d7718b43148ebb1dd3)) (q (ReplayFast.packedGroup 6 0x18b431584dd02ea01f46b78501044105d6316862b1002132408cc4ff23d901f626e80010c5a18ac03e80010062015426e86290bf62a6c84c85c5202a346a03ec80d038e2a5a02ac00100fa046406484dd00aa04cc05f8031000205d4851862b0c4e16d42de85fb0c26099c6cd8da91a7e0fbc1114175826610e422384091b4e0fcc5424119873e29fa064c0bf006200041c28a7480fb02fc316862700fa1e746d1407d80aa04cc05f8031000218b431590a300fa139c08c817507de29c440380c882eb18b431385511b6101f602a8133214602fc018800100fa142c1c28a7107de0fcc6db407d80aa04cc85180bf0062000403e82a507e629c41c2817504ed01f600083a114f20fcc0e58dc880ab000421c844700fa44b42008054854b00046eb869b1965015602a807d017e00048968da7039e366a0bac62d0c4e1e7202ac00100fa44b4316862702ea0e7c02a84dd0aa209de26e8031000218b43158dd704ee132428184ff1a5a44646e94277900e0fb46d8405587420e7c000912d006209dc538832b065a05e41528c9b196632ac62b860900aa328476b42a5800244b434d8d471b86375c64086090f0d09de05f83848397352c00088030c5a18ac16082c709ba13242818501053e34c46f1828314b905d600080bf100600c4537862d0c561104223838509ba1324280841114f501f66748cdd017e00c40008627058e428c03e84e709ba43ec67b8385054901f6316862b0882111c03e841119f218144048a73151a032690d84c880fb428c316862b0882111c06484130536336403e900719da1c8c3b381ca80fb18b43158501099201f4403861307da33da064c80914e613242808384817f00c4064827709de05d408c85fb017e3f843b18fe509de0d1a05fc17509ce18ac000912d04ee13bc018862d0882111c6708d39017e104c681805f0e621db440487211a36132435c8509214e0a146b740bf82ea139c0648001225a00c405f8ce102ee0e2c636805521b61a647f28333212235ba0bac27709de032405f8031099a0ac438d8d690a221d8c7f287311a060abc1f88ce102ea425463642af9ad2111c21c8401006200041638a71071605d467082af1a710ac613b80c9056213bc018832f07da0fbc6a58c8719ee18340ba8fe11a261d1c3b1432f84ee133406484470872100427780bf0062000431382c714e22014543838b007a0e240ba8279038a2944271832f1a961e9467b432f89de0c643af86070b0a1d943b18f850d023e541978cf08713110422383fa84ef032405f80310002110421c84471abe09dc2008dc907da29c41c5838902ea0fee2098a828713350c6e482c719da0abe13c826d14a109de05f8d5f019200c4000912d0232428c67683ef14e209dc1c5411989ce046213bc5fb1abe33b41f781771a1a448425083fa84473e2c34540c98062000411182af0192356c6a086091b7213bc88087650ec63e543858fe50f220e246748c7904ee349414d905d1a1109de8838276871313bc64a43339fca18b43158801099214248038d1a855f088c6dc8db709ce04643088dbe854b29dc5388591149d0a7614f8a5a84ef05d46844223888217040edc4470822000454540c99b5a02fe06484dd0002110422381db0b8210441118119017e36dc6a085ff151902fe06481db017e088c22084470b82104400090910e3a3e5413b829d190a34e214ec00103b6110406484470b82104411184dd0232352c13bc6051519088e26e862d0c56145c2648441088e17043bc41db81921374000862d0c56076c28b8221901a13220edc03103b618ac2208629088e35bc280879300fa346a0edc4dd000242e4223843909ba046420080011b72378c0e7c3ed15090466000862b0c4e44b485185b4819300040188a74817f137405f81190192320208cc4dd0002112c2208383076e435c08c87b70785046616581188193137400084410872111c63684d30192321c0e785270a02100463c841119160fb42fe8c2a839f073c6478c8a839f321c63684dd006218b431584410872111c2e0840118f210441f68bfd117a071e28b84c8819331b426e8031000218ac313912d18ba428c63c85b50bf60fea05fc62d0c4e1542018c0bf06a200c48a885cc806303240188001008e052c8c240c980620d44000852d017e000406490e10b99032621c8447155d00c601880bf18fa35fc1b183fe806302fc0648365006103260e38c72817f000401e80bf230a43840648ee91afd046608c821a8193000405f90e1007a46140648ee91abd03261ab80c8817f02fc0318441004218b4225862b039e076c6bf84dd044213220edc0bf00ca341c0338d1f00020b041638fdd05020a7453041cf817e01fc13382c100c60194033800105960b1c0e783611fba0a746928d090e7a0a0436b89210dee08ec157824b1481073e05f80630882019403380010896073c0ed822189fe0f0a0edc2c1059608ec6658d290442343469482c1058e16e46a141cf817e0084316862b197e132426e8d5f01930d546d640bf800200f41a88097023a0d447da807980f202fc6bd83531b3502fe1b383551aed01e66a98d5706b6356a029c77f0f021a04352800d017d01461418a628003000403c805303de073c6398d7f00630de46bd400180f2014c0f782231a7a35fc028800109ce1c4c6c5400180a2000402981ef00f2) (ReplayFast.packedGroup 6 0x31408c831f06b60d541b081f31df5046608c831f0739073e19680c5039e0da41a9836b055e388c0f98f1c839f0cb4163831f08521d3c0e7837d06650cb618f81c71df20c7c77782af018a0d741af831f1c3607cc78142af838e03141a884c109760c7c157832d1df23bbc1ae85291e050cb61a884c109760cb41a983690a523c72196c351098212ec78b83570a523cb2157c1c7018a0abc1a8817702f2130425d832d06ce0db41aa85291e310cb618f81f106a2130425d832d1dda0d8477d852b0c2e12ac20384172416233a196c351098212ec18f835b06e614a477842af838e031418f82af065a0e761bf8e1706b638621bfc36706aa3882196ce2b065a0d4c711432d863e386a157c1c7018a0c7c40582af0e9e046421482b186d60d7c777411986de0462157c803018a0c7c14e837d02323be20e3c1c7058d072e9028c8c838f071c0e5831f05621d3c15788c485630f1406284650852123c211846f08e611c40cc82a50ff108860d581ad0dd1072e1e280c5058e1074214874f0d7e1e648298f5b07d6071c0cc87990daa1afc3b884650c4622bc3fa839d08e61baa0e3c0c506a20f52062c89b065a072c00188bf21d20884158400383960314001837f07e6071c46243f38932126c799437f818a000c1bf81c7019a0e2423c8f648713366424e8dba819b03346df437f918a072e0e5832d058d0d1e19184a284430c7c110432d865a03141a3874f06fb1afc3cc8771074a1b521a3c00308ca123c2378473068d05be0b788e0868f0c8c46a8f7b0fe90a9619182a4865b000c232832d018a0c7c3a781cf06670abc45440c58006226c0ba80c507a60b1c45784650fa2419c05b86c30d7e1cac3a783a7085e123a16cc0b705b10cbe18f824f8a4602541c540c5818a000c0ba889b063e0c8c780824f070a1854195cf9d119d093e001831f1aaa355c062817508ca18bc311824f091e1d343a786bf0f32414c3b88f5b0daa0abc2368f6508fa22ac45e839d07d61bea127c32308de11cc238824f054b1fc425187fe849f0c841dd8195238e2352062c00302ea1194062832f11e2000c18f832b02ea031444d846506420a9405b80bd06663d6c3cf8701091e11bc1c3824f07750cce001831f06560ccc3058ece866716240018175018a10a4199874e854b000c18f8175018a1194317832d054a1d3c157846c86671e6436a854310423d44429432b91360ccc1e9832a8667000c0ba80c508ca0cbe3b886c30d7e1cac3a7848f085e0e9c196c48f08de0cb2195c7d1016e000c0ba80c5065610cc232862f063e11b419682af0e9d0cb6191848f08e622ac7bd87e8865722c4152c2a502663fe482988a90d8e1e847ad858118790a9618f8323054a1e7c3808429083e100c45442a585c60c7c1918f5b1e52160420488a882eb0a9424e849902e90a9618f8f011aae355416040c591360c7c062822187a60a92062c8e908ca18bc25d84c7063e1f2c15880c521d21d0c2db88bf0f3e101c34990548007000c44d418f85da0c42001c3c5063e063c1c380910c5e131425d801b004a154406388af04420b1c23c8002858f131426084bb098e342a158c7cb018a213a001c31f078a000c16383a31e2a358c15842c7863e394464f82b08583125c158c49b1ec9063e158818f0e9e0a7445742b1878a0c7c1c3846f11aa05dc8e3416fa38e478c0b787fe831f063c46a4223883e23620c7c465091a088c0c74277812a149a0c7c2770646063c45488b9083e11fc25188b0831f063c14ec2e30d7e1e647d0877084ef0c7c157818f8d960f1418f838706420c8c23e92010776053c068818f08fa02441918f7b04ed088e1e2831f053a231411182af8d7e1e6465a9052854b02441c3429d853a0b8c35f879909a90a761e282238f4e088a13bc7b307961fa2111c32106463e743238ffe84430e841cf876a839f1afc3cc905307e63d6a0e5c31f0646119c0e5905b0805072e18f8323246d071e1f683ef1ac905d618f8d711ae612547b24119863e0dd41b18eec819314dc29d8240817f0f6c852913c80fb16c491140518806457c20240318a6e26dc2a84001888e1104000803100a232fc05f80c9023234fc03e8d9f02ea14242088a8a82eb348c6bb8dc720761ddc6d485051b4901f6064807d00a1046605f80c91b36014465f8d3f0c0a18346d485011b3d03260288fb500a203240e78119000244b465f803106fe0df40e3805106fa073c2fd81cb0232189c314867302e9073e0e5800100a2438406480bf09d2012c0e7834483b7176c20841cf8c4e18a416385ab152a2a7c54e8a8108e2123c62c874e8397000402890e101923d242d58a97000200c402880c9225a04647da837d06fe32fc0e3849d02e9071e66e8d4318ce34f430085091a2e440c64841758c1a373a08cc001019244b46748051197e13ac0188fb506fe31e46bd802f228903260288f490002014487082c7228102fe1e291ed00a232fc282844103b501f608c8cbe80ab0f2c611405180fa01546bf805500020b041638d3d1af602fc06485010a06145c6c88d1f053e181402840c989ba0004316862b044102fe26e8031000218b431580bf1002132205fcd3d05820b1c28085031b220a7468f407d80aa354c02a8031000210e42238d3d1af6183428a87651f2a1d04672912d1b1610040e740558192015405f80310002))) (q (q (ReplayFast.packedGroup 6 0x116428891af029e471a266c01b073a406c06882fd033617ec18a84cd038e0a6c26084c7064648042f744cda19a1fd40c488fa890f066c00d839d065620fc00188e70fea0dac22c847305ea064c7aa874d0006239c3fa84730312123c2ab88fa865f11c419744858cc63f42204c4bb098e0c7c266439d890a067c00188e706020e741e28408890b067c0cd8315073a0f1400188e7090a1444239845900f246cc29d4485873a0f1400188e70cc6102622c87d111f611c4247874f0d7e46e441043b793c23eaa1d8c473236d0e761ce831f070a0c7c1db8386865b0f142ad91f0854b0bcc64e41c78cc60a0a078c0d10156047a02dc2f922b5006e2ad84c50982033400188e701e20f1400d805b0ada0ec40e38627054a0f4c452887108b247c2152c00311ce069c0be8d451eca114444082a505da0b9c43742a5993a23ea0e3c32d11cd016e001810500b6006c33e80f1019a071c1d983d30549071e0e388a0854b04140d3830d21ce20c47ed8dc480b7000c4738105003603c41e283b300b6069c243830d21ce11ac4408fdb05aa0a943ac869511e20e0443542a58852088e11188bc80b703c4066805a82df0b7c1098186803703c41e2800311ce03342ad845900360a941d8832d02de123c3a6874f0f461afc2048185026612ac44988a907a61212204c2b305b6193442c8409119905be00188e708e211cc46681f102dd12160c28425026612ac3e2432d80f211641e28485114222d42388c9d07a6123c15987d9195e1d3a152c0250505006e141801b004b0c0483f401b8006239c22c80f1078a156c26284c10042006c012856d07620ecc2e6862703360e742dc83d30ffe1f740638473091e1d343a786bf065a46e41528333005606bc8a445cd81e2156c242819b0b73000c47383c5073a0f4c2dc448580f22412158c47108e61ffa152c321105246b43ef40f181e2033444d8277863e09da078c55b098a1304082856d01e223ec3fa91890f561b3417c800311ce0a941918191029e0ac2078c321090a03c41dd45b988b211c464e848f05660be43a787b3195e1fa22dbc7d1079622ba13bc277070d0dae1b587d084ef130425d831f04ee0e12082c10511a9155e1e285568b6b197c6c245578906008419080251fd20ee21d5c3ab062114ee3ec91b9104914ae23f832302ce1d5a243c17d090d145618682428a2301e43fe450b800244aa243c629090d13be19184808813052c20443f9a2521ce41fc44eb832241e489444e984b2133a269cf5d23b9133e2d2827888130c7c19185b108d61022147c581051d12062408f7a899b101c2db84ab863e0c8c235840289473d9c0c244a185da223a24bc14f092b170420b444b835e025a152c46f08e211cc15244418cf2186a197c3cb091d02fe06688a1110e02fc464841f11fa0cbc40741198b82046205fc31f017e23f41ffc5ab19590fce2e091f2817f0c7c46e814b017e05840b3814f0ffa21b416a84911eae0e020e2c1f30389000e1ce83d108f20fcc24f8469019a000c47a43f3873a0f4418f838707e6130425d83ff0cd609da1ffc39d07a2130418f838707e612ec13b8615023201e446e43fb88d211ec330849e87e70c7c1ce83eb87a20e121cec0cd11350e2603c88a086fb16f4310436b8fea035c41f434784aa3cea19ac47708250cce17e8fea86570bf47be42c782ee3aba066c0cd064605dc158d20111a908be183822e850701e447a40cd863e033416084bb09820d4429282b10c2a451c19582c7066a1734010801b06660d1c1ac8f2321563b0c141886a868f0b1c18f80cd05820cd42e6802100363c2c78490ab0e223b02199c31f019a0b0425d84c106a214941588615228e0cac16383350b9a0d1c18f8f090976130429285fb0042006c85582a3066609b40b98e90868f0c7c06682c1097613041a88525056218548a3832b058e0cd42e6802100360d647918f2121560a8c761875502e63a4a199cf0b0dea3b02196c859027a485a195c2c7019a0c7c76a83591da10b1e18f80cd05820d4426084bb06c60dbc29285291c220d0c25591471dea3bcc1b78363063e1c440f78ebc8583445c1b1837906de3bc2158c31f06850abe1aa83611c3907c62d182b0819b0d44260831f055e03348eb81f11c61033618f82af09820d44066835506da07c471242b1863e0c8c5c742af91aa0abc18f91d71c6212ec26083510a4a0c8c23e82b0855f235425d84c106a203341aa836d1c4a1494713831f06460abc2008433056312ac20842af819a0fb446241f1a28e0d0a08cc3231f39033618f8e1b06a203341a184bb0982385c1b08e1d0a4a12ac8a38119083a2354462841702eb05cc203411986460caa082c483068d033618f85cd019a0464082835506c631a40ba41cf86da3892082c0cd02320c7c2e6810518de05d2082c0cd02320c7c2e6833502e9033618f85cd019a04140bac3210646073a082c31f020a386c71183531c55041618f82b1063e3be41ac8f16819b0c7c19a8c76818b11cc17886c880f303140e38175063e01e40f88105078a12741c483551b2501e60ba831f00f20f1424e80cd06aa365a0f8c321063e0c8c16081f1039f126424a844e82eb0c8418f832302ea0f140f8849b092e01e4082844e838f031418f81c7055e073c08c82c7065a0d9c1b981f31de10cb608c831f1dda0db40f98f18858f) (ReplayFast.packedGroup 6 0xc1c2dc44c7860e1442165c2cb098d1f4623f848586021212130c2610afd1f2e1e68a748d930f6c90044858cc61b2424247c988aa29fa3e2c65f00ed1ece535824d1471199e180866704850ffe64183fe87570eac24647a584be056c76e46478cc2191a3cec627059d1e4e05b876a8f230c2c16747778eee47723c3cc5f0e191e16231909c8f03117c09e82ad0945163e16d84248b0b0b5423181848967163c2c284b28eff175c3bec161082d1d2e2c0874a8ef3199412147778e063d543d1876489a70b5c15684d30e851dce86c83108ecf0b543af47658e1a44548c44763883e17d23afc47308b20c4484e87030e1202ac7aa87010326123c06883c5023d1d5e23b849e8eab115c246474b826648a23a3c4710c99063e551818e8e830d04201453588ee34ba0fcc53503f11cf60b3840a8e73168c7ac47318cd611a4862426f88fe09ba394c5eb21991c9621b85408e47179c34c45ef854e2c22162c5b12161046e6f78de91bfe040c71e410f9dbe24e2001c0031ee6000417e8d6703f60b140218409062a043c13c81af019a407c87d85ef0ad6046c54845ef88861124208411ba03e110c224817d023610444d1411b8ab6110c224902b10f6053c20d8a8f0b3a164a001c00105fa3d84001811a84e709041d0823a800706f40218002823700047b182fd1ec207ec0d781bb023617bc0759122823707ec17e8f6f09c633542c9901b00d60caa087c1fb00020bf408782731ee60b3a087c2fd03f6000413982cf030247ac087811b22210dfe160921506fe1c6e1578e168e27007400a80c68e23177c60846d18da20642383cfb507fd1bde0f68fb08deb052c91446e588c602dc84e415585aa1e9c3d586bf0d9a05540c346e381ae053c0c646d99f360ef40a7855b20551b5e2b5901a8d930a0c32c46a58bce178413b46a388b22ba2350c4731ae91a762eb85950c821a6203cc1fb1f3e08ec03c8f6e89470b54251818e8d373d54248469988fe195a345c3d121891a061e883fa8ca7198431f464788f611a432c82830cb50fe622f813d07f119062b2855f04ed085e10b82ce810f023404380288c633fc47ce4613943e2eac7cb86078a9a09da141c5051f2e14dc14146018bb22cf2299c4ff20910e46092827d0dbe1ad40ab409f8a66027c0808399079e0e4439645f588a6123227cd05309f21dc219bc5750c2217d2001c003066d17fe0018cce8bf3000c8d845ef800633ca2f4c0032049174e0018fac8b9b000c6be45978006165a177c00305dd16e60018a528b6f000c3184593800617a22abc003103914ee001906e848b000c12245138006144a295c003206d1446001907489df000c6b540ed800603b2266c00319dd13260018cde898f000c69044bb8006329a255c00319c51026001877c8783000c1e043a180061dca1cfc0030ba50e760018fa28713000c8b543238006403218fc00320050ac60018fd68507000c320427780061322014c0030051088e23f85d70cad014e0298592838b00f40e241f1807e0cfa0f2c11b0195071e8c98b7516f9046617582d508b247fc0c341058006086c0508fae819b000c18181fb1ec6359c0c08f73008600a47b491d0817f0c0472140798006138c3b9402b800607940154021804201e472a839f1c9901e61d183a51df100867978e5f07423c1200dc3d3071d000e26387f50976000c473801b08b2376406881c70231006e00188e702320414263832300361fe420f87f10fda11fc209851102e612aa00dc00311ce046408280cd044611cc25d82eb0036116403c80210266124c35e86bf1eaa1d3c0c9848f01a21332010c00311ce04640828021081212ac05f40cd8006239c2398119020a12ec191852b08fe104c0a784911eaa1c0c3a680cd04ee0f1418f848e819b033408c81050976227c262885c8233000c47384c709760ac447d81f10506235408c80cd113e1f9420f839d11261af41c484090266124a08cc8d5023213ba1c4c28302960334255838889df14ec47d818901a213ba29dc283098e03343f244ef91f6000c47384bb098e0ac48ba87ab0e02006c21484cd878a0ef2141c283063f000c22c88e68507000c47384bb11f6131c1588283078a123c266874c850709dc0f8c00311ce131c158831f09de1d340f88459091e0f141c380910b6d07c6277874d019a000c47384c70562116403c848d091e22840f88283241913be25d800311ce23ec266c7a323e617047aa84cd0922053c20b88d4899b1fd4263c4ef11a9131616a8380898309646e544bb80422202243c67b0e890e767aa87a30922125c8ba436b9bb2089c8ad432188f6195a141c01b064208961e28ffe831f0b540c74021833e00820e3c01b0642071a010c19b00420894722866d0505089641f800311ce16dc00188e7004204143fa82f505620dac0c98f550e9a1a82010c02111e1071e24183c2804f0bec89f40218042170401385c111f61714435916311a9009e00d8301211900862fd84c10042121c0cd802703d60bec18a81c7107e000c47384590006239c15884c1098a131c25d87c900360c841de83c3078a11f424785ef0e9a1e8c1b5801b1d0e089432588fa804f121c2fd839d0006006c17e901b03f60344266853f062a14ec86686730c4e009c3c282ce804f009c26381af04c914ee0cd85fb0006239c26084c70be2371433186530aae)) (q (ReplayFast.packedGroup 6 0x123c38680d10ab622d23c5c6bb11320c7418d91c30e9e066c0cf87e70f161ec22fec6bb0bfa066c3f145fd8d0222642388459063a0c6c8e1874f091e0f14312907b0dda1e7c36587a723121c348a18c5b0ab603440a785c10fee236c2fe88d68fc722642388459063a0c6c8e1874f091e1894376879f11b21b1c3fd82e30ee23e843f345fd8bfa3d6a3ebc6810d7622642388459063a0c6c8e1874f091e0f14312907b0d961e9c449819b0fd61cce8c4870d2286316c2ad88e08d031aec3eb819b0d02067c3994681863a0c6c44c91c30f4e11c42e08c5b0c961fbc17986808e671aec336873311320c7418d88d90d8e470c3a7861b0b4a1f8c3c587ce8fc7212489488a68faf1ccc18d831d1132116423886250dda1e7c46c86c723861d3c46188f305c61352399c6bb113211c422c831d0636470c3a7848f0c4a1bb43cf88d90d8e487c39981870fae3e84435831b063a226422c84710c4a1ccc35d91c30e9e123c17c887b033e1f3a3ebc7e30ff60be43eb47e383361aea3ebc89908b21aec238831d0636470c3a7848f0c4a21ec3eb47338d76487c44c831d063611c48e187a705660b6c171864b10aa170440990eb11b51bae179873280a709b40b780528d7723743f187f311320c7418d91c30f4e47cc22c862508e241ec176870505aa0c4430288ad0d761baa3f1c89908e2116418e831b23861d3c24783c50d961e9c3f191890e1a450c62d855b10f22386068814f0b821fda46ec19910fe22642388459063a0c6c8e1874f091e236436391db020e1f3a3e9c41f11951f0e44c87c3083e1f4a46cc89908b20c7418d862508e210c2434c69d1b0219023ebc19f0fad1cde6c288688d8322ec42683f7913244a409e86c10e6e0fda46ac5db0ba209da467c3db14f916e61f08d18888718a422185b9089e14e47cb427184aa0aa413848cd8a9e190a3b0c3930a9a1d82464c5fd0c6522a624188a8918b1e8c39948bf81162d340428028917b175c20b48b9878e123a45ac3c50fef10fc65247338c9a192c2ad85c10e651fae3fb87ea9107220c20f8876916305cc900483d8b7e20f2457c47308ae0bac8fc48ad8022002418e831b05d61bec420870302ae0a1418847f7883e1fda449c8d7083e22ea375c31d06361bac44943f7862e0c7422983f691570aac156886100fa2132454c67d0cb12296125883c913f0c7418d847320f5222e336865f1115226e1868fda91330b644724887863a0c6c24688870e9a0ad437d4887863a0c6c1d582b720f51216241848485b3068c16c887e90d7066c3f3474b8f321afc829874b1eb511be23b904a85b322b4237889910d60f2416c4871a1ea055a41cc2bf0c8d1f8618586468d03177c3f043f98b160fe2237c46f033a1fca237c46f0d0220e216cc3170636377c23182d8907323e41e8883911a521ae0d087ce90830c7418d84310d9e064241cc47505f220de36c80d10326062436685c10f5641941e88733a16e3ffa24dc2d723b911be43888f3113e0684237849b106e19941758623063a0c6c23286fb0dd6225c35e86cb0e661f4a41bc623063a0c6c23286fb0dd61af436587cf20ce35d42df8832893723cc23781a1113e0bac311831d0636126c3ed84650df61bac35e86cb0e67476c07c8192893721c4479846f113e0d44244886b05ae188c18e831b0dd6226c399889288df11d447c81a1113e0bac237849b0d1616fc21a882d0f8e092c41c482d8bae3e7224dc49b106e38bc15585bf105a092c3e7482d90723f6441648378fa616fc125884089371f742df87c3049620da237c6650342227c175846f11a6230c3e7824b11de20f47178729055621a2237c49d093611bc46983db1f3a221c89e839302e61a9420284e5238122867aa86cd0e061eac8ee860522e9227e0d1887e9137188c18e831b0df61bac3cb87a71f0217f462d489785ae188c18e831b0df61c0c3cb91dd0c163e02449c2eb095e129c3d386cb0e0a316c0c890b323b9221e7ff86511f3922062f5841690f70c7418d84310d9e1b1c0c980fb030d21c618b831910e2119c23c88d31af644f46bc8eef0eba05940ae8339072a00a2438c319062e3d24777486f826621b6048817a90d7119447948638606074411e82c303ed21767a98c2090b33d543d1878690a71e2c427cf930b1d20fe230832e906311f4875482986360c74375482588d245847cb48218606466a40ec2ed05ae3a3422b83110c0a182c76591f2901f11c42398a0e901b10a4247847108e628a420f8a0e8f17115419743218cca0c82399c4270e661e2a0b4c53702d1202e28086150a492026847863e88870afc221865a8917115c245845c900f0f6c23e81da900b074c077823e8a1735744fc429780ce00f4273850a85230a5c14882ce8cff048c02b867e8d0f015c04d8686900718dc089480184be46323ffc4dd225d1ff60bf83891ee50c261768471061101e618181fb047607743138079071205fc8e740798c4e0c0c0fd8f731f7601e23fcc0d1029e3e6a3fac47f0bae197c18586588fe304f425147e588fe1f923f6c5df229d08c61688230842f000410b47e982fa3e92157c363055d1f960b38a008fbf0c0c669475788ce1d5a3eec4670d151ce623587388e7f0bec39f42cb857a0b2a36dc0010db518063328600838b13740e247d985c6349a2dcc627198508c615382308a23) (q (ReplayFast.packedGroup 6 0x1437e4443800a1a32218c0050d05103e79791611df10fde24e8f0c87eb19942df43a38796306208cc11901f2041c6ee437b84b23162117c1d1045e0344358431b89060c6a18ec65f17560c6e32c85cf0a250c667948f910ec50c5e2ea8612860f1c0c3a6879706220b663aa860b1ebd0a2617c86251eaa1e8c14486f8856f09640fb42b588ca1af43cb816f0da90ace23182f90f0a2bcc8ed40098d961e9c62d91430b82053c0134005800a002446981991b8222943e7418381564272004c00910fd03ee1ed848081bb1af43a687970ee23e842474075860e17ac4544005800a1fca004c00503361fca002c89908b20014004889e80a7023c08f4005913211cc22c831d06360014029862305c610c437688290d8e1e7c3a78f5b0f2a230a006c4db0c81001600280098c46014a002c89908b211cc0068009000a0acc1718841029e236c039c3db08fe104a002c00506360c7444c845908e61bb43cf85430daa014e00488f2800b226422c847306360c74376879f07ca002400286d511e5001644c845908e60c6c18e84310d8e061c05588290e9e123c00483a31166001443a807305ea20cc7b788171952014a039c89908b211cc414874f091e21ec029c19f0f7d001618d831d1132116423986ed0f3e3d6c414874f091e10c436381870746061434a86cf096212bc00284a7094a12b417588af0622225c029400d80122264239800d08b20c7418d89030c460b8c21886ed10521b1c3cf874f030e123c7d088b68013037403983db08d6002407d847f00ea1a64391844280eb0a0c208401188d63e5a004c00d11f2060c17580dd00e601d415a80091eaa1c0c51b83810fca0042004c89908e6116415a8009091e0f1406e847f05d601cc2488193029e034482586510779004623582c510850026175807307ca226422c8011001200143a6874f0eb23d5435f86950922061451b838110e204fa15ac65f11dd060e06e807308d603ec3e8887e81f7003447c407588d6003416a82db00ea198c162885680eb11ac162884480e7226422c818301f601cc15a82d500e903ee0c1889908b20adc175807586f6227a039c18301ba2264239818b08b20b6418b831900e60dec18781a707ea02442fe848f078a01d41fb814f081e21046a8838d0c2a136c07d86a50ca23d321fbc89908b20b640c5818300e60dec18783f5034e02441fb8fef03090fde44c847308b203740c1807306f60fd42fe848f078a1af47aa819301a23e6a03ac0dd113211cc03a86bd1eaa3d2c0c840759132116416c818b030601cc1bd830f07ea069c048818502661d7c16c818b030601cc1bd830f034e0fd40488d3700e90fd61fa800d1132228c448865f083e227203ac18300e60fd40c582d906f60c3c0d380f5113211cc0068459095e0c5c0048005094e210403a8d6d1a0218142e581770f1a455c635407581ea01d401f8091067d01d603a915087eb003444c841d0846232c32f88c680eb00342578009000a129c18c83511b1e31c43028075210e172a1bdc00d1132222c441866301f501ce44c845908e612343a786bf030a04cc0c387590d2a42f40a78819030603740c582d90d02069c35b865f11de01cc43b8381146e217c425830721a901ce44c847308b201cc443887e80e7062c16c81a701ea21fc44c847308b212343a78735063a0c5c1fa86090b020fdc35f818502661d6434a87530e4e0044004800506320e040ab86b90d3e01cc1bd85fd10b645a442345fd8e9e1afc3a68f550bf91ade00688110d53023c0bd4681801a198c0cf80f90fb5060e44c8459030636f444f418381ba22642398459062e0c7418c831b0d0210c441486cf0d8e1d3c24783c51dee060c2fe887f033e1aa435b82b310821fe40c946b7913211cc22c88290e9e123c18d831d08621b1c08381868d5300343e186670fb517f60c5889905b20c3c2488493034e08ae0a7886e83070cf48b084e50c7903ee00688990fa623fa06ec899063208ac06e88930bfa197c6ca818301f608ac44c80dd08e6116418e831b086220a4367874f091e1aa4175849110f6053c3e3817b0122023c8fe46a9913211cc22c88290e9e123c0c1822b01ba224c2fe865f10f2067c3e3887b05e21cda0c1c22b1132037444985fd0cbe11cc22c831d06360ad416a843110f21b3c0cf87c70d4220f207dc22b1132037444985fd0cbe11cc22c831d063604cc35482b3056a0b54218882910f21b3c363874f033e064c0c1848f01f61f1a354c133113211cc22c831d0636061435e86fb0d030c646ca40dd8d0203744774681801a1f1446f422b81ba22640068459113e237c46b865f1b79037644c847308b20c5c18e85fb01ba224c44f848d056a1d3c3ac86bf0e6a1a540c2813304561b0443c88bb07020fd4430858122d117f600688de845722642fd80dd08b2224c44f822b001a198c46f422b9132224c6de40dd913211cc22c80dd10f20b5417588ab0622427444387030e12108c7aa8701112a064c24780fb0f8e02443af40dd88d6003424288de801b226422c8011001a002418e831b0c4a11c48e188d90f4e1b2c3a7848f0d761a043eb85fd0f16462417c870d2286316c0a785c10f62235c1d4886102ae0bec03e82a10d6e213412986a905b61bfc43d822b01b91ec618e831b1132470c3d3878b18b617043659143029e462423884590e9e) (ReplayFast.packedGroup 6 0xbdc90084350c26105c2eb84fb0ab61d241e58847170230941848c268e931f8c90084350c2613ec20b85d707c611f4307874889f748046e887fb011a13ea393c47d1e921c9a3a4c351204e15b401885bd03fe37548c88621005a1d241c1817b0f52086a3a4ceb11e361db47634655891219540b3868f1f7e105a32ac47d091221fc33d867d10aa480420b8435088a11241f083e30bce19545d48651078636ac303879d0d4a190c05284d90e921c9a43fc48910aa105c43d85d70cf121562448161034d1a162d088cc85ef122491783d505ee1a1479981a7140a3704425468589120bdc33d83d5034e058424ac417067b194470442f7a45e12241ea82f7034e14546e081611e66116420b8e090b82409c43f833d1d990d1e153834685ef12240d381610d1e48bc24483d5034e12540b088bd1b82116417b8e9502f21a147158ef9082e170430a885510fd0bde0b088bd1b8248bc22c877d0b820bdc43fc8831792092c59b449582c21a3c09981611b821254757877d0c22185476c817b1e623cb47d490391d8912560b088bd1b82125422c887f05ef107417b8bdb04962d0a43fc87f110711c47c1888c90ff2dfc09e8c0290f3145c30b887890f711f43079201082e10d430885db10f3181c32142f788e2123c3a687a30c9645d417b487782ce220243acec505023b62438c959064e256a437c38d070e136c1a2486b83fe086a3c8c62903f61e42430c2eb243100367ff8387001a0e3237ec6fd123d217e3038cf50bf1216e6d586a490af0f549178f32889b11cc226485586e23cb2426cff108351c9e704841307aa0f8c393484b8496212420f8b3e8e871d0c505484984962d3a423c3cb179d211613284bf03d1210e4b0841f12b92106176874d1b1a1d6241fc43521b920f62a082769067244c20f8916905312d4280881b868a0e2a40bc749071517fe12c85ed0bfd204e59f841f169d20461f08f7485ef0bdc59047fb81da1fe61f192008fe7145c28e82768fdf42b430e47eb883a10a23f4c5d10c0d1f9e2ef8ba8865b48046e8832d1fe11f8e2ed84168fb7374490044979eaa1e8c8a1849718b51f5e1258b3a8fa7059c88e47d184962d4a3e7c3e11f391f1e39a92008f870b44576473582ca1cd23dfc45508a6304a3dec24b16a11ec62a785ba8f2b42f40a7888f0b8210fc8ad855b103203448d1478d84be1e723c5cc35083a30323bad1bb173d1d564f5841f13e11d4e12589c28e8716442c389d28e6f0f1c7ea473582ba00a2393c08707151bf61538920874713040a9898b0d061bcc722845909120e8c904848f0e9a3d5450986a116891bce0a984c118f51a0e0cd81528983041c0a9866f1876130408381531316198c22c819b1602311450986832351130608381530cc619bc4c58313098207ec001819b0de62e1c5088c3f13c21af42c78c168de7000c33686630cde1bcc22c92090746123c3a6874f0d7e1bf458689cd10a627fa37ecc1b0b1e2e2a379ca13188a2e2462086f3176113060a98313020e19b4331866f1316066c26046ed883e2062260cc3b24120e8c22c8a13091e30643a6874f1eaa1e8c35f86a10b1e2d1c5a48b1d0752130459246cf89fe07d21d1c3a318751a660e886768d03077c26441538d9e1a6408386271316054c3f08c4518320bb43768c410dca1a0415682ab171203345d846ed8fc23114234866b1bbe1af47aa819d14261c340688a8b0d02184c2b48d1c8d9f1b3c4f6815313161a640838681179a1f845f28a8b0dda15e45cd8a1518b61e9c35f858f035e2daa376ca8b0fc22f94234866b0f06184c5b5856903aa08fc068870d0d961afc2c746cf833a1a620f1cbab0781057e12c87e921ce057c18281e30f791a6661d898b0d322f7c1d18459188a11c4247874f0d7e377c60c46b189de090234cc98b02a62f7c34c8d050d611a6622c86988d83048c35dc15700271ae400946b78cbe0c5a358c24d16011a362e785568c0f153c303468385f247fa083c10718850fd655184c4820f262c08383f503461a063418b0087eb041c0d183f48c1311940aa8c5a87eb054c083898b151606741fa8bdf1882284c2328609188a05542bc845b17611826175898b03f6306405b86e50ed60ab42a1916f1ab22e221fac19d151608745ef82d711a2284c23283f5188a15e40aa8bb118b646246ce85c70b92297c7c0853109a212920a9c6811315041e61d868d1316182435886b7020e0e8c0a94107a3aa284c0838c448d6f066c34646b1968a0924580460998761a344c586b103361822358c68d1316066c5a28a1308ae0bd48ff90671831041e239845705f247fc3b8810701f24782346c68d034d1a7e16b90c323b91a6608c8a128d2f419c7c9883e8d1b262c3408683160230ec3438d05188a20fc60c46879b661d3a341c24d17bd1a065a2824b17bd19fe16d81868cb3186c20c86208c1722fc8e641539316066c0a984731425054e22b8a13091e1d3c1718c41236a1afc3cc863306321d0c40d90530b022ac4099916915860bc4062815102a6129c70a460988ae0e8c6d98a130e9e39fa302c457091e3e4421545fd85c20c622e5d09f20cd157605b80b515d5144e23986970d4113e62798571094b15743ba84a4896718ac7dd44b18d7a377a002c0050cfd12be0028686895b001425944a7800a13e2009c0050025003e002800e894b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c33682fd000607ec23e80430656339c25a85db100e140c17f404381d611f40fd85690ac6183c13b8495008605ec89e81750f51010e02187348f6b07ec84987b48fcf0f548b882fd03f61f9c89144d58d963d5435f87990e9a1352425c9a70a2647a422647fb8c2a105a3f7c0070cce19b4020819b245e18423f3c1651f351dfe4e080c51645184622c89a70a2629245258697148501060008007008218443bec0030cda1d040d890128e830bf40fd8f6f006a12542a882cf098614dc29f832b04ca3d1430bc1ed02ba05ea308c1fb106a0ccc17e8003000219b40648fc30362404406382cf004642b450d40c985fa07ec7b784950192154228fc19b22f22edc0d781f5029a01ac116817b00560c4c3be82ce82eb05fc7d940418c2207cc308851f0c2a185c2448007000219b40cd8041212e45e423e803506820c4c0d7874102ea412a3a0d179176e11b40a6817b08fa45e40b38fcf0e6a06bc1ca80a3885a113a020c6110c2a105c020848907aa046c308851f0c2e05cc84184068083122400383d502360004336846d014605ec020909b004608560d7814c8147001c189811b0e26059c0d781b100560854063842d014641a2308c0070cda00040cd8611212e2edc01a87411ff606bc10d849503da154439e84c304ca0c4c6d54741806a066c5db81b1035e07d4116806b06261dfc1674611800e12240d883d50fde1f9c0bc81770e8218448f7474187b6187441f85a78b4e1d023f3c007062606bc003848907aa1fbc0d880010cda199c4259011158a008c0fe82cf0fce06cc3fd484b83661fec46a81ff0bd11fee30e85bd20be0ef23f7c1b1000206bc0fa811b0dce1c4c10a80c706260b3c011877f8efa05ec0a687ed203a105a3bec16721be1fba1becff706f91c5638a8e0302063902391ce3301fa3a0a38ac0fd01f237ca350cf871baa1a3e27388d48cab125410d81690aa117a610d8031077915f60b6856c8acb17dc03484168a57291428989a6892b138c10d44818aee452a216c4470afa0b3a19ec3e10afa36ac13b431787962cea148c16b06460a4217fca690c39065e30a850317ba105a0bec80f091e1d347aa86a1141105861e58a7e819f090c15d82230bae033a076c5650e45033e5d58869062d001e0be8006805b2fa420f8bd4800f12240d380ed032e001c01680cf140a215a0afc2e305fd03b6003896d0912069c0af8459000e211c016872f02c212040dd852b01da0b946e8855b193a2fb20afc48902bd0cbe5ed841f17e10bfe3d387150f550b1623582c4832f21fc244802d034e0bfc0cb4309861213ba196c6070f75001e0be800681d314041c6400781d212240d3802d065a3704003432d834e05841ea80cf240219f433d82ff082e10d41f08cc90bce217a0cbc1610e5e06ec295400781d212240d3802d000e033c0d381610cf60cf43be400781d212240d38161000e00b44b8922f1e663abc214867b0eb243240cb86950d1e3ed443a88711df10656389821a81d31224016815f034e0584397800708b206541ea80e9065a264a0cac007091200b40af81a702c21cbc0ca86551f3603a607480870bd106560b0848910f619e20afc77f034d03ee1258a44800f12240d380fb0912001c0d3413f85da0b9c4f34119885a1d8a003cdc108b2046416a8489065e065433d815f0e9e1d6435f869523b6124c42480b30702058401682670912033c1ea922f1d62048c00386b50d5e04fc20f8856832b0cbc16a802d219206543a787590d7e1a546ef884907022eb20cac32f0912226c01681950ff60f149178495019d1fee4258428865f0cbc3a786bf1bbe1f5a197c77f02bf11641258b3b065e2d4a067c1610902033c223891d02be06d43fd45e9832a17a40bd43f387e61872449c14f04dd22462f582a2911b116408c488b87b611ac2d187391d423f4a443c43507c218fc3d88f9690bb137429248558796217240bc04320251db63a688b88ec30f2c28945158a2a26223a4c98f0dfb21245f4430588d60f6c23e85e10bce1944303876105ef0ac4321402d805a05f624480fb034d00b6244802d0e9205f40d38161060a033a0bec489005a1d240be867b05ee47243b683c5131e205c24a91c908b212340b386fc902f10b4239890b07f2244a3b6c2f7005a12248e4867b085221543b6841682fb19f433d817d02c20bfc240889b082e10d41f083e301d2179c2f58ba90c0e021c6d586430d4a136440b474985ee00b43a4897110ad220e874899490af122442b476d8bd61bf23a4c489034e00b4244867b05ee25c40b084170ca217ac37e84290e4f0f1470446fd8e9e1d6435f86950d1e1bf4894894c8dfb44a44a984c512951a3e4b58985098a2572016c489005a069a28ac95721d22662016c68f22e211f4307887f05ee14546e0816109021f8c20b8749086a11141f183c50c263ffc1dd896d204e03a42de80871baa0e3437e802c8d1f21fc17b8655891248bc1ea89732476260a27dc951130643a44c8430d8c8610d4900430982fe444a17bc48905ee0c240d3830582ce105c2f6920107c61a3c182891d0a5603a418681b10e4e1374293430d811a0c14664904d070d0c2632a82f709120c2442a81a7019f48041f08417019e3dd42f88dd10a0203a439340cfa4020f8422280cf11360c3466487fb011a0032184c489034e370432a88550fc6) (ReplayFast.packedGroup 6 0x409c82f828d0a4a3dd404a8f9d0c62105c1ed83c50daf053c0be8722885b001c05191830859065628383a1032a07aa2bdc41710224802216c42d0082417c7ba9051008210b482f8f750146122413a83d51f3a0e2c1ed8f48885b001c0518c7a876b0bec259427584ea04240808e0281a70354069844286670f147cd430988fa0ed418440a3800e028c17e81fb008212247f1842d02ce12cc236833309ce181c39486728667028c003842d03f620d4199816708da3f8c17e84b30006010424486d70ce6189c303908b198220fc321442d800e028c2bd84e70e823f8c17e81fb0082122433986270f3a18e4131c00303f60bf4216847d089e0ed41958263202600645d4841084c703bc075847d00060bf40fd87e909de1df439a826303aa477a2bdc00701460bf40fd8fe3091201043a086730f3a406c1998507000610b423e856310521c4c89181b304ee15ec20848298c4e406c19985071ede18e437b844f075a046a3a0c007014620a47f187910cc618a4001903f219a03ac5d48019018e1d02414c0070dae028a236c1df08d91fa600c81b1108917fe2c58a0c82fb1164406817d0e9a107c7aa85fe8ebb189c3ae477f88fa105c20987db05261424224906c8ebb11ac3ae417d82fa1dfa2ffc5ff22862882295c2f108990bce303821a8147028c003819b05e60f143e4852a8f97140420b4725871a0e1c26d8fe685e7001c179847d0a2e018c0cd8177205240047ef46038796309402a858718250bce39285170c06028c0b080d10082001c0cd838d070e1f243e5816705e51f2e26d8fe71c111c9600383130c06028c020847d071a0e1c81090a88c0748bc05186030f521c9406885138f92212a179c9a70a26113452582f314811c96003866301461f2c051800703362a04295460398ca180c32ac1771f35180e632922f00821fa4051852d0e4a1d6c3d487c9134e195428986031f92292a3f4cc65245e001c3ad80a3008214b4392866315021ea432a860d23f51d6e73680fd1c251c9671680fd1cf91c3e0cd8ff28cab291c28989a88bff28a42898b548147001c0208489062617fc0518063033605dc7fd8fdf0bee00d40d781ed0caa12cc15188810bda181c3394655885a48022f8c60708db17b415140a38bfe001c051819b22f20f6c18992011f3a01a439a8fdf030206bc0978216867b0f842f840a38bfe001c2448655033645e45db9097006a1c940cd847d22f20c4c19e80691fbe06bc00080a30c7211b219ed201082e1c3c414833d03e919562ff8007008212240cd865481471cd47e780a7014519565db917907aa1954392c167042b08540bd465588fa1d6c035806903b619545f087248eb71fa481485070ca9100e7fa875b0c8500ee01f803b08050196032913c90030f5428b45ff8bfe2004434c3db0f5f059c90045ff8a2e001c0208489100221a463285bb82ce0c4c9008047082e10d4223844907c2374429085eb0bfe16ec3d786430ce50a8616181ff0542179413b487b8ada09dc8d185e5216d1f3e23e8f7f0bd61f3c320426187c20982434c09518c92006003804106470c4c400816502ba00040d781b100560c8c167842d025e3e7219ec521035e0cf2400c417240241846e847ff8a420d120b5c16b10011fa60f587248a2f11f41de83bb216e0e4c28b42618bca0982271c4e30a6e1544331856c8e4b21740fa465583ea184626e83fc8bd30c8c08245178a0a402a17fc3e3064610b2020c0070082391417f44e7902e3dba1bec09523310cb65d58613086e1fa42ca863b10790bfe0208007062a0af417f848908fa0df427385e90a2e183c196860711d517a61ea886889cf0df40208007062a0af4244819b05fe2eac291851907aa184c27390970436153431d88d50c35139e3cd861286fb001c17f921f00820c5415e8f490912066c392861f0c423fdc2ed82830b4a181c660821b049e425c1ea879a85ff01040038315057a0aec0cd847d05fe0df41ed8b27227a3e7486f81770ffe466443f915d0ca90df602082ff000e1844291837c85ff12241ea82fe86fb06bc1be42ff8082001c18a82bd0576066c17f8807164e139c434887f0c42165c66085370779139e0208007062a11f417f8807057a066c33384e7212e125410d887b00623d32273c041000e0c5423e82bd0cce139c2f442ff8082001c18a82bd0336199c17f847d112a425c8bc8bb7043606bc0a680311c7240a244ac5e908fa139e0d880c7072a0eea1bec62109ce0df243fd09722f245523f4c63d0fd2186a434c87110d121ee46a85970c351a3e30f868f0c410fb643d83ed07de05e474b487b9dfe05e41f88e8e90e3176c77348698c363e7426c84450a52217e27f8ffe90af112419e47259756187c7fb85db11aa181c30981ff0e49076e035806303e9010600381db00811df68a98f6e83b71df406482fd000645c440b847d0c1e07ec01a8495085a164c0ed8ce68efb0324000877c819319b406487130666406c28382fd03f611f42b1860f22e209dc0d991228fdf1d3c3cc87e78daa288a3d4c19b000d010602080070cda1846333819b05fd12d6238847314490bfe0b08610808301042918095008d05d625a910e808f07d4021c47d07163d241ed913d21be3e72020c007091201043f782fd0f6a1f9c02185df02ce324c0bd804709dd010e2448007000201043f782fd0f6a)) (q (ReplayFast.packedGroup 6 0x9d6438852c83c7197c0f1426586061a62131c483063907b60f68296827f0bac09f424580060e8a11bc1fb106908b607a8fe2844b11f4857421785aa1dca10ac2eb0da10816171876e83df13bc12241598cbe0562063c3bd018e141431841eb85d20bb417589c483b70ba417589c283af053c36441c58d8a0ea20cbc45905aa0eaa0cac29d0e0905f63d386cb0e65058617c816082db11f4426416188fa3d543d18193032203440a783bd1fe2156c327841a82b3168434e412f87a60ef2067c65f019d03261e9851680b72cb4021c24915ad01062cc85a904ed007e1cb8204800f013c1268aa68007001c00f82fd062a010c003801f05fa07ec07984b300b6059c236848908fa0104339860709ce007c0fd8835000e059c236800305fa12cc3038cc106190106003801f0086059c00180410cda177c82584fa80b7007c3948043800e04bc00f800303361224064867300b6406c2b4856300860f6c23582b1080a028e0b986c88087010422c80430145016e31382fd03f6139c2a18639009a098c3ce4043803e0104003901b0ab6010c41988430db20f14152404380b6010a064c47d000e007c00182fd03f6010433684fb07b6201c06484e70a86056402682cf087243420acc0ef01d60e74273800302b2273c80990ad23cd056600182fd03f612542a884c30ac60994195861719cd04be003801f000645bc2b590cd207e139c19585e10a8601343c88f45025e07b40bd40f38dce3dca053cdaf0e9d028e4cb898912ae09c44b2404785c60c62021c9172376243200fc041003e24aa018c03f0689007e02180d1003e001c0cd9179062a116415e82bf05ca00c40239097046e086c0e283db08fa010486880a7086e0892023c031000e007c0cd831506020b94020845900862edc8bc847d01a2460c05383c5008e025410a838d00d23f7c2169028808f25c40234031800e007c0cd831506020b9415e804108b2010c06880a3212e086c24a80310aa20e4c11280a7889a2452051d097043615343478519085a0cb2023c95f132646ec4c74043808e001c00f918300820c540be845905ca0c042ad8fed1f3a18c40d783db110e0f140214047808e001c00f91830a461a847fb84b703fe0e4c8d1819506f901ae316903c808f12241ea8655000e007c2448315057e0c041ea847d052a1e6c7f8902720be15f40b6831f0d9d010e64e8514803f001c24487a9003e0bec02391790086028c035802b0002307c1488416814702540fa91990366146c0538673212e03ca021c7a9008e001c00f82fb0912000402181d900d608b47ef85f700561254259908b0742181c0f681ef017e19cc8a7851e8087011c003801f05f61ea4244804300c63fec0bb90c70bee125420585ed0bd603cc3394043803e07d40d98042808f028c02340a788fa3dfc2f18640808f001c00f80a702b20bec02385210f9e059c3bf40c7a222031a0acc001245e12241ea801f014e075c0ec800705f61ea402081af036606c4015829105420ed484583bd0b6e156c9038459091e453c3a6874f13061e8c35f8159231244a44ab4159a252242a053c007003e12240fa81b3014e010a079c0f30bca09dc303886a81e719dc87682f2814f07d428d9199036611f43e7867310f607fc1c9816904361b9c3ae85ba8087202c863401f8f52001c0218bb7003e01ac7ef81eb005606bc25f82650626085a00fc01f012a001c02187a900c606bc07980a71fbe00ac23e8bb701a2010424483d5032e40a425f921d0ab600c4132866d0eba085c744897105ca456c40c891a803f1ea40219179000e12240fa81b3035e05848cc851b003e0ebc0ac867303b601a4900831310ad076e000847d1fbe00ac30386390ddd0566180885702b1007e3d4804308fa001c0cb80691c721b2400f41979fbe138c8144161835e06cc3d4804308fa45e4003880b0aca3dcc20b8411062601a417f40438086028e04a80a282b311fc20884130d4a059402c812f10b5031e23e83bd0f363fc42be40438146001c0638323032e010a063c0070146466419140a389122002020c0070082028c7224041808203440ac80070146066c146918702c1010600380a32306066c14691870082468c2228437072a076c56280c7213609d402283c52402470436b41db8e2a05dc90041c58d921d74053873482fb468c2228395240206c439a4159814606bc0ac817702f202540e281ed09120f549178ec71d623ce46b0902f1d310566003819b01460c5415e8537212e125410d9179230605f40fa81db03d603cc25e80a71fc605642a8875d103505f6003819b01460c5415e8537212e086c5db917905ca11f414691870082056428d857b02fa0f14289417d8a8603448c1819b096a15342e68215029e05f22bdce330206398225ac459096a11343f7848e82b312241ea81588a6f001c051831505760a3429b817702f20214045918d00520e548d14537851a028c38a91a3072a06c406345139ffe40a4222806924010cf619e841687671f2c293416182c2144a146c28d0146010400383b3033645e411b85370e1e018c7fd85f71fbe12548858385068a05dc3644537800e0104051828d046e066c8bc83b30e4a404c0acd22f02b108de8c18237033645e418a82bd0602404c10d842d03ea05dc2bd442d8a6e13fc2b6428d800e028c18a8301085a13fc8c1819b0082) (ReplayFast.packedGroup 6 0x9c2f1caa703962cea16cc2d9169d15962398457014e123216cc5e1004e270c239845710762cb417582d7060e0c647aa84910326129c35f86c70e0a1d3c3d082d90935129e02b84a70309009e2f0856513862d44013819f10260b142608744804f067c013824508e625148db8aa4804f00945a782c5033e1164239848d0e9e1afc3a68f550006178c17c91bb111e1c348a185c100ae053c0138b231056102455045eb88e63d5489b84910326427425181510bd5102616f9211015e061401984088acb2d142f089c316a20b1440985648bdb059c2c2c5ed082d15962fb82c508e62ce4246874d0e9e3d5435f883b165a2cec5a982eb1bb212442c28565017602c48ad8c8d000a1b8438b45f7858a204c1628b39219211cc24687590d2a2cb45a784c516510dee1bd874e8bd700cc25745e3929246dc55545e18332066c2e1c5c3000d176643a8eae8bab0f2c8da45c9848e2c422e1c00302a516ee57c841d15c916e658c91b9133116de1818dca8033006400a81708b5338b48b983611c41168631380791ec6038c3fe40c787a6031a092c12505f211d432581570b861b7c35a457d8f4e1b2c3c3455f81123fd229dc0df237d097e12f814322b1147e22f87f08097012c0cf8be6898f137429390990a021cfa09dc123027612ba204c1370d7509b631f8f9709be131a025c30f0095099615d82c304ba09ca072c6250f461be462d85c30721012e60e804b17cd027607280288097066450c804b08120994136820911c6312454982d708c215e45da8d9d0c6a3d6c0d78545013a2e32136cc4903962c1a132c04b0c8a102433c85a904ca2a4c2318c49169631842568f8114be1dc48298581074a06bc6ea8b8d1f6a09b476942659526118c6248c4709a60992204c40917cd10ee2cc87e30c0e480421a922088132a4c0cc804b011e102421d843914322ed423a846305aa06bc5c682a70946095410a44cd9eaa12d6257819288770bb40cc8b07143202f423a846324221af47aa91430326053c0688d4f05662ed2204c199009610242d48a19169612d45da8c3b035e10ec5c644b5997a06bc5c684ad0b0a44a40998c2f08d6168c7e9840507ba181a21dc7c3092e1c0a204c1990b52238c50c8b4b188e15f4132c1af1719098e0fd8f6f061618a46b381bd0812159c2b084cd087617e20ffc65f04c506e62358643096a07fc70341638bb2058c6088b4d04ca208406f81b900510ebe1e98091216e147a15ec141028e00a212ac14f1fdd078e32f87bb0b4a15340f1861a84530f6c1d740cf8aae4652025cbe7019e0af46258463033245b412a8a1903b631242af8bb5187645b45a5804b188e088c114853b1719012e23182ab09a638bc10b8785171a30bc2c080ab07b6052c20381fd00961f1a2afcc491b0a131c62384d3037a2e3229dc599060b06f43204255a2da066433e8a191696312461d9171176a16dc114c62305aa095415387c321d21c0c617889304510af62d48c4b14662bfc0e58c48819f2f9c61d82bd0b42312c23e80cf060a03b42dd8c2f188e2ed41388b8d0b5e14ec32b85e10d4a181c7e6453b8abe14ec32086a50b7116ee008854d0b990c160678c47176a131438286bf060a30bc89485b7998e2e320fec1fd22f50c1623e830521d5168661d82bd0b42312c5da819919b6197c5838c470b5b0aac63a457f836a00a20acc5d70446056430c90c10c790af65f382bd1fb2312a15ed171033219ec3f290c9188e28646178b8d055a44a47b3878e84c72eac2ea82630d6e0aec2bf8fcd057a18f22bfc4350a9a181c31d81e30afd16865838c4b0b7e16820d6c1ab035a1be22d4cb070b432d2c1238be68b2f06ec014459590ca126a119c7a31eaa27843b28233077912b642c86bc846311d40b041c9991a2c3435e409d85ae087415387c30eee1c0c0e48f55051208c4386809d0b921a24256427f84fe2aca2bec46305d20ab4559878509461c0c05d80b11eaa1e8c29b456588c6476a29bd1430e1a316c09180db0b8a1aea28fc7251ffd14661e8838687eb17141fa45178b260ef2289c6371976181a288c1fb06061e32282d1d305821c6a253c123094d13ee2c482ad042d139e332919e8643175c19044e385da40648c4869f0d96480a261c14f08dd12fe05b82b289770c5c4a144b58b3616b428844b392b602d455f448b840200a203dc2471371001e003807a845f0c041178e44837306e42ab42ef8a9e18dc2a682ef201e1442196c201065911361618278887307ec3ef442d991a24ca041c0e50106047a20dc4891465102e15a82d71b3a0a2410686d4859b12ec16680cc88070b5c17684711d1a207418387050f461e6446491f2838b07141c043d58cda45f21dac97d23522bba1d7c46b238a00421d1c8070b2d079e1f081e68743485c09cc139026a12ba1cbc3cb0c090df67068276865b0c0c802432b81be0c8e0718028812707440499198863f368406e412f81ce04ba18ec0e700f10376171845501b90c4e4f0911e85071074245416d85ea064c0c880d1029e0ef43cd828302d90c360a7922685ff30048948b7c85f7231435e42f3932210ac49c42e587a63e6a037c11f00de0e2215ec59504ed0ac66468ac6854b0f1c60642a1991a24e214bc3cb13250a5605b80bd127d0126024840285230f6c443428d80aa263a02dc037217d001e02d80f5000d))) (q (q (ReplayFast.packedGroup 6 0x17d406285d306661f24907880d0e9a1d3c3d186bf0d9e1a748da86e6818b2a0c20f8a8c80331b143e482bd028205ec90781e100320b142fa82c9029e03141e28c83070e48ba062c80d018a1d3424b8a668593268420f89a880331b1400c41e182f6122403e81671906069c26381e0857b12240a0820705fa1b7a14dc2cf03d1081e24486c5034d006600c81c30576096c34041e1839e0e2c368414784b2422419682bc82831b1424481410422069a0a0c4ab061609241038141028e05cc2df856b219a174c751848b047e0b0c0f087db19a20cdc6874207849212ac362830b02f615ac866829b09aa08f416182c921f6070c10380188d0300640b881c31c7201b485a44ab84b24224314832d057a43ec255402b8aae0c2c314802b0d0208fa255d0cd005612aa2fad20f0dae17d43a6874f0f461afc367869d236e1b9e51f83a914591b3e3678a3a8dbf19cc18a46d7924e46dc51a432d83020cb2362c1990d891b468fe8923236e28c2367d1b912591b160cd8dc102a51aee046817a885b10b44b446b7945e28b42628a3a8d432b4c20f8ad88d3b24bc1d48920896702dc2594505923646a44df437b9f620b3e284841685832c4c56391bb161d0a1e51289e32376288205fc5670bce02fa103c30b0c520dec58582cf0d4a081c05f408181020a1a157d0ef0e9d073e8e9850505820abc0e746998cbe1eea1afc35f1e39122e24591228d1f06dc165452185be11640c2451b8a36148413b46778b66167c2c944d5a19a0a6c8d0437b858609742ab823c83eb075428d81f4867b1dc4908893c85430cf42094249891225ba041c3d30105036e021837b004e010c0018b010492067c4c5404f962a013c8dd8aca808f2c640238b16804b072c646899501b6261a001c0270cee010c26a80250542067c00142a1833e11543b082a113261a2624b86bc804b009c26a84550cee1d840218025033e0bce00182f31ef20a82087c10f0d7e1e6464686d5127919de02180270bc2067c0018915049226e2023c04715f91356021819f09a9195e20f841d1811193e2118ae089ab13540138459000625f41dac4731aea1b2c35f83b489ab010c01385e1033e135231ecd5d236e11c44078587145117de510841f141113560018911049226ca25dcd5d1442161c504443b8876107c20e8bf8887730542118bf4875f26044bf831912f50e56171839481b73e4c3b140d985c61352027cafb083e2c52021c027075e036401385e100860ba42fb8473009e036c0d7917114fe298454c82d50c4603746d78f550e0a064c248878f043e42ea06dc5e1004e0364027804308b217dc23982e905aa3ef412385c915de28e431180dd011e3d5442c85c30ebe064c2488b1314be3d7c06d821f029e09bc91a858307230e4437c404f80861cbc0278245037610ec0b28735071207f2027c5f7058a1efc2d284bb05d2013c123861915ee2c4c571841d06d517de12385f71371029e2388a24808727bc23982f5179e1154021863d17d6072c06e8ad71eaa064c0c880d1029e0b945e183c7014d18f65e7804308aa0bd42d29171058a12ec5ce8bd517da18645e18fb5078e1074193922d018a0a1476840438006010c4b6463b81c21c1a30cc3d3012217e67a483868b871e5c3cf8f550d26064412a905285b320b41e9844505b112ee32f871881b3009c06c83af97be091c54581af1601036601385f908e6170c1d784bb01b2116430c863b0846313c6118247078e2c3c053c0a7091d18ee23980e117ee302c06e8f5514ea1244047814f2395186616a82f50c72091c30c463988e6107c2118c3317fe0c1c316cf5503261244302c0d1029e0b9206cc2f508e6116416a81971bb242f4246836b043e036406d874f0eb21afc8ed84930066048c30b82ab04fa313c31186fe8977009c2398beb17d20b8c18c8bd50976108c0708bc289770b8c22b887d05ea0e5623990bd1032123425d874e81c30f6c23e83d301220e1c19c87c7072a03841dd43af8bf2009c2e186050c5a0b1431c8c31048e10745878c0907a602441c6838709b606bc1d780e90a4d18e6162841f048e2bdc0d78a848c5b0bd423984591bb242f424680d901b61d3c35f8247032e476c249836b0066048c30b82ab0c332c3c0d78a968c2f055c35a843110ce432447b46058bf22fa4302841f058a2f52302c45908e612343a786bf179e323456b81af14d517e62f0802700f617de0d789a680f701ec4f745e397aa1d8c5f44027804e2c7a25dc6bf094d083e239813b0ec5078e8dd91430e1a015c20440bd919e1af2013c0270bc202f40f1820f06f7067c122420f8bc6270c0cf8b53154e072c25d82e308e6115c247874d0e9e0dec35f879916521dc436a820f0511178e0cf89c3128e2d4422c847307aa10cc21b8317236a123c55591ad0e99078e05e89a5004d02f605e81af148902f62f180270bc2170c05e81e316a104ee22c82eb08e61d343a78f550d7e04ea16cc0910019078e2d281e313860b640a58b270e8a11ac0d7870704ba21e4436861d029e17048168a4a85b3270c5968b4508e6078c22c81bb22e20b545a98b3f16762ca4420848f0e6e0f1416c8b32827712440c9813b09250b66048886e817b178401389c3017a2d4209dc13b23b502f659682d9168a45c45538b3b16522d4c05e82b285b3169432f87191689009e16c819f048a) (ReplayFast.packedGroup 6 0x34e03280ad01a62f5461a81ef0569034e0698473040a036420e826705be08346028bdf188a024417582b509220c4438685c300ae07e2106c0e7039604a45e78491029e0b943c5840b174907be20581ef175d07e631182df1eb61b542c1820d07210516007819f1322067c069c1cb12f902b624491d5015a28cc62140ada3aa12240e58a331831019603291c9015a039c627841f084630e460080b3185902b605681cb091219cc72282df01ce034c17586391845034e502832f01670f4c36c40ad85be11cc6208319185101968e4804f833e092200cc497020d003e07a810705360514032847308b2013c246874d01ea00642fd821d0252003c24b8b18801f11cc246874f0f321afc3a68f550c463d6c36a82e30ee2316426880b3015a094c0698acd15820be4447915b0e1a450c2c180d5001d034e239848d0e9e1d3417890bd1032088437c815101a607e214dc04f01ea0b2400c4065828a11cc8db804f828a03d4244804f05360b3c03281071c8a06dc18a867286671b1424486731c8a069a18ad0cd0d4a155470642cf809e051423991b5059e30cc20f8c4e859f180c6ae404f809e03d41648b1116261a5c57742c9820e199c20d4161870e0e3426d8592809f051402791d501ea041c0a28473236a0f1422c91a90d7a166439782c902c2314a164c473236a0f148d486bf01ea1da42a1817d1c1a1e2c3f982cf0719013e22c91a90d7e11cc8da82c901ea013a164c88d01ea041c117c3c502fa2fb20f7c2590b6d051636289b90d8a288c22c91a90d8e1e84362842b140504a62ef87d2809f462c0834019825211cc8db8018808f0744675401988b204a4239848d0e9e1e6435f801905fa0014083872f008e2c541718c590ee218d4161825d0156150c0da8e0d03de06dc13b404788b204a4239848d0e9e1e640028145008e0adc8dd8337009d051600c812908b211cc246874d1eaa1d3c3cc81070e5e001417e814505e22064068856b100a46fc2bf41e188e612343a7862305c60c641108394828b11cc1178337177504a636289b90976288a00cc459003211cc246874f0f3204a41268333098d04a622c8473091a1d3c3cc888d062a131a00cc6c5003211c401282490c7a28aa012c249137d006622c848d0e9e1afc3cc8019004a46dc4dd4025a36e3c4c4de4019941a32a44da4005803200140128129227500960128019028a25c4245898a828b0094362890708b211cc24689390e9e1afc64689248077450c257870c804b00ec00c802508e6051439782c903c246d41e682cf18110b2600c803b028a1cbc20f8423059e2ffa0f0c2cf06790516620841f1851019644686a0804b009401dc06508e646dc01d80050032189c26a845904220b0201dc06508e646dc03284730032001431384d5007607843ac406595161cbc00c80050d8a11647de84ab00ca10a43a786bf236e11c428286630ad6461a032c3cd059e27da01dc4590919001601d80050032041c3978065132a108c167897680cb0064032814b0076041c69d85810d8a051416484730e5e1164909879f0e02123c167922e85930ebc48c414580ca00ec00280191276108c0a282cf1269019601d8005003225c4245810680770a6c0a58019091200ec0328473028a34ec2c08d5d059e21548da406580760a6c0a5800500321b140a28d3b0b02019421182cf0a1501966ae8a2680770a6c0a5800500320e5c16481451a76116433b810707b60b3c23e80cb00ca41dc014803b086e0f0c068843b08460f342958ac88877116456f8ae7157a419c17891fe872f0a6c00280190d8a26ec2118145059e26c214dc00500320a6c1cb8c37083a041c2458c0e872f107c21181070916300214dc019000a0a6c2598473072e041c39782cf087512ce083833d09171cbc167433d8b76107c32742cf810e032c83b42c9859e006214dc005004b1b14164400585360064362826708b200941f2814b091611cc246874f0d7e44c412c84b30faa24f44b1833d0a420bc405780b9217a20640a880050d5912ce133814b2262096422c8473091a1d3c3cc83e50ba6116449887b905e20e52245c91912120ebe0e58910804b0a6c22c8019043a122c239848d0e9e1afc19e80250faa24f44c38521017204dc099913104b2258c17890bd095e2062012c4730f320b8c2598025075d12ce49b8f131275122e362891505370a6c10380190d8a122c2dc8473096646dc51e45d3857a484a259c47308ae12343a7814b2262096416182fd09660bc440c80d11f8d12ce35f84b30ee116e636289ab0536052c2558d3b0b023572255c6c51371122e22c899b08e6131c8db8473091a1d3c35f906715a10a6e14d8473236e00648998207053611cc24584c705fa006422c848d0e9e1afc08382c304b22b2c02782f10b72206405f80d10955135612c81472261131e8db8ada89170a6c2398459091a1d3c3cc820700320ccc245913308b20bc440c80d104f60bf41618fc689573ec4821448b85fa11cc22c848d0e9e1e643a691b708e60cdc12c8dcb2262011c3148146866f2b047898ac8866746dc18acad31e262b62167c25922650a6e00c81070d8a266c17e831502ee05e489882c304b20974849829b047a405c20b4207861e081a15ec5811a75078634a86b682832a2420f8a9e818b07a4281838c80330af431386c5028200640a58173028e)) (q (ReplayFast.packedGroup 6 0x26e4007804700761b140698ad7015e11644468047005600ec239848f078a3d2457b8939147210740478f8f15c502be17581e30b4a11cc244874d0e9e3d5435f81930322124c068814f0266133c0bd844d0576069c0478fc6808f00ac01d8b0f083e2bda015c473001e1164246874d0e9e3d5435f802b0b4a078c0238dd90922124c068814f0266133c22682bb048208ec28386f702f5011e007802b03c604bc2398459091a1d3401d8047158e2c1456a9137033e19b4065898b0aba391a023c00f0056078c097847308b212343a6803b008e2b7455d82f10f29011e0cf83d50cda032c21a84331cc231fc14a8af4805711cc22c848d0e9e1afc01d800f008e376424980d1026602bc0728259211245a487d859d00550396446803b043a039440a8ac1041e2b22072c88d0eb21a542628af9104604ea057c2d508e6116424687590d2a47743a786bf0926476c0198dd901361d347aa84910246015c1758267015e055c35a84310356209c0728822815f0b543ac8695098a210458b40478076011c56a819f09823912023c03b015e11cc22c848d0e9a0b0412c8303008e372c51f40af8076003c1088ad680771b1401d800f015e04bc0a28161038616945128a0313ee323435e89a70f4607be29183f28387107450441618d8a04bc5018147991a1afc512874f0d45051601d86c513de003c06980ae824b27bc0cf8914815f1b1401d85f7015e0c3c362803b08b2003c3138489024a19ec14382590606051c8b4832d21f616740a281df1b7613220a2c25921120c0c14f87a50b8200a425081b51359049605786c5007604944f190c9142504963628a2105ce0aac63a8a02815f1b1401d8459001e02bc3aa8a07033e0bf41088833000a05148d480470d7a1e8c51083a913c502be01d8459001e02bc092814508e246dc246874f0d7e32343628161033e27a20b0c3030d8a243c0028e45008e13020a2c6c514490496007803b0d8a116414380af8d8a08444f740418e9e088409d403b808200ec007821d015e078c0928baf02c230d2092c1e3043a049420e814502c2070a0f1c627028e13a20e1c5a5174a2eb46468a610d7a148c3d18f770c390586312845905d60b4c0af86bd0e0648448fa91dd041604cc26782530dfe0ae43d686cd18b60a14248415f88b2223417585eb03560a220a2c78b153606dc0da8345049d04962d2845908e612343a6874f0d7e47d46468133099e113415d89e1184d02be020888d05a600ec239800f0c4e04940578c31186a260c450842307ea12445ff8baf029e02440a3817a824b010401d800f0c4e049420f865718a231040a28bb904b20c0c0b38047028e1aec0e1414591da223422c82eb043a17ac35e8c8d1845049622c82eb05a611cc133848d1bb20eac85e874d0e9e03440a780570f461afc908820b026e18944208b0d0df204945dc413798a22a6c1558d4f1779034e3368e44808311cc0208bd5033e260c05cc5d51825010622c803b08e6003c02080d30172067c5f68bdf179e323435e86bf1eaa1e8c3a791432312123c0a7855b0e4d034e22c8473235246d435e86bf0796034c1178bde81a70f5421a8433184e31fc60c40b9932625b44be898b07aa323421a84332235010616f84590076010420f802d18a2067c17e8005131e0adc8d4906b1771010601d8473236e01044c7819f17d1010622c80b9033e2fb417c91bb008102e62398459091a1d3c35f874d1eaa46dc4c987cd03c501062398459091a1d3c35f82df103242f402b840900822222027c303008d00ee007812f00760bac0278c31185243245d785ad182502be175845908e612346ec90bd0eb203440a7869518622a142628d4f175d013e01d82eb001e04bc239804f083e081c32b8c411846323431686bc809f0bac16f8459025e11cc2468dd9217a1d3c3ac80570d7e1a5490891f5191a02e40578137009e0e04611404f8c8a185c60c403b801e04bc239803b01a6013c8db412f8616197c2d283310d3210cc32d90c10c41034e069819f17a9034e108896a807711cc007803b236e3ae4027c211005900ee0078eb9001e00ec0cf84730bc6003c01d804f015b067c5ef404f88b21d3c35f91f5026e484405c8c8d0e9a3d5401d819f08e608748648b9910e60bc425a819080771164239803b0d7e1d3c247876313161fd4146403b842210b2007c03b095604bc027803b001e116410e826701a6036449c8af705d60c3c17184730912057c18c841d161e2c4c5718c5b0b8202b2097c03b01a62c04187841a81b30bac171862308e612346ec90bd0e9e1afc110813b094d034e01d800f1272067c56b404f962200ee01d804f0d8a01960e58a02809f00ec3628a2280831894110403b81a6019422c800f132230cc0cf8473091a1d3c35f9211017247d43a68f55043a04dc02080d9009e00ea06cc473091a1d6434a874d1eaa376424880d1029e313c54c84c51a9e2eea020c473091a1d3c35f921105be1d34020820b18a62c341448bba80772fcc442803a8083310c2cc85d719f6159c2b085570082137430e40d380ca1164239848d0e9e1e6417086350d7e05ba032c0650d8a288c03286c514121b1400780650396107448a89fd142627dc0488599025e0f4c0b040b3878a1baa056c0910882170c8bb4065801e0194056814501a630cc20e89911886314c60580e70165) (q (ReplayFast.packedGroup 6 0x53c0398c18817b04dc10e815f017a05840b38d4f02c603840974163884645c454b41619832072462240bd977a2eb45d880bd0561057e17582a7028a31d4613413788b211cc0028b81026e2e2424783c701c22de20acccb9028f2eb40e58bba82732fdc0e58c0a825f2fdc60681c9174904b6620842318090466012807b005a009400289d11372280c0e58c8d14461afc23587050f86269c4f1808f03a220d48e686f1047e080c86082f6818f00b409c80c68193353c51c40c7804a00144e889b91406051c64686bf0e0a1f0c4f187e5142500b608c8bd5023204b40af841d179e2b5c5ef802d1786072c06480c702b22faa096c119004a04b45ea8459000a04bc35f874f13de11cc24783c517be00b40be918b17d904b608c8459004a00144f78473091a1d3c35f815f025a2b4a0afc11908b200944f78473091a1d3c35f8005025f04b4097400b85aa0bac23991290d7a12b47aa815f0922064c128805700161b820a5c2ad18e9051616a87c302be1c0a09cc2d508b20bac2398005217a12340a7874f0d7e0614099817b011e06fa08cc11908e611640b0813915de2bdc89486bd0d7e3d543a784910e6e053c58082e515c504e608c845902c20bac07a81451826091c63a8a85167e0ab4153813918622ebc0b18c34828b11640b0847322521af435f8f550e9e091c248848d029e10740a28b3305ca2d120a2c2eb08b2058412391290d7e1c143e184730e9e123c35e8f55092203d4246841d0326052c1e280ad02de05142b583bc82df11cc3a7848f078a05f40e48bb082c3001455a8473000a04dc246848f078a2e045c281cb191a091c20f8b930d7e009c5c48b9102fa1fd45ca413991820b5422c82eb08e608740b087030e0a3d5435f84910326061409c818682c31f0c5428baf03ee0b0c41a414b80ae0f3c396800b8d4e1acc00541458f162ef454d809318a104de16a8459000a1d343a78f550d7e12440c28125829e04cc3548a5482330094002811913a2282489480ad083a1afc38289b9024a1f0c4d389e313ee024c5104119804a046409b8a09004a44a487480ad0d7e288c38287c3144216d432f815913bd04de08c813700f701ec4e1413788b2282489480ad0d7e1c143a787c3091a1a8c50b920f13ce1c44514412fa2522ab2096cc8d0a422f2c09e8b66824b091c4e14119800a274208bc14d02fe04b2088c93f07962bd2072c459000a24fc57a8ab9109e123a05fcc2716260a5c8da40af8e0a1f0a056d1290d7e1d3c20f811907f101f60028ab4804b06643418dc10bc1003e13380da800b099c06d800f000a0ffc0db814b0b5647dc22686c509120094057819f0e0e148c6ea8fb90cf215541e085cf0aae1502012c3ff029601f4162812f099e045c0a291bc800b003c09b80050222009405f80ad0d8a288c0e589fe800b02b43628a21004a02fc00280ad0d8a11644f184c50e0a1afc3cc816f0fcd009605f800508b20c3c05686c5137a26ec2018024817f0014007807d058a44ec3a285b108d60c3c0a584890409001605686c5000a03d40924005800a03940834005801e0b1400280ad0d8a12244f78e45017e19ca056c00f015e02b41ff8145022e037c362863b02e2096c5934145829616ac22680e303a608ec15d8b268223013c0884117811e472a067c7970f3e3d5434981b4815b003c13380cf02c202b40a2807d022e0b541f281f91885045e22c82d505d611cc133814b07ca34ec2c08b030c66045c0e18796828b02b40b080cf04ce003c1f2820b05aa051410387050d7e078c6214145815a099c007820b05aa0bac067847307ca116458881450922064c08b82eb08e606ac25383071045082e0b0800f015e067c0a5848908d616c43a2913b040b081433d4207952e131453042058616101c20284e1087a0f742ab865d219e154a056c161015a02ba0b0c0cf04ce003c05783e5058a04440b082d514722a640fcc11703c7115c1758473056a070e0d5869a822f052c36387a1057a3d7a088c72f02960964181908902ce1f4c2368d3b02f617942d981170112044416582770052090429e80a882c3099c00780af033e0b1422c847307ca2b5c5f582e102c21e5c3cf8f550d262e7417881b5832206ae7aa8623032606b4253416188562f3a067c00f015e067c0a58489011e033c0d580df17be070c0b0817b029e12447aa82b482c305843818f550369070e1758473028a06d669b849081bf09645a69089036a00a406f8201106906ae0cf814b0b621d1489d8c55036a113433d82bb04ba096c0db855704e614ec19140cf815e023c007847302960b14027817b029e033c17584911eaa1c0c0a282b502c32eec2628c4e828b3d5438182d5028a0c1c5874145962a131456540cf815e067c00782c5091219f4239814b08b22b5c5f582e1019e101c0708fb4819f16042d9859f0c661e5c7aa819122860bc45d0847f019d02be24486c5001e04dc1ff81a7036e052c2d5844d036a0bf4593825d04b602ba05fc555017d04de00286c5091205140d38137001e155405f8106828b04dc19940bf829602fc0a2816104f247dc0db825d0aae20f20b0c5b30b3e0df20a2c68f0b3e113209bc00f0d8a1224072812fa43e069a072c00f0b62052c00281b518aa113415d825d04b606dc057c5930d61011e3ba8bee8077053c09b402b892e1d32007c6c50076) (ReplayFast.packedGroup 6 0xec604803b00e600140cc8459178627dc16a81c508060bb45d28c0b0b42004a039c19f0076303401d8c0900763e0c039800f00272f0c5bc801317ed01ce01d8047833227da01dc19f008e314402380730332108c22c8bed144a376423982eb217a034401d8196808f067c023413588e211641db40db88e211640b1404780e6011c002819908e211645f48a2105aa036c05d848e81b71d344208da11771011e039842308e200140cc8459237612343a6874f0eb21e6434a80db008e04d417c8da103c22eea09ac9ef0806288a06dc45908e200140cc848d0eb21a543a786bf0e9a3d548dd821d01ea04d417c8da122861c344338b9d01b62ec41078b5f058a2eba09ac9ef050e2acc2d089d080e7067c039404988d610140248400825b3dac5f5407380e6314403980c1084610a43ac869503322fb4002812d153606bc5ca407380e6066405d845914422fa40498b4e81770f1c611407388e2116407a8423033212343a6874f0d7e02ec05f90bd1032003c06d807316d9036e3d18f550c4a116416d867f242e06b404d8033026a056a05dc471091a1d6434a89ef025a02c606d89d080270fd422c82d508e218941568ab3213a128c10a8bbf0e0602c405d813500ae429c0d6801280e7009c22c809300ca0f1c007807282b714dc25741479b6628aa023c19908463dac0238bf310c228aa023c0050332116455980471b4227ca096c1eb2431011e5598046822348647ae918e813b01f404e410f87c61f1a072c4570c460bac23982d11bba123c10f874f0eb21ba43cc86951f0209ac8ee40e3891e0f1436c40d388d609b417781b8809b18a418581bb1ace098c19585430a9e09940268f6081830a94613408181c6020205fc2eb028d02e60bf8510816717440f340558412015203ec0c103f90196174836a805b11d445040258cc2209200cc62b10110016012805502e2006400289b908e601940ad874f0d7e043c833802c80cb0154577402d8b1e2ada00cc055005a0064012846b090a05c4032847300fa00148d580b31561019600289af136626fc429890880ab006402a847302e2019405c91b9236a0f2c35e8f55020e1b240a7816703220bc45d640b980ca05c408382f312f901960b8802d00320154235848508e601948da83cb017e46ac60c4065932646ac4c54055804a01540b8802d0032009490f846b122a28848dc86bd090a1e8c51283a913c621a4509405580ca288a00cc01900aa2bda059c98b10a62baa03ec11101c9015602a80190166006403e40b3815a2c3a02ac019005a01543338b0080ab006402a807d1626114c17c8473225205bc35e86bf029e3d543d1874f0326192c3a3848f01a217042ad83c50fee2c0202ac0251372006600c8055004a282423980b880ab00640b889828033015405984730032034c09690e9015a313a096c005236e107c5c840d380aa001400c80b308e605c409689550bfa254a00cc05502e200b40c3802d02e2015405980d3034e114c8d490e90d7a006462941a788a600148d486bd020e199c24b8b9481a701540b8802d01a6061e333810681a700140b880550166254428a91290d7a125c4c540b3800a009402a89d1004a43a4511405581a602cc0128005030e069c056847300aa46d20d3c0ad1441061e5c889d1083e0ec2069c0b302e2034c056898e81a700144a840b388a605c40c380b301a6069c1e583b5062d069e23991b4816705c4016818708a600948d486bd0f46284c3338a2522e211c44f180b32369061e0168025000a24544a8898b0cce264c344912881a7034c016418588a604f40b24171833e00b20b7c47309d5059623982af0919058e4f090f082c32f5c1938bc482bf15245f5415b88aa123c1e5893882b311fc30782d882a30f1c3f5414b854e0852097cbd9015a2fba063cbf317b643a45b8407b96d22dc45b782f90dd900b603d802d01a2009409780e713de11cc59682f503261b2c35f80c6828f0be417a8b2e828b059c70441399e6a3bec1d28e5680f7009424481a7005a034403d80e708e60bac0c986cb1eaa1c0c0a286bf08b2377403e869f2252486409c8af7161e11ac35f8493026611648ed85a30f8a10141eb8aef16260e6c8e141458d7e32341238b3a82731724554413782b6097a03dc02d004a039c03d4131a312156c431412f95ae27bc239896d108e46d2016c025091200b40d3412d815a220a08cc6bd0f2e1f62049cddd044e47c2039cb8308462dca029c4590926476c09980ab00a6047c03f808902ee00a412f83df02620aec1619122805b024c2398073005a116456b8bcf191a1afc3a7848f078e2f0c064c0e117bd031e56b8c8d179d02f60b29200812700944f78073805a001408c847308b201cc55a809316262bbc58087e501c22b1c57187c3078e1f02049c45908e62bbc58080e1119e1db45714073805a046403982eb012604dc1238b3b168a31d43f282a71651024e1238b531676323435e88cf168901ce08c82eb08e6031c01680f5000a087416a8073156a207c5778b0101262c4c3f28ac7054e1f0c10a87850e06054405d84cc8127001455a821d028a2b1c0b380c880e70bac09b80bd00e604b4049812f0fca30640a58c40825f2ec40708ba481273ae409c814701261f94545412d86a2108c0978eb9025a1f945dc412f89120562039c2d505d611cc153821518ea))))) (q (q (q (ReplayFast.packedGroup 6 0x476c36387a1010619e45118f5b0b0237544d340838122039c1e9811f000a004c10c8fd280f7004c22c804d091e1d3c35f803b092604cc0218a22800706644f78199000601ec50490e9016101ee001819900260f94092803b0e0e1c1403d87c313a101ee50987ed13c501e635e87971f12124a023c26904d63592001c199144600140cc801303fe029c0028199008e004c0ff807907a601ec001815a80f707ac5048a2514260bec894407988b2013403c848f085211c4407841d13f501e63a786bf000a282489489a7035e056a023c1991446004c002819903fe168c235804700f21af43d18a2503de269a03cc3d3012211648ed8493015604cc08f8407080a0ce41ef809c808f00140cc801303fe11644459209008e123c026ca03078e27da023c74f0d7e124c099804280771afc3cc803b0925010e2d191ee80773d6c7da8cb08007000c509402d97862fac1418bd480371d6403a86950f862992009c459000a004c04880430076006c1e9916d01ce047c0cf80ab077a156c5f491db0d7a1e8c8c48c508037067c002804322da006c016804717da0014021802d00260f4c07383bd0ab6006c023803b00f240ac3d3814f1b660b945f1404780760014009809108b20bac0238767055601340d78a6080f30ea42398b9f17322e6c24b80dc809b2d842018b62805b006c01d8005008607ec0098091060610e4078802d009a04dc03c83c5022101e62398459091e04d43a78b711ee22fca026c0c7009a2da420f80da809b1164189812e805b11640238a590806295a00dc005008645b40028043002602442448083009a19ec01680790b5e3d240d783d301ce0ef47f3801a80f302fc01d402d809a020c01d8473000a010c22c84390b4201e4068807b05aa0bac6ec8193005a0502026c083000a00ec02180130122122423584870cf63e5c2a685cd009a034c0708b6a81a70bac3b382ab03ea293205fcb95015b2db41fa8b5e810700ec0098091015a011c5ea8013000a010c244846b0cf63e5c31f854f0b360f4c0738516809b07ec0488303087201e40ef81150e4a08f201dc19f03322884002804322da00140218199007601344f989f5010627641d48db30f4d020e0cc8439133d01360028043033202fc01d89c9091201342d091a713ea27641d487ab0e02121c3b189ea80770014021916d010602fc00280430332116401d80d301e300040664083800a010c8b682d5017e001402181990026024422c831d01e2020c0d7899c81e3275c0e289c681a7034c26289e708062792069c7030e0a1e8c6d981470752279205fc19913de010c002916d017e02b40028043033207ec009809108b2034c0788303026e0f4c088c0e7023e08ec0ee838881e30b6c09f84fb145607144f240d3941e100c50640bf800a010c8b6800500860ab40cc801301221164041c3d301ce0c7408f813f0305010e0cf804317d2010c041812d01e2044400983d3008602440698c2305aa0bd42398459189e188c06e8f550ece02fc0c98f5b043e09ac37c40d381e2044417a8013008600140698bb90f861c1462086bf01c244a461840d381a630c40b7814f11023102041c043010604b60078b9081070014009809101e2044417a8767054e0f4c03e804308b2015407a8c51177212b400591db186202ac09b808300520ce41c3411180862d3a078c043022101d616d874f196e1d62021c19f001e04b4078802700860bd4009845900ea2dac0708b69083e206430290bc80eb0bd40098091000a12243b382ab02da107c0b28b8901c201d45ac416582ca2e120b6c2d505ea058a0b2c0e101a62d6a096c0f1033202c2078c19f01e204b20b1c45902ca095485e40f1802602b4048804702e102fe3cb879f1eaa1a4c0c980f10cfd011e17580468087067c244867b008602fc013800f16da116416a8b9508e6100c0328093172600b41e2816d171102fe02180bf02c602b4009817181922f520b1c0130122011a021c12d0086056e0cc89d0825b02b40098199024b28240708a128177285c0708a0e808f0ab43b3403b93aa100c4eb4013800a004c8b6803b1812067c01d8047001e2de2023c047007603d405d8bc3008e0bd416d84730076116443082ad0e1208545df8701029e034424783c51f36301205dc2db08e611644178b2b05d621841568705042a42745df86bf0741011e023803b802600148b6803a80e72db42628b5e8077067c039803b17d2049401d8b91025a2d3c62780bb01c904b609284730076004c22c800502b610740968bb90f861c2405d897482b7049417582d508e600ec0098005030a065c1538bb9025b034c6184125807604460cc8a20807700ec039c267008500ee2118199007601cc0888b6d08b2108c239848d0e9e1e64096411188b211cc24687590d2a0b548ee82eb055a07845c9407393de288c0ed811113a100ee211803b00e604945b68423007601cc0928013015a11642118473091a1d443488b2d173a2f5417a82a9217a2f7c241814f07b6412c1478048824b1164239848d0eb21a5416a91dd098a0ab45af40738076066409287590d2a01cc4f74125884610a41e38a0280e713144f1403b802600ec0398b6d000a02b40698bd480e711642118473091a1d6434a874f0d7e1d347aa82d523ba124424982ad024900ee0cc89d10026001405680d31411004e0cf803b181a) (ReplayFast.packedGroup 6 0xc2c2b584ef237d007e328801f0d49020604089cb0b0e2752040c5890bfd01fe6a7800680fb015c5f4407b887e15da03cc75b020204246fc40758e86289a037c003025501960018d2a80af0934587405580062f9a029c66b0c250136001898c8093189c05c8004808f14c42524043898a263a020c95f173a377c5d6403b8ad60c2c58d4005865a096484485968007000c0024033849a26e2016c7bd132100ae6ef8b3a800b091400240278a060a8a00dc0b715a1004e1cf861e801f260c138895e8017175c30f4003833e001400780e722da004c00580030912009c33c8bed00360f4c36c8bde80370014019801b17b22f4c5e38f492455009e002800f01ce01f4005802701220f4c08f80c317be1cd47cd401b88e61164343848e802700ac0028013001e039c8b6800b000611cc22c8033009a123c5f6874d0e9e233c6d98be2801f002c009801b005a010401d800f02b22f7a007c00f018d01060028013001607fc5f6803b805a002c001803b0d7a2f54894800f16d900ee24b8bde805b006c015c00b0191006e005800308e6006c013800f006600aa013c0270016004c00281ff17d900ae0168b6c804f000c005847308b200cc247802b004d00ce5e783c71785009e0058bde8037004c001800b003611cc0198b2d179e2fb417a80271eaa06440a7826f17bd00ce00980030016006c2398bcf004e233c5ef402788b21d3424780dd078e2f1a00dc88b17bd002e001801b004e001400980e722da1164005809107a6047c05580a723b61af43d1803280170104002801322da11cc01d82cd0086002c0608c53181a0a0c5ca400b800a004c166847300aa03d40058da1172603745c0404388e600146098c35063e30ca020c005063a00ee002916d043a0b54239845901ea00ec02080c111ee04ec247404181ce087416a847308b203d4312804301c60bac16a8040808730646028bb11082054201dc473175e304c5ff8c35108222e2013c01b00060014073916d00fa1164013809107a6047c05591db0d7a3d543d18491029e21b41ce808100670ef42ad91891535009e002801301ce45b40fd821d08e6116407a804d0e0e009c01d80750f4e1c14247878f078a03040be91891712156c1198078804f014c61283c71815006e00180430066006c6128c1321d2003c5c0401b800a010c00d80470122004c02b82eb08e6116402480650c46037401385c302b23d6c52f83990df60f9c614406598a60564621405785d60b540b140498c8a009a023c04717ee309460990e9083a15945c04047801e011a019c0030036010c009804901c2306400980030086006c02480e101220d441f282eb05aa11cc22c8b450066310c311829d019e03743658f5b14be1d9c2488193013e087c37d86f9024e15cc1ec827d0db900ce070809105d60b542398c430c460a7406e86cb0ece00cc0c940498e0e0124060804717020b542398c190fda09bc5d6814f0295011e17582d508e60f1c6058b791666188c14e80468093012459d8b81184a138c38188cf183101261e38c0b16f22ccc0ca84e2808f0374365870503261e3c019c21f008e1be200dc043000a01f417582d508e6116407a8ddd091e1d343a787591eaa1afc3cc86950922476c249878f00ae048c019809b003602bc10f80b10c4603947ad81ab035a1be42c1844304fa095a00dc01308e6116424780a90e9e1afc24981330e9a3d54248814f05d61c1c01d817b011e01fc0448029026e006c5c94043802600140ff80830086009e1e282eb002603d402a804905aa02440b18005014e009c0078a9b095a01942498c13027a2e02032c3c505d611cc22c84ad23b6124c055839b023e03440c986cb23860fa45424027804e2d4a024c00f01821164013806500920f1c20e8c1280932ffc0058b78804f009c0058b3e808700140098fd30a9a020c1e281ff0086024403d8149028602740b983bd210201ba021c0050026168c1e2804907be3fc404e81490085020e009800503fe11cc22c80f51bba123c3a6874f01063d5435f849123b6124c0a78123006604cc43680bb01a6024c0d78a9a81a711cc22c848f0e9e1afc24991db00661d347aa84910246377416a80bb01261e2c5ca8185186902ee41d84ae816330cc54c813d035e2e4a057c74f0d7e124c0138075027a2d02054c74d0e9e3d5435f84910456124a03ac74f0d7e124c3a68f5509221e6417582d508e6116403a8f5b01520fc40d540a985d6116403a80d8814f06cc7c781b10689014e00281fb002611cc22c8ddd091e03443a6874f1eaa1afc24891db0926053c055813302f621b4044811d014e02a402940a7888a10dc2d391f68107004c7e985a30e9a1d3c7aa86bf0922124c0a78133080e05ec436855e80f7168c2358407080a0ce41ef809d1fe1000e0cc800313dd01362d1807708d63f4c7da80490a2615a46e8400380f61864002800322da066405380050026000c0cc804d00f6039c8b684590912123c3a780830cf2051c1768c9d245a156c2e0823f1f86187a041c459000a004c0cc804d091e1d3c35f84930266476c05580e703f60c7424a821b01060994267408393a21d6434a874f0d7e44a43e189dc80f70014001916d0332004c1f2807b08e2482405d87ed111618ec4f38a2b13ae00ec057407b89120014009800301ce45b40cc845900f602441e9811f0156)) (q (ReplayFast.packedGroup 6 0x53c18781531eda1f8c029407f861e024203bc3411dca0cfa037c50d220d00ee0fd803a8087011c0598c4f0b2230c2001c00300de0022009c01300ee010c03f8e22816716242c58c3280cb082405a81c0803702d400d40198c7e3e5c00c87b080ab07643038104809b06740cd8dc1009a019402a40ad9b120eea026c19d0332013203fc07706ba38c203bc01300860dcc1ad8e2480870ddc1ba835e802716a48b9837906c63c62007c0c7018206845e78009001e011c53f824d035e2bba007c267001e02b4063400f808e031c0d08c19001e308c063800904962cec53f8013184e0c2c0ce86471406309417584fa8027308c18780c715661c0c38287a30d7e44a46098043033a04c4501400f801e0a9c5d680c70c02309c0ce8a030026011c3c180c1025230945e78b3b0342092c05f401382ce031c23b85df2096304c39e819d1406180461391290d7a3d5438680c7033a280c53f81d11676035c05d400f818e003c0238077184a11a433580c1179e306405981a11826002403f8bad02ce09340098aee80ef031c0d1800f008e031c5e780c30c022eb403b807f1825030e5e78c27001e011c17682dd06221c143cc845d1826031c3a58c18801f03040078bce8183068c063407f818e0d1c2f7807f1849003e0638783184a003c004824d04962bbc59d819d0b2a280a03bc077179d02ee0d0800880ef01dc5018c19018e068400480b3184a02ec61384e70fad02ce91981730e7101de0ce80c680872f3c5d68c2300ee011c17380c709f602cc0678c2704fe010a059c2e709f63094063819d14060fd46138011183101de5d68bcf18460aac17380c7001e01dc3a28c25042e160437a815280ef308c00780c700862f3c16a82ab224a1c1406383f5184e054c3a580ce80870674501400f8342031a004c009122a06740264009809a068c004804d12da0b44007899308ea010c4c782ad042a063c28f898b029e170423789828087013406089910cd603044c8896d00120134021895f131601dc91989830bde01fe2c0916680ef03044c88009001e264c4b6898b08ea0bac0a7817303221ce4365910d1305010e0608991008601dc4c14043809a03044c88469001e264c00491290d7a3d548a1870d029e0344009807f1255004e3098685097a17740138012801f0024026847b1316003c4c784e70bae001c021899121d243ac4c14043809a199412182bb08d202cc0698f96801f262c4b682eb0012013427d89910cc23f64008800e8013010c4958009127201ce0d78046801300244c98073131e0fd44af804712560adc1238946801301340d1896d0012013402381a3018611a433087e11f2e16744c5800701a7013433080ed0c0d030e021804d018600260048990818711a43294073808e01343c1807313210306004896c8173166419085d70c3e186c26c864080e70024021c96d03460132004c04305d60024317804d21d213ec4c1898f0172264c23d90ff12be1f0c382874b020d010e23282e3008e030402382eb001218bc365870500e6064402189930186262a021c6cb05d618bc004870500e606440a787a7061e02fc2be864b0086251c2e0911d12bd030e0a78fd912be22f40214073861e11d44c981071fb216fc4af800700e6010a004c46505c6013400489930cca19a44c7896d09a6011c06187050702257c12c8b7b1315030e0268009132619944c784650cd225b4269804705c6030635f87990ee218d41098daf12710026317804d001219c405fc0b9130643a4023896d017e24e4495800708160adc4af40bf817e126c2ca870310b2251a05fc2f908ea36bc3d386cb0afa192c8a18947050a0b344af40b981720132004c6451322013433a898f0012260c05cc0bb1315002617190e91e52011c3cb87990f46002422d895e815b068c5e7409b92e60246599824b178502061e880b880eb020403a40738b320c14111404b82ea4122023c047015a2742023c0c3008e01cc5c4401187b611a4313847710720044114844f0a721a948754047812225440618b6d0182030c0238091009616fc5ca404b8c8a02fa023c09112a2030c5b680470d961afc6ef8b80808f026c5c480c316da012c55a80d3172a450c0a787e300a62e4c05d80471709034e0618b6d012225445c482eb0136139c45e86e3163d012e0488951018609345b640038006012a067c0031f3103260018426818f000c60e40c38006068c5c6406b80d63d6205dc2f908ea1d2c3d386cb18b606442e084c280e7000c5c6847716da01cc5c8866b0cca2e4c5ca8047170a119c1ed8c7f0231011e23282d510a202444a88609049605548c484f301762d7c6ce85c71eb61b542c68046815b000c0ce8b8c80e702440018b6d171a02b45ca8661172625441268ab514aa01cc05880c184962c7a039c00316da0bac5c68b5f00e60aac3828b891c5e1d2c5c240ad815a2db405d8950817f2db45ca8b9112a202fc05dc24b049a2c7c55a857914a902e623a8836816306c411b8b4d09dd02be050810d158902ae50e8f6e8153179c73240a789ae439204fc4690cd6127a04ec1a1013a148c495409d813a1474332868b063610d4180882d17bd027628e809d0a4603ea04ec665013a027a029c46900a5027e1858f4e813b1a348cb409b80062e32049c4d707f9024600181a11719022600181a1009501ae03583a28107) (ReplayFast.packedGroup 6 0x4c2f9847700c603ac03480e90a320a840ae8fb680d30234071808680c717cc031806901d20a82036c00307a2004a017c003002603d41e8802f02ee3e6c0a9404b8006004c025807107a201b2038c0fb01d6000c009804b01ea05dc0a9847907a21cd47ce8519216e0ee41f0833b0b2501b60bb802e809703d420b81528073018c05f402f81f600e43d981fb04760c2c11f855b005e031405d8079015601c4036899d009640ac53640c59bee040470740ab85022982036c0fb043a17ec017801300da396c064873b0e1602ac0808e0f19123882055c0fb043a37dc6448dfc80e3034c705406d82ee01b406240398072141c1de4039800603d47d881e90072046a017c0f500e2046c0018013005e031401cc015026900be038807900fe03ec10e8e5b01fa04247358e7509ee1e24734802f02e6399a01ac10101f204ea009c035007202ac08d801319ae02fa009c0350156004c03f80fb0f6607ec01c8035015603bc11e9127000614b4824873102e903be7a080be815701fc07d87b3006a00e407a8929027a02ac15d8239224e14cc01e918102f204fc13c810101f219dc19f813a815703d43d987b501f500d601c8035000601fc07a80ef0f6603ec24e8499015624a409e40ab83f611e424a80ab0286459209ec7b7047d040e00280e71c9d03be001807f00723ed40778a85028e12742bd813d0206052209ec11101e204f20a4ce17025238920a3c00301ea10640a38153082e040c0a483ef01e205cc7024149893a387a081c103000a04547244147893a15ea09ece1d0206393a077c03900fe000c07784790f6603ec0fd813d1f8e0aec893849502d2460462a8550827b04f407e8e3f027a04540818e3a827b38fc0a380f90279051e6f58ded01e237c2077c07f01f600e400180f520ee03bc1ce910507b6054a025ca9b14c2269c1fa8a96807300e407a8816807303d402580390e26025a09fc13f028e39f40868e78828f03940888e74827f39ec73b810f1d01012e001807f01ea012c09f8153093a106429682250cb2136486b413f800604fc02580fd093a05020a1c3ad0aee164a0a0ce331c6a0444714404b80fe000c3d980fb01ea0ef42b484790282030c063809f009614a40de919c8283011409a413f827e3ed40a08e73020a39da0a0c005022a39ba09fce011f6a04f66fd80f11bf904ee7258e570252395209bc047150a162c54b4135a1ee3ff207dc0fb14d504ce0598334826336bc3654051830205fc043403f807e0cfc2338050825f3c3c0708f3c81930d44064412d86a20d2a002c36f000904ae1b8800482530db4002412787920012092c4210009047e1b48004823b0ca4002411986ca001208ac363000904461b08004821f0d74002410d86b60012082c359000903fe1ab800481e30d5400240ed86a60012073c379000903961b9800480df13c403740118cc20042041c0170105038e011810e815311fc05440b98182190a04ec7830005002e00181a10006139c333800703fe000c005809d0cca00147da83428017000c3bc82bf0cca02e423f85d701fe002c38c8435088a0f6c240409d800619942eb809d0c3d03861b380048173000c33280b881bf13047cb810681bb0f443cd868a81b7119c00140d988f2000a069c1011be9033e00284110a5e073a063c37f071e0012061c0050a5a0dfa060c469000502fe1c680138026001204dc1cf000902461938005800a2f0c03fc1a3000500160028089061e026a002c089000a0934004400595c602ec4fb8005012203d4187815300060c2c32384e7181201fc05f870501861afc3a58ddf018102fe00084c5017d030e00184e718121c1435f87991bbe03043bd8bfe81830c2c3238bfa80ff000c2738c0900fe1c1435f87990182071c7ad82fe80ff01fc02340c18006139c60482eb061e1ca45d2828b098a1b94382874b17f500160028c0c812300140018091034225e205fc0cd174901fe00187c310c201fa048c00922da2b8a03fcc090c022e92002c065049a2b8c53a807300ca024405d8005174a27dc1258b330af229d2002d0e9000a000c3e1807f0e0902460028091017627e2048c00500ca092c59a8091174a15e453b4091800a0224001830f054e1f0c28f81530e0614d4600406581120022002c00301120c3c05d809117ee27dc0028bff0006022403240bb833a000a002c003181200145d285c518b6054c3d5847707b61b348a1814f082500166048003017e0304381800501762acc5e140bb817624d44a781af124502ee06b81890b82054c0b3846e800b2ccc00180bf01821af40008303018602ec6ef8b65000a2b3a05dc27b126a02ec4a740c39812000c060870301862acc4b340c38006030435e858e818311d417c8f550f46450c325814f0b8211bc0a940bf800602fc38286cb0f4e30240609143029e11d417c864b0b8217142378ba5034a2f04430824716ee2cc406f8a72818302fc3659143029e1e9c23a82f91812192c8c485c10b8a156c2378ba5131635d4598882114e502fe35f8c8c817703c45d240059ace001203fcc0517fe1d2c6054065812230243c0845f07ea2e94313807f0d7a476c03280f3069202d44a78f63128102d605b800e80ff30241fa8ba510b22c3403f8940812319140ce81a113ee024400440b3886a48c2032c065069902460078c0d01ea377c35e8f552286))) (q (q (ReplayFast.packedGroup 6 0x3bdc080805982223c42026c08501161cbc014807f011206bc01dc0cb007500e67308e470c1a398a018c089001205e404a808b00ee047c00781f3012a049c0f88015007201640268021025200c2026c09503e2049c02c804d002a00e404780631252005404a81271dfa3be475f84cb1d9e183403781771d51018e04780cb158a02644e78095024e022c08e80910252282473d80d501ae24a476281a909e207343698431035e053474a8123058d016604a81f1024e3cb404a8035806a3bea01cc0af005a04e201ac0f11e3100c601a8e70805b03b408881291dd9003626e802d003e003401c80eb006212e201cc00d0176022400f801501e6105c20890b702ee02cc1f08675017201247ff863101a604848bc8062801b022400f8039082e05dc006885d0a5a02a4071400d81e610441f090b7001900e628080eb0a4e00c604a85f8805b1cbc00a803902ce21dc001802d02f20e1c33a871f017100b62f6816709ba34d4293401f814603f41ed801501ee045c272802d067200c441886c90a02059c39a801f23c900c61ed8074805b0f6c0208074802b0054016807f0112150c02c8031022645840248055018e3b6c5e88161017a2f5a00ac089002a0022024c04110ba111442f403180b2044c0798030802b016408980f3002a0314018c031082605dc2fc40158092003c04980f9002a0bac6ef86e5049a1af415682311536011c0d78b128093029c26b809301f2016400a802d00fe003c05680490df9029e04980f900b2005401680a71db60004056800e817b0fb420740ad85d6377c37286bd18a244dc5dc409380b2044c2aa8093014e4584062800f016e086409d40a7806201d2049c4d7014e154429c8ffe80eb48040bb80be808303cc0758410802b0164089802d008211140189161002a05dc06380931ffd005602c811300624584222802d011203cc08d80c702f201d400a8085015900c61f0844500b2044c01680f31ffe421405e817700620254099809a817b0e3428d87248083010405d80f3017a3e74900908502ee0e1c27086a5144902f645880bd00b2044c01680f322c201d40bb80c709ae033a03ad16101760104016808902f6046c07a807501f2289203ac55500ea06ec2254113814603da02cc02d01e6137c08980db07b603f405e86370aaa38dc2a890d103760162089c803022603040524041817601fc02089ee8093051413085928083191401680bb00fe02242a180f3009218bc16b8675014a11442aa8a5f0f3e1e8434986950012269c3a980b114420e04020404981120024176802d0176288c0078a210dca00cc3a982ab055a278c0248046805b01942a1802d016a1daa016c0f3013e01fc5f5806501e6027c044802d049a2c440fd80f3013e02ec511800b18a6019409782d50d7a1094007412f9eaa1e8c63f89e10e1a1d9422280d1046a0efa08fc3db022d03d607a812f01ca047c784413389ae0eca08dc0eb082d043e5ea8091001d03b60768ef91dde043c78140ed81da3c5c07f8f2c81db03b408f8f1c800704cc001403f807e000a08bd1050005037606e8002816702cc001407780ee000a040c081000500460088002813f027c001405380a6000a084c519000504163f0800282030fdc0014025804a000a07ec757000503ee3ee800281f30fec00140f7a452000a079c477000503be330800281d319bc00140c38cd6000a052c49f0005028624c800281370fac001407b83660df2034c38b013500f63458002805f00bc001403189c200c2013c00100330f44001400182ce000c01c9171004e068c000849901123194434803d00d203cc7b180190ab2010e02180ee80d3079402590770c15006618180f31ec607ec00c403d800600e424c808918ca059c2c281a308fa001c079803d22ca3e5c303857500f500f60448003034600f407d8008807b000c8b888690346022400381af0086059c01c9171004e21a40448c65035e1564077403988fa059c01e85df082a112401c854b0e7a16147e1861d03da031a02ac0c5001100f601c803d02ce009c01c81670a96031a01cc16700aa43f42ef8e091f36184401c405580061ebc059886900aa028439e80e922a205e47e180688143000c0598167004e02fc0bc80e880ab000c3d780b310d2022407b866b00aa025c19f80c280ab059c00187af01ee0f8c01483e10346022407e80a1014a03e410d80550be103f60b38f9a81f3001c2778d4e81ef1ebc21a8869088e111423e811700060f8c1f081a30112059c07b86010e7a177c0bd809721e62e9c30e8b5d0b7a409c65285e9000d03de0b3802710d21ebc19f80c70112059c07b8929112103de001834f016503d679b8eff02523cc2013c4dd004d03be7a18f2b02223d1a013c0eb004e1492075c4dd0a5d03a612c85ed08ee059c07b90fb0342068c24e892905463b742f28277007a0e4c05680e3835e001a069c5931ffd03262ac8f20818b049c0074005818a04540028ef6818b38a40788e1e815704147924079893a000a038c06109d901b6007812700c901a624e80c680c70e1c3ff80be80971ecc004403ba0ee001a017c0bf093a0504017811502323cfa017ce291e4e039c792401381f6004c01d87b28027012c01780eb002603d40348152809701b4031800308f2012c009807101ea054a038c5d1071a1fcc2b18f4c80c701b4017804b0006) (ReplayFast.packedGroup 6 0x19d40098077002e02140844013808a002c1878c350cea01b400181251e6605dc7da8012805f011418780550cea03ec03b83db002e010401740718d7a019e038800e80ab002c313805505560ab400780710d7a011c0438067019a2ef2043c497006d01561758073001d00360228017001a0152022c5fb00150086081812b1cb900761ed80db1062480400e80450041021607d8f48801702ec0054065801e057c56b4011818203bc01e8010804b0094032404b8112012a041c0b500c9020604486f280fb1e4c032407b8ea6019203bc089020d01d66ba806480e71b9403240719bbe0192037c0891ab101ae044909680d3419c032405d884a019202dc08918c9015e126806480a3035c0324043816e019201dc089019500ce08580648057092c032401380320012005c08900ca01a41878057001601e400c800302ee05cc0a9822d00860144002400b81120c3c00580d9013e00cc015803b001e2a6c032830f00262c34258402b8066017c007805d00ce019400784750496016c41d802b0f26182436385450a8e13cc3d084a50ae23d6a02fc7bd00c900ee06c8065013e00cc175800f00ba02c402f803b177a1b941538072807702c4007806508ea118410e80b70f2600ec159860900b605542a185450a8e1d9443384f303aa12942b7807a80bf019462984bf177501760328033049a01945898b010d12377a019c065001e092c4e1805f0065016e176864d0f4e40646d7804680af01940348a2100b631441258b4f00ae003c0568579152d015e02b806480b70194034830f00fa0224034830f00ba016c627405d80ca01a4187800f10921e4c2b58a970a8614fc02e406980fe02245f4800f00d22fb4005c00b02a501a603289ef0c8a0be423a8063018202740618047007a163c186800280c701945f58bed00c627ba033c7d100c9018e2e5806180ca1e4c833887d17da27bc2a285470d7a1b1c23a82f90f461e84326864b09f23d6a02fc0651bbe1afc38289a70162278c3e1807280bb01940448ddf0d7e1c14424807d14422ee40fd80ad0f8645bc6ac804680b704143a4400d80fe0032011c0230105006e0608f968013022400d800880b3398400181771be60454729403b9eaa1c0c365869f0262011a012c9a7006614fc3a9401181de0044005803b002e0094034405580320e32029cbbb0a922b1a028cfc5192e1882026c1770005009e0448027001100fe17c8080805b0b540264003811200fc0288003005900fe044805100a605e4059803e80a7014428780a1002e037a028c05100a638cc79f81191e49014e028814101ce04547934051800a022401686c91f8900b603f8152804f2c4c1268bec800f0224003401d804e01e40168079003901361718bea8087036c035403b81d61844666402d805a3c9201bc07f006b02240a9402d80de00b2018c017018d00b602c8f0c800b001478680ab1c6500a606c80a4802b01e400a80890981009e01680ec804303cc39a840d030240ca00bc17700061b247a44003805205dc0188035000601e400b8027006e00ec07f8eb705020084770403b82ee00c400b802700760a04756403b80623b5201bc027002e000c03c8035006205dc0bc87f9010e026401b8ead05023b5201bc1a900c213f4096871d006e0a0475b40379d163a9401b81230861009e0018079004e00c47644017800601e401380311d92000c03c803102ee3adc01a8179023e005c000800f01222eba010c275082d005e02e81a9000600d4018817702f20e0c3fc80870132005c7458e931d3613f40969063220d005e01b86c0800705dc7048015004e00c401481770112000c04d8001002e015456280210075000e0bb80430ff6000a021c4ff005205dc02483b3011a480420b8f9b096e000c21a84470ca20c242b6403b8bb22972013c02902ee00ec7428f9b005205dc013837a807705e40bb802906f605ac00080870132014413d80350062010c74e8ee31d66105c78f850900be00ea021c17700520dec0bc816b0002021c028827b00ce00d4018811f00fe022420b920122e23f2c28482990526111c02680431daa3a2c02f84f502464104096404d8402012c8a4879d026e156475a404384020264033804300be012c8a4879d026e0322021c27b00761b6c1c280791d3d00ee01b812302ae1ad435c86af08621c8402d84a9025a07b47904035806200a40bb81791da23aac74881230076010c1bd80011dde00d402f8f0702ae13d435c8721025900d602180291d0a00d2021c177005200c4768803b02f23a4475581231d8201740ab86b90e4201c4777403b9d5609ec140837b1d8100d632a8101006300c404d81770062480421a8417005201fc0798383002a029430a9109006a21dc05c8674806b00c41c18177082e480421a80f3014a185422283e1202e3ffa018c177082e00a413a803100f200b601a80e5005900d601a810d01c23bc2018c177240210d407980a5003b018c03781291e4d005e00b801d012d00a60458031005201e40f9861f0bb6188401d8053013a469201dc095011200c40458079005207cc30f85c1001605e403b811f017601fc004800f00c6043c0488a09186a18246194029812a05dc08d8043009a00c403c808b010a05dc03f808924021fe4148803b0051010e0bc8095011601dc08f804d0ab200c403c804280df03fc0788f3e80c7)) (q (ReplayFast.packedGroup 4 0x16fc0034009801201b401d805901de005402d80651cb10036006803b01060162006c0450cea016c00b40058006006400280f900fe00dc01f8026800b002c03b807f0032001400682eb002201cc15680468023015c5774005801e2fac032807c800701fc0058005002200640018beb005a003c03486c70f423ca45ea801300ed0046022800b000a000c0c5807f0022049403b800f0002006c5ea8063003e016c2df401b801e2fac5ea8b9d165a01a417880510d7a3d540eb818c8023011403f806d000a000c0c5800f08c6010c5f580690d7a1b0c3638f550d561cac3d08011165a014417a8075006606342178077029e0e9c08d8325025600840358e808023002c5f5800f043a018403e8f6b0a86011c0fd802a800b01fc0088003002e003c0218079003a013403c801b0052438c002402980f2398200ec00b008a01e43138125006e2f541ed8041003a00e200bc045018200a400a80b9006e01240098c97006100460018037018200f4074801901f200fc5f64003802e000c0088080802f01dc00182eb002e16fc00a800b03f6003c03982ad008e00ae037916e802f000c015800b05d6017c23284d3008e4324005800f16520aac0394013808a007a001c045061e015433a80711eaa004c8a1870d029e034406e800280270114017830f00aa) (q (ReplayFast.packedGroup 3 0x3c4f1804305ce0aac3c24001800601fc0058009000a006400385c5006a00044f140058016000c03f8009000e171401a85c1000a458c4ec4005808a01fc0018035003e282400382ed000a002c03f8007001200d42e285c10006010c8b189da800b117c002909c8013000c03f89ef0012156c16a80110e0a1afc00640118016000c262802513c5002600480070c921e9c35f8066801b0174007400985da001e0018a24800b002c00182ad0556001403d89e3009e011a002c0030176269a001c003000a01fc006800905d601140058009002203bc003804b00ae020c01190cd001e2c443c280eb00fa0aac30580528023) (ReplayFast.packedGroup 0 0xbb000601fc4f7807f006a000c005800110ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31961 : (runProg 6 (evenMask 217) (s31961,get4 s31961 0) p31961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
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
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h24 h43 h56 h64 h76 h80 h82 h92 h94 h99 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s31961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4276 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R Z5280 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2183 u108 108),Z5772,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3060,(R Z6741 u108 108),Z3060,Z3060⟩⟩,⟨⟨Z173,(R (R Z4540 u56 56) u120 120),Z173,Z173⟩,⟨Z1368,(R (R Z5388 u20 20) u102 102),Z1368,Z1368⟩,⟨(R u109 Z2421 109),Z6012,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,(R Z7152 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u24 Z363 24),Z4728,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1583 93),(R (R (R Z5495 u43 43) u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2603 113),Z6255,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,(R Z7747 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4874 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1860,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1860,Z1860⟩,⟨Z2946,(R Z6582 u99 99),Z2946,Z2946⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4356 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1154 24),(R (R Z5307 u56 56) u120 120),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2256,(R Z5809 u102 102),Z2256,Z2256⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6848 u99 99),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z4584,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1409 u92 92),Z5419,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2490 49),(R Z6066 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,Z7285,Z3357,Z3357⟩⟩,⟨⟨Z406,(R Z4787 u20 20),Z406,Z406⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5521,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2670,Z6418,Z2670,Z2670⟩,⟨Z3647,(R (R Z7779 u99 99) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5201 u20 20),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1937,Z5662,Z1937,Z1937⟩,⟨Z2983,Z6610,Z2983,Z2983⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4411,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),(R Z5328 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2320 109),(R (R (R Z5857 u43 43) u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3208 u94 94),(R Z6900 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z276,(R (R Z4657 u56 56) u120 120),Z276,Z276⟩,⟨(R u93 Z1492 93),Z5447,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),Z6130,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,(R Z7590 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z488 76),Z4816,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1761 u102 102),Z5570,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2731,(R (R Z6508 u92 92) u108 108),Z2731,Z2731⟩,⟨Z3730,(R Z7825 u108 108),Z3730,Z3730⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5228,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z5711 u43 43),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2999,Z6654,Z2999,Z2999⟩,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4491 u43 43),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2337 45),Z5978,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3293,(R (R Z7021 u64 64) u108 108),Z3293,Z3293⟩⟩,⟨⟨(R u103 Z330 103),(R Z4692 u43 43),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1509 29),Z5466,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),Z6196,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3545,(R (R Z7712 u92 92) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z545 76),Z4846,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1826,Z5596,Z1826,Z1826⟩,⟨Z2828,Z6550,Z2828,Z2828⟩,Z3774⟩,⟨⟨Z981,Z5253,Z981,Z981⟩,⟨(R u109 Z2121 109),(R Z5740 u43 43),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3037,Z6696,Z3037,Z3037⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4292 u20 20) u43 43),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1095,(R (R Z5294 u56 56) u120 120),Z1095,Z1095⟩,⟨Z2187,(R (R Z5783 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3067,(R Z6770 u99 99),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z178 76),Z4549,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1376,(R Z5402 u20 20),Z1376,Z1376⟩,⟨Z2435,Z6022,Z2435,Z2435⟩,⟨Z3323,(R Z7172 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u24 Z372 24),Z4769,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1593 93),Z5500,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2616 113),(R Z6268 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,(R Z7751 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4888,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1867 u99 99),(R (R (R Z5639 u43 43) u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2959,(R Z6590 u99 99),Z2959,Z2959⟩,Z3855⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4368,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1160,Z5311,Z1160,Z1160⟩,⟨(R u45 Z2297 45),(R (R (R Z5839 u43 43) u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6855 u64 64) u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z244,(R Z4596 u102 102),Z244,Z244⟩,⟨Z1417,Z5429,Z1417,Z1417⟩,⟨(R u49 Z2498 49),Z6078,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3385,Z7354,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4793 u20 20) u43 43),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1725,(R (R Z5528 u56 56) u120 120),Z1725,Z1725⟩,⟨(R Z2677 u120 120),Z6428,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3661,(R Z7789 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5205 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1947,(R (R Z5674 u43 43) u102 102),Z1947,Z1947⟩,⟨Z2987,Z6624,Z2987,Z2987⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4435 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1204 24),(R Z5338 u20 20),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2324 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3233 u64 64),(R Z6992 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z4668,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1496 93),Z5451,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6146,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3460,(R (R Z7617 u64 64) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u76 Z500 76),Z4825,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1787 u39 39) u43 43),(R Z5576 u43 43),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨Z2754,(R Z6520 u92 92),Z2754,Z2754⟩,⟨Z3741,Z7844,Z3741,Z3741⟩⟩,⟨⟨Z936,Z5236,Z936,Z936⟩,⟨Z2043,Z5716,Z2043,Z2043⟩,⟨Z3017,Z6664,Z3017,Z3017⟩,(R Z4028 u43 43)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4499 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1310,(R Z5368 u20 20),Z1310,Z1310⟩,⟨(R u109 Z2358 109),Z5990,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3300,Z7060,Z3300,Z3300⟩⟩,⟨⟨(R u103 Z341 103),Z4700,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1555 29),(R Z5474 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z6208 u108 108),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,⟨Z3555,(R (R Z7726 u64 64) u92 92),Z3555,Z3555⟩⟩,⟨⟨Z551,(R Z4850 u102 102),Z551,Z551⟩,⟨Z1830,Z5601,Z1830,Z1830⟩,⟨(R u103 Z2832 103),Z6560,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3800⟩,⟨⟨(R Z986 u81 81),(R Z5259 u102 102),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2140,(R (R Z5747 u56 56) u120 120),Z2140,Z2140⟩,⟨Z3043,Z6713,Z3043,Z3043⟩,(R Z4220 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4311 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1110 24),(R Z5298 u43 43),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5797 u102 102),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3079,(R (R Z6830 u92 92) u99 99),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z185 76),Z4563,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1400,(R (R Z5407 u20 20) u43 43),Z1400,Z1400⟩,⟨(R (R Z2460 u16 16) u64 64),Z6030,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3333,(R Z7250 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z384 80),(R Z4775 u102 102),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5504 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2652 u20 20),Z6280,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3633,(R Z7758 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4899 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1894 u39 39),(R (R Z5647 u56 56) u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2965,(R Z6596 u99 99),Z2965,Z2965⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,(R Z5317 u20 20),Z1190,Z1190⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5847 u56 56) u120 120),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3180 u64 64),(R Z6863 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4612 u102 102),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5437 u43 43),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u49 Z2504 49),Z6090,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3417,(R Z7376 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z455,Z4801,Z455,Z455⟩,⟨Z1734,(R Z5545 u43 43),Z1734,Z1734⟩,⟨(R u49 Z2682 49),Z6440,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3691,(R Z7800 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u82 Z921 82),Z5212,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u103 Z2011 103),(R (R (R Z5694 u43 43) u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2991,(R Z6636 u108 108),Z2991,Z2991⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4453 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R Z5345 u20 20),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2329,(R (R Z5870 u56 56) u120 120),Z2329,Z2329⟩,⟨Z3242,(R Z7000 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z300,(R (R (R Z4677 u43 43) u56 56) u120 120),Z300,Z300⟩,⟨(R u29 Z1501 29),(R Z5455 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),Z6156,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,(R (R Z7690 u92 92) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z524,(R (R Z4834 u56 56) u120 120),Z524,Z524⟩,⟨Z1818,(R (R Z5582 u56 56) u120 120),Z1818,Z1818⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6535 u99 99),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3760⟩,⟨⟨Z967,(R (R Z5243 u56 56) u120 120),Z967,Z967⟩,⟨(R u103 Z2061 103),(R Z5722 u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3028,Z6674,Z3028,Z3028⟩,(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z4516,Z141,Z141⟩,⟨Z1330,(R Z5375 u20 20),Z1330,Z1330⟩,⟨(R u45 Z2385 45),(R Z5995 u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3309,Z7129,Z3309,Z3309⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4712 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1565 29),(R Z5478 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),Z6216,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,(R Z7735 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z564,Z4861,Z564,Z564⟩,⟨Z1834,Z5607,Z1834,Z1834⟩,⟨(R u49 Z2895 49),(R Z6566 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3816⟩,⟨⟨Z1025,Z5265,Z1025,Z1025⟩,⟨Z2152,Z5751,Z2152,Z2152⟩,⟨Z3047,(R Z6724 u108 108),Z3047,Z3047⟩,(R Z4232 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4336 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1140 82),(R (R Z5303 u56 56) u120 120),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R (R (R Z5803 u43 43) u56 56) u102 102) u120 120),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z3099 u108 108),Z6840,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z194,(R (R Z4575 u56 56) u120 120),Z194,Z194⟩,⟨Z1404,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1404,Z1404⟩,⟨(R u80 Z2476 80),(R Z6058 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3351,(R Z7271 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z392,Z4782,Z392,Z392⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2663,Z6410,Z2663,Z2663⟩,⟨Z3641,(R Z7770 u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4903,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1927,(R Z5654 u102 102),Z1927,Z1927⟩,⟨Z2976,(R Z6602 u108 108),Z2976,Z2976⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4399 u43 43),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1194,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1194,Z1194⟩,⟨(R u109 Z2316 109),Z5852,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3198,(R Z6883 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u14 Z264 14),(R Z4620 u102 102),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5442,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2508 113),Z6106,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,Z7390,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4809 u56 56) u120 120),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1753,(R Z5552 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2713 113),(R Z6496 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3715,(R Z7807 u64 64),Z3715,Z3715⟩⟩,⟨⟨(R u82 Z925 82),(R (R Z5218 u56 56) u120 120),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5702 u56 56) u120 120),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2995,(R Z6648 u108 108),Z2995,Z2995⟩,Z3989⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4468,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),(R Z5351 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5958,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3260,Z7011,Z3260,Z3260⟩⟩,⟨⟨Z314,(R Z4684 u43 43),Z314,Z314⟩,⟨(R u29 Z1505 29),Z5461,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),Z6184,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,(R (R Z7705 u92 92) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R Z537 u12 12) u43 43),Z4839,(R (R Z537 u12 12) u43 43),(R (R Z537 u12 12) u43 43)⟩,⟨Z1822,Z5591,Z1822,Z1822⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6542 u108 108),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3764⟩,⟨⟨Z971,Z5247,Z971,Z971⟩,⟨(R Z2107 u43 43),Z5736,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z3032,Z6682,Z3032,Z3032⟩,Z4044⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4531 u43 43),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5383 u20 20) u102 102),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6004 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3314 u120 120),(R Z7139 u99 99),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4719 u56 56) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1569 29),Z5491,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2589 49),Z6228,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3589,(R Z7741 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4867,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1838,(R (R Z5613 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u113 Z2928 113),(R (R Z6574 u99 99) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3824⟩,⟨⟨Z1065,Z5275,Z1065,Z1065⟩,⟨Z2159,(R Z5758 u102 102),Z2159,Z2159⟩,⟨Z3051,(R Z6737 u92 92),Z3051,Z3051⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4280 u20 20) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2184 u108 108),Z5773,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3061,(R Z6747 u64 64),Z3061,Z3061⟩⟩,⟨⟨Z174,Z4543,Z174,Z174⟩,⟨Z1369,(R (R Z5397 u20 20) u43 43),Z1369,Z1369⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6014,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3319,(R (R Z7157 u64 64) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u24 Z365 24),Z4731,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1590 93),(R Z5497 u43 43),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),Z6256,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,(R Z7748 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4885 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1863,(R Z5622 u102 102),Z1863,Z1863⟩,⟨Z2952,(R Z6584 u99 99),Z2952,Z2952⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4357,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1155 24),(R (R Z5308 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2259,(R (R (R Z5811 u56 56) u102 102) u120 120),Z2259,Z2259⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6849 u99 99) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z4587,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1410 u92 92),(R Z5422 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2492 49),(R Z6068 u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,(R Z7323 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z408 1),(R Z4789 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5525,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2674,Z6420,Z2674,Z2674⟩,⟨Z3649,(R (R Z7780 u99 99) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5202 u20 20) u43 43),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1940,(R Z5666 u43 43),Z1940,Z1940⟩,⟨Z2984,Z6612,Z2984,Z2984⟩,Z3880⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4423,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1199 u88 88),(R (R Z5331 u20 20) u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2321 109),(R (R (R Z5858 u43 43) u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3209 u94 94),(R Z6960 u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z285,(R (R Z4659 u56 56) u120 120),Z285,Z285⟩,⟨(R u93 Z1493 93),(R Z5448 u43 43),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),(R Z6134 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3455,(R (R Z7598 u99 99) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z489 76),(R Z4817 u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1762,Z5571,Z1762,Z1762⟩,⟨Z2734,(R Z6512 u92 92),Z2734,Z2734⟩,⟨Z3733,(R (R Z7831 u64 64) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R (R Z5231 u56 56) u120 120),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5713 u56 56) u120 120),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z3000,Z6656,Z3000,Z3000⟩,Z4023⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4492 u43 43),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),(R Z5360 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5980,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3294,(R Z7026 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z332,(R (R Z4693 u56 56) u120 120),Z332,Z332⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5469 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z6198 u99 99),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,⟨Z3546,(R (R Z7714 u92 92) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z546 76),Z4847,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1827,Z5597,Z1827,Z1827⟩,⟨(R u103 Z2829 103),Z6552,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3793⟩,⟨⟨(R Z983 u81 81),(R (R Z5254 u56 56) u120 120),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u109 Z2122 109),(R Z5741 u43 43),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,Z6704,Z3038,Z3038⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4296 u20 20),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1098 24),Z5295,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z2188 u108 108),(R (R Z5784 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3068,Z6771,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z181 76),Z4551,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1380,(R (R (R (R Z5404 u20 20) u43 43) u56 56) u120 120),Z1380,Z1380⟩,⟨(R Z2456 u64 64),Z6024,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3324,(R (R Z7241 u92 92) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z375 u16 16),Z4771,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1594 93),Z5501,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2628,Z6270,Z2628,Z2628⟩,⟨Z3619,(R Z7752 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z724,(R (R (R Z4890 u43 43) u56 56) u120 120),Z724,Z724⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5642 u43 43),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2962,(R Z6592 u99 99),Z2962,Z2962⟩,Z3856⟩⟩,⟨⟨⟨Z35,Z4373,Z35,Z35⟩,⟨Z1164,Z5312,Z1164,Z1164⟩,⟨(R u45 Z2299 45),(R Z5840 u43 43),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6856 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z247,(R (R Z4600 u43 43) u102 102),Z247,Z247⟩,⟨Z1420,Z5430,Z1420,Z1420⟩,⟨(R u49 Z2499 49),Z6080,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3395,(R Z7355 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4795 u20 20) u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1729,Z5532,Z1729,Z1729⟩,⟨Z2678,Z6430,Z2678,Z2678⟩,⟨Z3675,(R (R Z7795 u64 64) u99 99),Z3675,Z3675⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5206 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1950,(R Z5675 u102 102),Z1950,Z1950⟩,⟨Z2988,(R Z6630 u108 108),Z2988,Z2988⟩,Z3885⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4443,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z1209 24),(R Z5339 u20 20),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2325 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),Z6993,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4671,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 Z1497 93),Z5452,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),Z6148,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3462,Z7625,Z3462,Z3462⟩⟩,⟨⟨(R u76 Z501 76),Z4826,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1788 u39 39),(R (R Z5577 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2757 u56 56),(R Z6524 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3756,Z7846,Z3756,Z3756⟩⟩,⟨⟨(R Z957 u20 20),Z5240,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z2045,(R Z5718 u102 102),Z2045,Z2045⟩,⟨(R Z3020 u43 43),Z6666,(R Z3020 u43 43),(R Z3020 u43 43)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4500 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1311,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1311,Z1311⟩,⟨(R u109 Z2361 109),Z5991,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3302,Z7099,Z3302,Z3302⟩⟩,⟨⟨(R u103 Z342 103),Z4704,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1556 29),(R (R Z5475 u43 43) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,Z6210,Z2575,Z2575⟩,⟨Z3560,(R (R Z7731 u64 64) u92 92),Z3560,Z3560⟩⟩,⟨⟨Z554,Z4852,Z554,Z554⟩,⟨Z1831,(R Z5602 u43 43),Z1831,Z1831⟩,⟨(R u103 Z2833 103),Z6562,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3810⟩,⟨⟨(R Z988 u81 81),Z5261,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z2146,(R (R Z5748 u56 56) u120 120),Z2146,Z2146⟩,⟨Z3044,Z6721,Z3044,Z3044⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4316,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1111 24),(R (R (R Z5299 u43 43) u56 56) u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R (R Z5798 u56 56) u102 102) u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3080,(R Z6831 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z186,Z4564,Z186,Z186⟩,⟨Z1401,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1401,Z1401⟩,⟨(R (R Z2461 u16 16) u64 64),Z6034,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3337,(R (R Z7258 u99 99) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z386,Z4777,Z386,Z386⟩,⟨(R u80 Z1642 80),(R (R Z5505 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2653 u20 20) u56 56),Z6284,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3635,Z7761,Z3635,Z3635⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4900 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5648 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2970,(R (R Z6598 u64 64) u99 99),Z2970,Z2970⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4387 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1191,(R (R Z5318 u20 20) u102 102),Z1191,Z1191⟩,⟨(R u109 Z2313 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),(R (R Z6868 u64 64) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4615 u102 102),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),Z6092,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3422,(R Z7379 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z459,Z4802,Z459,Z459⟩,⟨Z1735,(R (R Z5547 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2687 49),Z6444,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3706,(R (R Z7802 u64 64) u108 108),Z3706,Z3706⟩⟩,⟨⟨(R u82 Z922 82),(R Z5213 u102 102),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u103 Z2013 103),(R Z5695 u43 43),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2992,(R Z6638 u108 108),Z2992,Z2992⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4456 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R Z5347 u20 20),Z1254,Z1254⟩,⟨(R u45 Z2330 45),(R (R Z5871 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3243,(R (R Z7008 u64 64) u99 99),Z3243,Z3243⟩⟩,⟨⟨Z302,(R (R (R Z4679 u43 43) u56 56) u120 120),Z302,Z302⟩,⟨(R u29 Z1502 29),Z5457,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),Z6158,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,(R (R Z7696 u64 64) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z529,Z4835,Z529,Z529⟩,⟨Z1819,(R (R Z5583 u56 56) u120 120),Z1819,Z1819⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6536 u99 99),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3761⟩,⟨⟨Z968,Z5244,Z968,Z968⟩,⟨(R u103 Z2063 103),(R Z5723 u102 102),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3029,Z6676,Z3029,Z3029⟩,Z4039⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4517 u102 102),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u82 Z1341 82),(R (R Z5376 u20 20) u43 43),(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R u45 Z2386 45),(R Z5996 u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3311 u120 120),(R Z7130 u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z347,(R (R Z4715 u56 56) u120 120),Z347,Z347⟩,⟨(R u29 Z1566 29),(R Z5479 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),Z6218,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3575,(R Z7738 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4864 u56 56) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1835,(R Z5608 u102 102),Z1835,Z1835⟩,⟨(R u49 Z2901 49),(R Z6568 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3818⟩,⟨⟨(R u82 Z1031 82),Z5266,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2156,Z5752,Z2156,Z2156⟩,⟨Z3048,(R Z6730 u64 64),Z3048,Z3048⟩,(R (R Z4239 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4345 u43 43),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5304,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2241 u99 99),(R (R Z5806 u43 43) u102 102),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6841 u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4576 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1406,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1406,Z1406⟩,⟨(R u80 Z2477 80),(R Z6060 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3352,(R Z7272 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z394 80),Z4783,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5514,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,Z6412,Z2664,Z2664⟩,⟨Z3642,(R (R Z7775 u64 64) u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5193 u20 20),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1928,(R Z5657 u43 43),Z1928,Z1928⟩,⟨Z2978,(R Z6604 u108 108),Z2978,Z2978⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4405 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),(R Z5324 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2317 109),(R (R (R Z5853 u43 43) u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3201,(R Z6892 u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u14 Z265 14),(R Z4651 u43 43),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1489 93),Z5443,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z6118,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3430,(R (R Z7587 u64 64) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z477 14),Z4810,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1754,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2714 113),(R (R Z6498 u92 92) u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3725,Z7810,Z3725,Z3725⟩⟩,⟨⟨(R u82 Z926 82),Z5219,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z5703 u56 56) u120 120),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2996,(R (R Z6650 u64 64) u108 108),Z2996,Z2996⟩,Z4003⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4475,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),(R Z5353 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2334 45),Z5962,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3261,(R Z7015 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z317,(R Z4687 u43 43),Z317,Z317⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5462,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2551 113),(R Z6190 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,(R Z7706 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z541 76),(R Z4840 u102 102),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1823,(R Z5592 u43 43),Z1823,Z1823⟩,⟨Z2787,(R Z6544 u108 108),Z2787,Z2787⟩,Z3765⟩,⟨⟨Z972,(R Z5249 u102 102),Z972,Z972⟩,⟨(R u109 Z2110 109),Z5737,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3033,Z6684,Z3033,Z3033⟩,Z4047⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4536,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1360,(R (R (R Z5384 u20 20) u43 43) u102 102),Z1360,Z1360⟩,⟨(R u109 Z2411 109),Z6006,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3315 u120 120),(R Z7145 u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z357,(R (R Z4720 u56 56) u120 120),Z357,Z357⟩,⟨(R u93 Z1580 93),Z5492,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z6242,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3591,Z7742,Z3591,Z3591⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4869 u102 102),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1842,Z5614,Z1842,Z1842⟩,⟨(R u113 Z2934 113),(R (R Z6576 u99 99) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3825⟩,⟨⟨(R u93 Z1070 93),Z5276,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2171,(R Z5759 u102 102),Z2171,Z2171⟩,⟨Z3052,Z6738,Z3052,Z3052⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4285 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1088 93),(R Z5282 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2185 u108 108),(R (R (R Z5775 u43 43) u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3062,(R Z6755 u99 99),Z3062,Z3062⟩⟩,⟨⟨(R u76 Z175 76),Z4545,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1370,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1370,Z1370⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6018,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3320,Z7165,Z3320,Z3320⟩⟩,⟨⟨Z366,Z4732,Z366,Z366⟩,⟨(R u93 Z1591 93),(R Z5498 u43 43),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),(R Z6258 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3615,(R Z7749 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4886,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5634 u56 56) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2953,(R Z6586 u99 99),Z2953,Z2953⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4364,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1157 24),(R (R Z5309 u56 56) u120 120),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R (R Z2266 u12 12) u43 43),(R (R (R Z5812 u56 56) u102 102) u120 120),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6850 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z4588,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1411 u92 92),(R Z5425 u43 43),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2493 49),Z6070,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3375,(R (R Z7346 u92 92) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4790 u20 20) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1712,(R Z5526 u43 43),Z1712,Z1712⟩,⟨(R Z2675 u120 120),(R Z6424 u108 108),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3651,(R (R (R Z7781 u64 64) u99 99) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u80 Z823 80),(R Z5203 u20 20),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1943,(R (R Z5668 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2985,Z6616,Z2985,Z2985⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4427,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1200,Z1200⟩,⟨(R u109 Z2322 109),(R (R (R Z5859 u43 43) u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R Z6987 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4660 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1494 93),Z5449,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),(R Z6136 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3456,(R Z7605 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z495,(R Z4820 u43 43),Z495,Z495⟩,⟨(R Z1763 u102 102),(R (R (R Z5573 u43 43) u56 56) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2742,(R Z6514 u92 92),Z2742,Z2742⟩,⟨Z3735,Z7835,Z3735,Z3735⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z5234,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z2030,Z5714,Z2030,Z2030⟩,⟨Z3006,Z6658,Z3006,Z3006⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1304 u81 81),(R Z5361 u20 20),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5986 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3296,Z7029,Z3296,Z3296⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4695 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1553,Z5470,Z1553,Z1553⟩,⟨(R u113 Z2556 113),(R Z6200 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3547,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z547 76),Z4848,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1828,Z5598,Z1828,Z1828⟩,⟨(R u103 Z2830 103),Z6554,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3794⟩,⟨⟨(R Z984 u81 81),Z5256,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2136,(R Z5742 u43 43),Z2136,Z2136⟩,⟨Z3041,(R Z6708 u64 64),Z3041,Z3041⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u24 Z1099 24),Z5296,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2231,(R (R Z5785 u56 56) u120 120),Z2231,Z2231⟩,⟨Z3072,(R Z6809 u99 99),Z3072,Z3072⟩⟩,⟨⟨(R u76 Z182 76),(R Z4553 u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1381,(R (R Z5405 u20 20) u43 43),Z1381,Z1381⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6026 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7247 u64 64) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z380,Z4772,Z380,Z380⟩,⟨(R u93 Z1595 93),Z5502,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2650 u20 20) u56 56),Z6272,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3620,(R (R Z7753 u64 64) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4894 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5643 u56 56) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2963,(R Z6594 u99 99),Z2963,Z2963⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4375,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,(R Z5315 u20 20),Z1186,Z1186⟩,⟨(R u45 Z2302 45),(R Z5841 u43 43),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6857,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 Z249 14),(R (R (R Z4607 u56 56) u102 102) u120 120),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1426,Z5432,Z1426,Z1426⟩,⟨(R u49 Z2500 49),Z6082,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3412,(R (R Z7363 u99 99) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z441 65),(R Z4796 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1730,(R (R Z5538 u56 56) u120 120),Z1730,Z1730⟩,⟨(R Z2679 u120 120),Z6432,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3689,(R Z7797 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5207 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2006 103),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2989,(R Z6632 u108 108),Z2989,Z2989⟩,Z3886⟩⟩,⟨⟨⟨Z88,(R Z4447 u43 43),Z88,Z88⟩,⟨(R u24 Z1215 24),(R Z5340 u20 20),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2326 109),Z5866,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),(R Z6994 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4672,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1498 93),Z5453,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2524 49),Z6150,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R (R Z7688 u92 92) u99 99),Z3465,Z3465⟩⟩,⟨⟨(R Z510 u78 78),Z4827,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1789 u43 43),Z5578,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2769,(R Z6528 u92 92),Z2769,Z2769⟩,Z3758⟩,⟨⟨(R Z959 u20 20),(R Z5241 u43 43),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2048,(R (R Z5719 u43 43) u102 102),Z2048,Z2048⟩,⟨(R Z3023 u43 43),Z6668,(R Z3023 u43 43),(R Z3023 u43 43)⟩,(R (R Z4033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4508,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,(R Z5372 u20 20),Z1323,Z1323⟩,⟨(R (R Z2381 u78 78) u102 102),Z5992,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3303,(R Z7120 u92 92),Z3303,Z3303⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4709 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1557 29),(R Z5476 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2576 49),Z6212,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3561,(R Z7733 u99 99),Z3561,Z3561⟩⟩,⟨⟨Z556,(R (R Z4855 u56 56) u120 120),Z556,Z556⟩,⟨Z1832,(R (R Z5604 u56 56) u120 120),Z1832,Z1832⟩,⟨(R Z2835 u120 120),Z6563,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3811⟩,⟨⟨(R u82 Z1018 82),(R Z5262 u43 43),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2150,(R (R Z5749 u56 56) u120 120),Z2150,Z2150⟩,⟨Z3045,(R Z6722 u99 99),Z3045,Z3045⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1127 82),(R Z5300 u43 43),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R Z2238 u108 108),(R Z5799 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3083,(R (R Z6838 u64 64) u92 92),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z187 76),(R Z4567 u43 43),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1402,(R Z5409 u20 20),Z1402,Z1402⟩,⟨(R u80 Z2470 80),Z6038,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3339,(R Z7265 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4780 u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5506,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R (R Z2654 u20 20) u56 56),Z6288,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3637,(R Z7762 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u80 Z755 80),Z4901,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5649 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2973,(R (R Z6599 u64 64) u99 99),Z2973,Z2973⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4388 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1192,(R Z5320 u20 20),Z1192,Z1192⟩,⟨(R u109 Z2314 109),(R (R Z5849 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),(R Z6873 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4616 u102 102),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1472 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2506 113),Z6094,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3424,(R Z7380 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z465 14),Z4803,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1736,Z5549,Z1736,Z1736⟩,⟨(R u49 Z2688 49),(R Z6446 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3708,Z7803,Z3708,Z3708⟩⟩,⟨⟨(R u82 Z923 82),Z5215,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u103 Z2019 103),(R (R Z5698 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2993,(R Z6640 u108 108),Z2993,Z2993⟩,(R Z3985 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4463,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2331 45),Z5954,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3244,(R Z7009 u108 108),Z3244,Z3244⟩⟩,⟨⟨Z305,(R (R (R Z4680 u43 43) u56 56) u120 120),Z305,Z305⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5458 u43 43),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2530 49),(R Z6166 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3501,(R (R (R Z7698 u92 92) u99 99) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R Z535 u12 12) u43 43),Z4836,(R (R Z535 u12 12) u43 43),(R (R Z535 u12 12) u43 43)⟩,⟨Z1820,Z5585,Z1820,Z1820⟩,⟨(R (R Z2784 u102 102) u120 120),Z6538,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3762⟩,⟨⟨Z969,Z5245,Z969,Z969⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5734 u56 56) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3030,Z6678,Z3030,Z3030⟩,Z4041⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4519 u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1343,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1343,Z1343⟩,⟨(R u45 Z2398 45),Z5998,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3312 u120 120),(R Z7137 u99 99),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z353,(R (R Z4716 u56 56) u120 120),Z353,Z353⟩,⟨(R u29 Z1567 29),(R Z5480 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),Z6222,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3581,(R Z7739 u99 99),Z3581,Z3581⟩⟩,⟨⟨(R u76 Z593 76),Z4865,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1836,Z5610,Z1836,Z1836⟩,⟨(R u113 Z2921 113),(R Z6570 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3821⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5267,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2157,(R Z5754 u102 102),Z2157,Z2157⟩,⟨Z3049,Z6732,Z3049,Z3049⟩,(R (R Z4240 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z5305,Z1148,Z1148⟩,⟨Z2253,(R (R (R Z5807 u56 56) u102 102) u120 120),Z2253,Z2253⟩,⟨(R (R Z3102 u92 92) u108 108),Z6842,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z4579,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1407 u92 92),(R Z5415 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u80 Z2481 80),Z6062,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3353,(R Z7274 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z397 80),(R Z4785 u20 20),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5515 u43 43),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2668,(R Z6414 u99 99),Z2668,Z2668⟩,⟨Z3644,(R (R Z7776 u99 99) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5196 u20 20),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1934,(R (R Z5659 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2979,Z6606,Z2979,Z2979⟩,Z3876⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4407 u56 56) u120 120),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1196 u88 88),(R Z5325 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2318 109),(R Z5854 u43 43),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3206 u94 94),Z6893,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4652 u43 43),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1490 93),Z5444,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),(R Z6126 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,(R Z7588 u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z478 14),Z4811,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1759 u102 102),(R Z5566 u43 43),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z6500 u92 92) u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3726,(R Z7820 u108 108),Z3726,Z3726⟩⟩,⟨⟨(R u82 Z927 82),Z5220,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R Z5704 u56 56) u120 120),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2997,(R (R Z6651 u64 64) u108 108),Z2997,Z2997⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4476,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),(R (R Z5354 u20 20) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2335 45),Z5964,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,(R Z7016 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R Z323 u39 39),(R Z4688 u43 43),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1507 29),Z5463,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z6192 u92 92),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,⟨Z3524,(R Z7709 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z542 76),Z4842,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1824,Z5593,Z1824,Z1824⟩,⟨(R (R Z2810 u39 39) u56 56),Z6546,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3767⟩,⟨⟨Z979,Z5251,Z979,Z979⟩,⟨(R u109 Z2115 109),(R Z5738 u43 43),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3034,Z6690,Z3034,Z3034⟩,Z4048⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4537 u56 56) u120 120),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1363,(R (R Z5385 u20 20) u102 102),Z1363,Z1363⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6008,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3316 u120 120),Z7146,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u24 Z359 24),Z4724,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1581 93),Z5493,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),Z6244,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3595,Z7743,Z3595,Z3595⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4872 u56 56) u102 102) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1856,Z5615,Z1856,Z1856⟩,⟨(R u113 Z2939 113),(R Z6578 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3830⟩,⟨⟨(R u93 Z1076 93),(R Z5278 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2180,(R Z5768 u43 43),Z2180,Z2180⟩,⟨Z3055,(R Z6739 u99 99),Z3055,Z3055⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4288 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1091 u81 81),(R Z5292 u43 43),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z2186 u108 108),(R Z5776 u43 43),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3066,Z6766,Z3066,Z3066⟩⟩,⟨⟨(R u76 Z176 76),Z4548,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1375,(R Z5401 u20 20),Z1375,Z1375⟩,⟨(R u109 Z2424 109),Z6020,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3321,Z7168,Z3321,Z3321⟩⟩,⟨⟨(R u24 Z369 24),(R Z4768 u20 20),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1592 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),(R Z6260 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3616,(R Z7750 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4887,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5638 u43 43),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2958,(R Z6588 u99 99),Z2958,Z2958⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4365,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1158 24),Z5310,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R (R Z5813 u56 56) u102 102) u120 120),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6853 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4595 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1414,(R (R Z5427 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u49 Z2497 49),(R Z6074 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3382,(R (R Z7352 u64 64) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z421 1),(R Z4792 u20 20),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1723,Z5527,Z1723,Z1723⟩,⟨(R Z2676 u120 120),Z6426,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3656,(R (R Z7786 u64 64) u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1946,Z5669,Z1946,Z1946⟩,⟨Z2986,Z6620,Z2986,Z2986⟩,Z3882⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4431,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z1203 24),(R Z5337 u20 20),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2323 109),(R (R Z5863 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),(R (R Z6991 u64 64) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4663,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u93 Z1495 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),Z6138,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3458,(R Z7611 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4822 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1786 u39 39) u43 43),(R Z5574 u43 43),(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,⟨Z2751,(R Z6516 u92 92),Z2751,Z2751⟩,⟨Z3739,(R Z7841 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z5235,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z2041,Z5715,Z2041,Z2041⟩,⟨Z3012,Z6660,Z3012,Z3012⟩,(R Z4027 u43 43)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4497 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,(R Z5362 u20 20),Z1307,Z1307⟩,⟨(R u109 Z2356 109),(R Z5988 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3297,Z7045,Z3297,Z3297⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4696 u56 56) u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1554 29),Z5471,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z6206 u108 108),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,⟨Z3550,(R Z7725 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z548 76),Z4849,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1829,(R Z5599 u102 102),Z1829,Z1829⟩,⟨Z2831,Z6558,Z2831,Z2831⟩,Z3799⟩,⟨⟨(R Z985 u81 81),Z5257,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2139,(R (R Z5743 u56 56) u120 120),Z2139,Z2139⟩,⟨Z3042,(R Z6712 u64 64),Z3042,Z3042⟩,(R Z4219 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4308 u20 20),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,Z5297,Z1105,Z1105⟩,⟨Z2234,Z5786,Z2234,Z2234⟩,⟨(R Z3075 u64 64),Z6810,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u76 Z184 76),(R Z4556 u102 102),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1382,(R (R Z5406 u20 20) u43 43),Z1382,Z1382⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6028 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3327,Z7249,Z3327,Z3327⟩⟩,⟨⟨(R u80 Z381 80),Z4773,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1606,(R (R Z5503 u56 56) u120 120),Z1606,Z1606⟩,⟨(R (R Z2651 u20 20) u56 56),Z6274,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3632,Z7756,Z3632,Z3632⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4898 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1870 u108 108),Z5645,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2964,(R Z6595 u99 99),Z2964,Z2964⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4381,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1187,(R Z5316 u20 20),Z1187,Z1187⟩,⟨(R u45 Z2303 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,(R Z6862 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z255 14),(R (R (R Z4608 u56 56) u102 102) u120 120),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5434 u102 102),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u49 Z2502 49),Z6086,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3413,(R Z7370 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z446 65),(R Z4798 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1733,Z5541,Z1733,Z1733⟩,⟨(R Z2680 u120 120),Z6434,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3690,(R Z7798 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u82 Z920 82),Z5209,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u103 Z2007 103),(R (R Z5689 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2990,(R Z6634 u108 108),Z2990,Z2990⟩,Z3922⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4452,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z5342 u20 20),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u109 Z2328 109),(R (R Z5869 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,Z6995,Z3237,Z3237⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4676 u43 43),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5454,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u49 Z2525 49),Z6154,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,(R Z7689 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z512,Z4828,Z512,Z512⟩,⟨(R (R Z1791 u39 39) u43 43),(R (R Z5581 u56 56) u120 120),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨Z2778,(R Z6534 u99 99),Z2778,Z2778⟩,Z3759⟩,⟨⟨(R Z960 u20 20),Z5242,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R (R Z5721 u56 56) u102 102) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3026,(R Z6672 u64 64),Z3026,Z3026⟩,(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4512,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1329 u18 18),(R (R Z5373 u20 20) u102 102),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2382,(R Z5994 u99 99),Z2382,Z2382⟩,⟨Z3306,(R Z7128 u99 99),Z3306,Z3306⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4711 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1564 29),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),Z6214,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3566,(R (R Z7734 u99 99) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z557,(R Z4859 u102 102),Z557,Z557⟩,⟨Z1833,Z5605,Z1833,Z1833⟩,⟨Z2893,Z6564,Z2893,Z2893⟩,Z3813⟩,⟨⟨(R u82 Z1019 82),(R (R Z5264 u56 56) u120 120),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2151,Z5750,Z2151,Z2151⟩,⟨Z3046,Z6723,Z3046,Z3046⟩,(R Z4231 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4335 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z1128 82),(R Z5302 u43 43),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5802 u43 43) u102 102),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3089,(R Z6839 u99 99),Z3089,Z3089⟩⟩,⟨⟨Z190,(R Z4568 u43 43),Z190,Z190⟩,⟨Z1403,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1403,Z1403⟩,⟨(R u80 Z2471 80),Z6050,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3341,Z7269,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z390 80),Z4781,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5507,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2662,(R Z6408 u92 92),Z2662,Z2662⟩,⟨Z3639,(R (R Z7769 u99 99) u108 108),Z3639,Z3639⟩⟩,⟨⟨Z776,Z4902,Z776,Z776⟩,⟨(R u109 Z1917 109),Z5653,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2975,(R (R Z6600 u64 64) u99 99),Z2975,Z2975⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4395,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R Z5322 u20 20),Z1193,Z1193⟩,⟨(R u109 Z2315 109),Z5850,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3195,Z6876,Z3195,Z3195⟩⟩,⟨⟨(R u14 Z262 14),(R Z4619 u102 102),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 Z1476 29),Z5441,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2507 113),Z6102,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3425,(R (R Z7382 u64 64) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z466 14),Z4806,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1737,Z5550,Z1737,Z1737⟩,⟨(R u113 Z2708 113),(R Z6494 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3710,Z7805,Z3710,Z3710⟩⟩,⟨⟨(R u82 Z924 82),Z5217,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u103 Z2023 103),Z5700,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2994,(R Z6644 u108 108),Z2994,Z2994⟩,(R Z3987 u20 20)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4467,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1278,(R Z5350 u20 20),Z1278,Z1278⟩,⟨(R u45 Z2332 45),Z5956,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3258,Z7010,Z3258,Z3258⟩⟩,⟨⟨Z308,(R Z4683 u43 43),Z308,Z308⟩,⟨(R u29 Z1504 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2549 113),Z6182,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3503,(R (R (R Z7704 u64 64) u92 92) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z4837,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨Z1821,Z5588,Z1821,Z1821⟩,⟨(R Z2785 u102 102),Z6540,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3763⟩,⟨⟨Z970,Z5246,Z970,Z970⟩,⟨Z2083,Z5735,Z2083,Z2083⟩,⟨Z3031,Z6680,Z3031,Z3031⟩,Z4043⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4527,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u82 Z1353 82),(R Z5380 u20 20),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u109 Z2409 109),(R Z6002 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3313,(R (R Z7138 u99 99) u108 108),Z3313,Z3313⟩⟩,⟨⟨Z354,(R (R Z4717 u56 56) u120 120),Z354,Z354⟩,⟨(R u29 Z1568 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),Z6224,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3585,(R (R Z7740 u64 64) u99 99),Z3585,Z3585⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4866,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1837,(R Z5611 u43 43),Z1837,Z1837⟩,⟨(R u113 Z2927 113),(R Z6572 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3823⟩,⟨⟨Z1042,(R (R Z5273 u56 56) u120 120),Z1042,Z1042⟩,⟨Z2158,(R (R (R Z5757 u56 56) u102 102) u120 120),Z2158,Z2158⟩,⟨Z3050,Z6735,Z3050,Z3050⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4353 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1151 24),Z5306,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2254,(R Z5808 u102 102),Z2254,Z2254⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6847 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z207 1),Z4580,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1408 u92 92),(R Z5416 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2482 u108 108),Z6064,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3355,(R (R Z7277 u64 64) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z402 u88 88),(R Z4786 u20 20),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5517 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2669,(R Z6416 u99 99),Z2669,Z2669⟩,⟨Z3645,(R (R Z7778 u99 99) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5197 u20 20),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1936,Z5661,Z1936,Z1936⟩,⟨Z2982,Z6608,Z2982,Z2982⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4408 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),(R Z5326 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2319 109),(R Z5856 u43 43),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3207 u94 94),(R Z6894 u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z270,Z4656,Z270,Z270⟩,⟨(R u93 Z1491 93),(R Z5445 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),(R Z6128 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,Z7589,Z3452,Z3452⟩⟩,⟨⟨(R Z483 u12 12),Z4812,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1760 u102 102),(R (R Z5568 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2720 113),(R Z6504 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3729,(R (R Z7822 u64 64) u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5221,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u103 Z2027 103),Z5710,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2998,(R (R Z6652 u64 64) u108 108),Z2998,Z2998⟩,(R Z4015 u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4487,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),(R Z5358 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5966,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3291,(R Z7017 u108 108),Z3291,Z3291⟩⟩,⟨⟨Z329,(R Z4691 u43 43),Z329,Z329⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5464 u102 102),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2553 113),Z6194,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3525,(R (R Z7711 u64 64) u92 92),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4845 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1825,(R (R Z5594 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u103 Z2827 103),Z6548,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3769⟩,⟨⟨Z980,(R Z5252 u43 43),Z980,Z980⟩,⟨(R u109 Z2116 109),(R (R (R Z5739 u43 43) u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3035,Z6694,Z3035,Z3035⟩,Z4196⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4539 u56 56) u120 120),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1364,(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120),Z1364,Z1364⟩,⟨(R u109 Z2420 109),Z6010,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3317,(R Z7151 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z360,Z4727,Z360,Z360⟩,⟨(R u93 Z1582 93),(R Z5494 u43 43),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2602 113),(R Z6252 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3596,Z7745,Z3596,Z3596⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4873 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1857,Z5616,Z1857,Z1857⟩,⟨Z2942,(R Z6580 u99 99),Z2942,Z2942⟩,Z3842⟩,⟨⟨(R u93 Z1077 93),(R (R Z5279 u43 43) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2182,(R (R Z5770 u56 56) u120 120),Z2182,Z2182⟩,⟨Z3056,Z6740,Z3056,Z3056⟩,Z4252⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31961 ok31961)
