import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38393 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 1153022668803866632) (lf 57349)) (node (lf 1044936279962452104) (lf 107213927465004) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 127556839309448) (lf 138551351017536) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943819) (lf 1130481580922486792) (lf 16040943819) (lf 16040943819))) (node (node (lf 1188989885118226436) (lf 3219847) (lf 1153040261392826382) (lf 1188989885118226436)) (node (lf 12282388627) (lf 117658683949142) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 810743593928343580) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679251) (lf 1130511268139532302) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973577) (lf 11678277678) (lf 882806687403638840) (lf 1140973577)) (node (lf 106115288719529) (lf 783705505100316688) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 94569274900524) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 10402447398) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 8053612572) (lf 140753863868496) (lf 1269907)) (node (lf 1441187619047702584) (lf 12215189558) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 1135001672419835948) (lf 1990819) (lf 1990819)) (node (lf 3326223) (lf 138003205521488) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3424599) (lf 1062924286098538504) (lf 1204363)) (node (lf 130303739125901) (lf 98966986227764) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 117661971955796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 137997836746760) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624254603) (lf 10939924496) (lf 9076536757075279380502) (lf 13624254603)) (node (lf 99517816152213) (lf 86871082516496) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 8053686300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306044981) (lf 1130504671472320532) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5570207763) (lf 13422362691) (lf 107757508804676) (lf 5570207763)) (node (lf 2056381) (lf 900799098767605776) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 98967321772084) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131196) (lf 882806692436803640) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12953313425) (lf 900806791725080606) (lf 12953313425) (lf 12953313425)) (node (lf 55531042086981) (lf 11543347244) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 900818889574252596) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 1130537661385048152) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 882782497476739084) (lf 4630814725)) (node (lf 61026049810471) (lf 109964249628744) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192777) (lf 138554572243056) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 698139315498287116) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79174300680324) (lf 900799095143686160) (lf 972867685371658276) (lf 79174300680324)) (node (lf 1499191) (lf 92368640638992) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 92369580916766) (lf 53332287332425) (lf 53332287332425)) (node (lf 69827109511283) (lf 85222218055702) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 117110136283283) (lf 15033983072) (lf 1153040265016705092) (lf 117110136283283)) (node (lf 4094074925) (lf 11543085084) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 117659019165772) (lf 1826975) (lf 1826975)) (node (lf 141303352131776) (lf 138001863278660) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1466531) (lf 95668787241006) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858498) (lf 131953073193006) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 1080963973643862070) (lf 7986798663) (lf 7986798663)) (node (lf 3178801) (lf 1130538762238869612) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 9076861010750892507148) (lf 4764803079)) (node (lf 7583834159) (lf 131954482479180) (lf 7583834159) (lf 7583834159)) (node (lf 64327135158293) (lf 100066832859164) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129722695761) (lf 972862741059141644) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87420906365063) (lf 79173293465616) (lf 140749836845094) (lf 87420906365063)) (node (lf 1107989974287311026) (lf 900812294115098640) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 778333) (lf 9297942726354516951070) (lf 778333) (lf 778333)) (node (lf 135805122822326) (lf 137999715713060) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10256777044239291965446) (lf 1597566) (lf 140753058463814) (lf 10256777044239291965446)) (node (lf 4362592287) (lf 95668115193886) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 11275321464) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3514795) (lf 16844980294) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 810742501865848876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 109963377180726) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 109959619477576) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408193) (lf 630578719320277000) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 90119) (lf 3457357) (lf 8560172030501967134728) (lf 90119)) (node (lf 11745468587) (lf 107214061273134) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 117661166649416) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930667) (lf 1130485978969063432) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 110510650499205) (lf 3441021) (lf 738671708118220820) (lf 110510650499205)) (node (lf 1482805) (lf 131954482544752) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 95665565057052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 137998239399950) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 12080930868) (lf 1044936275599605816) (lf 44531361882121)) (node (lf 105565532897448) (lf 783705508455759888) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956932425629850) (lf 94569275310124) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 138003205521446) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038606860) (lf 138551552344092) (lf 1153056759033544792) (lf 10478164998020038606860)) (node (lf 17248559293) (lf 14228455508) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 7822239238048180518958) (lf 7852597349) (lf 7852597349)) (node (lf 3293461) (lf 138004547862608) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3342681) (lf 1153049057083326472) (lf 1597587)) (node (lf 1062952877763674276) (lf 963870386754863158) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15973728458) (lf 138552693194836) (lf 15973728458) (lf 15973728458)) (node (lf 139104127590573) (lf 1130531058946473992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 107212047613968) (lf 1153040261929697302) (lf 1155085)) (node (lf 134702859493557) (lf 98965710602256) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108007568621101266) (lf 1135024762163740700) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139104664576181) (lf 137998642053140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 622659) (lf 1071964470836248644) (lf 14161191059)) (node (lf 2056383) (lf 79173293539344) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 100066833399862) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 101165472284728) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12886196368) (lf 954849988058832926) (lf 12886196368) (lf 12886196368)) (node (lf 97926681079912863791333380) (lf 131952938975276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 963869284760207412) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 1130533264412213352) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 1153029266142167052) (lf 13221568645)) (node (lf 131403384971407) (lf 109962102505544) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716465226405969936) (lf 16912466044) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192058031) (lf 738675560435449868) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 94567664820356) (lf 963877532305375248) (lf 1044925280483409956) (lf 94567664820356)) (node (lf 65424767508503) (lf 1080943082922541072) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691900407449987498068) (lf 6715389548831227346974) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 69827109511223) (lf 1130531059885998102) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 116560313360530) (lf 16107724912) (lf 1153052359644790852) (lf 116560313360530)) (node (lf 8389107757) (lf 12885426204) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 11275321420) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 1130531062973005892) (lf 3195139) (lf 3195139))) (node (node (lf 10773348927598900822020) (lf 109964250382408) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 100067638165556) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 900825487046672448) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 1130538762373087342) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3244399) (lf 78070694592526) (lf 2617434119)) (node (lf 7583670289) (lf 13087260748) (lf 7583670289) (lf 7583670289)) (node (lf 64327135043605) (lf 11275272220) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 1130533258238197772) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671497359) (lf 1597468) (lf 140750642249766) (lf 10671497359)) (node (lf 1107989974220161174) (lf 92368641392656) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778267) (lf 819742002056183838) (lf 778267) (lf 778267)) (node (lf 66528440393785) (lf 1062939682415673380) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100615985488007) (lf 13087604764) (lf 1071975465952673872) (lf 100615985488007)) (node (lf 8523341879) (lf 109961766567966) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 9297969755648862617644) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 138004279394374) (lf 3211529) (lf 3211529))) (node (node (lf 10847144907794593103878) (lf 94568939356204) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 123157516910646) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 117655797940300) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 9076428662987640897544) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 972852292208869384) (lf 1138821)) (node (lf 15772016811) (lf 1135002774548742190) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710733) (lf 13422805064) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 137997836402696) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900799099506311300) (lf 3359103) (lf 81369229738004) (lf 900799099506311300)) (node (lf 31339638464533) (lf 138549404860536) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 1135007169977434140) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9224480056519836713138) (lf 1130534357884059662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 12215148598) (lf 1062950674377605176) (lf 79724190736521)) (node (lf 499739) (lf 810727106220032016) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 900815594260594734) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 138004547862566) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960965571011592206) (lf 774706001822973982) (lf 9076897092324469669996) (lf 10551960965571011592206)) (node (lf 581699) (lf 1376376) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 9297978763947629002798) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 138005219033168) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 8707529812508821061644) (lf 1409359877)) (node (lf 1062952877763625100) (lf 107214598504502) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15973728398) (lf 14362280022) (lf 15973728398) (lf 15973728398)) (node (lf 1135039063399415980) (lf 1130534357481406472) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 42333143965709) (lf 774708755769425936) (lf 1071946878649942052) (lf 42333143965709)) (node (lf 134702859460757) (lf 9664299024) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568621101206) (lf 774711505488019486) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139104664330421) (lf 1130534358286712852) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220629) (lf 14228676692) (lf 1062957271447371844) (lf 1220629)) (node (lf 1400987) (lf 8855401004873196158992) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 954873083440300104) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 1130533261190987832) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123158188507280) (lf 107212987891742) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111478853765) (lf 98967723868206) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1135006070600597556) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 1130537662458789992) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 140746884169740) (lf 11074183301)) (node (lf 130853629149326) (lf 109962102554696) (lf 130853629149326) (lf 130853629149326)) (node (lf 102158438002440724053245970) (lf 810734797835190300) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1080995317913796782) (lf 828747552983023628) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 25840603750407) (lf 1080943082922860560) (lf 1107975676206120996) (lf 25840603750407)) (node (lf 93696104730989123407855654) (lf 6641539514444890226704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441764553) (lf 774706005379743774) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975031351) (lf 1130538756467507222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 1597560) (lf 129749620490310) (lf 1237015)) (node (lf 16980123837) (lf 14362001436) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401323098192) (lf 1080981569588297814) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3285391) (lf 1098986071620747332) (lf 3285391) (lf 3285391))) (node (node (lf 99517145063557) (lf 131954482937968) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 116560312827956) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 1080973869248512072) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178809) (lf 140754334679156) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 882783596988366862) (lf 10134560903)) (node (lf 11216124835161132335120) (lf 116559172272212) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 119311307530389) (lf 810742494416699420) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419347177) (lf 1130537656284774412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938911367) (lf 1376419) (lf 17180442662) (lf 96217938911367)) (node (lf 66524816023607) (lf 7379472327789397770256) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810635) (lf 954849990877544478) (lf 1810635) (lf 1810635)) (node (lf 66528306077785) (lf 1098968479434702884) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 819742003734659206) (lf 107214061027356) (lf 1062977062656868432) (lf 819742003734659206)) (node (lf 12953575607) (lf 123155906297886) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 900814488574951468) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 138004682096710) (lf 3326217) (lf 3326217))) (node (node (lf 128105521160357) (lf 1080958479508570156) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745161) (lf 12214845494) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110232232) (lf 963886876946251860) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3293509) (lf 7969633025762309292040) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1107960283043250184) (lf 1138823)) (node (lf 7315234853) (lf 963869287243235380) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 16107044940) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1130511267736879112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900812294115631236) (lf 3473791) (lf 9002983966861419020308) (lf 900812294115631236)) (node (lf 93091568025198314593337380) (lf 138549404876924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 954873077803057180) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306159669) (lf 738675560972320788) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 79724123619464) (lf 12886237248) (lf 8781623057767711047736) (lf 79724123619464)) (node (lf 1564861) (lf 900799095412162576) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1135002774884286510) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719085) (lf 138005084799014) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671546511) (lf 810734798842003486) (lf 10671546511) (lf 10671546511)) (node (lf 1663171) (lf 98967589650476) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 7379517383576880857140) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 1130531064315183192) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 76971182964748) (lf 2483134469)) (node (lf 7449468971) (lf 107215269232704) (lf 7449468971) (lf 7449468971)) (node (lf 44535388905489) (lf 15033368672) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856929839) (lf 1130538755527983112) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000834017446539126980612) (lf 878297594512916496) (lf 882795691616272420) (lf 81000834017446539126980612)) (node (lf 9002857885867424759956) (lf 131951059927056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882133) (lf 864783498035593246) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135041812513849524) (lf 85222217793558) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46731190509573) (lf 14362894422) (lf 140750642348100) (lf 46731190509573)) (node (lf 4362575925) (lf 1134986279257047056) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 109962438049864) (lf 1843423) (lf 1843423)) (node (lf 141303419248833) (lf 140754334187576) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 352291) (lf 89620801896478) (lf 352291) (lf 352291)) (node (lf 1026930679425286276) (lf 11677564974) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 900819989085880374) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 1130534364192292972) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1071933684510752780) (lf 1105927)) (node (lf 4362461229) (lf 116561319460940) (lf 4362461229) (lf 4362461229)) (node (lf 16309215443) (lf 86869471903772) (lf 16309215443) (lf 16309215443)) (node (lf 7584211053) (lf 85221546967052) (lf 7584211053) (lf 7584211053))) (node (node (lf 9961448981879765196806) (lf 1134996725959720976) (lf 1153051257985663012) (lf 9961448981879765196806)) (node (lf 135802505339063) (lf 711647914417700880) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866687700) (lf 6715398556030482104350) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805928259798) (lf 1130504672546062372) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47832447049751) (lf 16913031292) (lf 140751984590918) (lf 47832447049751)) (node (lf 1135012671898681516) (lf 16912449564) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 141302345474265) (lf 123156577583200) (lf 141302345474265) (lf 141302345474265)) (node (lf 3350935) (lf 140750642962500) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 138551552704636) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 12080578612) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044872) (lf 9298113886230101524552) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506491) (lf 5534653800828964536328) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 140747018387470) (lf 9740205138888510980100)) (node (lf 92487031301390908245950482) (lf 1080981571400237142) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007239381) (lf 1080958476085461020) (lf 134705007239381) (lf 134705007239381)) (node (lf 140753663541480) (lf 140754333827084) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6420178585566483398790) (lf 11544059948) (lf 17180524582) (lf 6420178585566483398790)) (node (lf 1405189058732695606) (lf 774698309201002512) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827019) (lf 1134993975972691998) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466164312) (lf 140754334023716) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 963870386419851398) (lf 13086851100) (lf 1071986461069115472) (lf 963870386419851398)) (node (lf 12819292319) (lf 10604232734) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 1080958476085723180) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 138005219033158) (lf 3293453) (lf 3293453))) (node (node (lf 127555698237604) (lf 107213927415852) (lf 127555698237604) (lf 127555698237604)) (node (lf 128106595131529) (lf 117660629778496) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261412394) (lf 1135039055949430896) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3227975) (lf 738665110377365512) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 882780298453483528) (lf 90117)) (node (lf 1400875) (lf 819750800632234030) (lf 1400875) (lf 1400875)) (node (lf 127557845983368) (lf 12885934144) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040943787) (lf 698139315229851656) (lf 16040943787) (lf 16040943787))) (node (node (lf 92918464454791) (lf 3375485) (lf 9076861011850404134926) (lf 92918464454791)) (node (lf 16308953267) (lf 117660831432790) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 819750793317302300) (lf 121510330671253) (lf 121510330671253)) (node (lf 111830139851395719213236274) (lf 85221681184782) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 44531361898505) (lf 11677491246) (lf 7969876246530466807864) (lf 44531361898505)) (node (lf 106115288703145) (lf 8855220860888101011472) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 954857690277511212) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 16844898342) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 13087211548) (lf 140753998102608) (lf 1269899)) (node (lf 12953575609) (lf 12886278208) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 1135001672554086444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 127553751547984) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3490135) (lf 140746615816200) (lf 1335435)) (node (lf 130304812884133) (lf 98964100112436) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 123159530176596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091621) (lf 972862740790706184) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 9664225296) (lf 82468070014998) (lf 11476787339)) (node (lf 134702322573477) (lf 11275468816) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748119) (lf 138546787221532) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305913909) (lf 882790749048438804) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422740499) (lf 13423370312) (lf 972885277557702724) (lf 3422740499)) (node (lf 1564851) (lf 1080943082922934288) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 900819992307105846) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 1130511270958104632) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15100797073) (lf 900827138461597726) (lf 15100797073) (lf 15100797073)) (node (lf 46734412128261) (lf 116559775957036) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 1008905279020564532) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 1130538760896692312) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 882782498147827724) (lf 9463472261)) (node (lf 61026049810447) (lf 963880284506996808) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750363153) (lf 16107159664) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194347) (lf 1130484879725854732) (lf 16175194347) (lf 16175194347))) (node (node (lf 774698310208405636) (lf 900827137522073616) (lf 1044925280483328036) (lf 774698310208405636)) (node (lf 65424767508531) (lf 774698303697944592) (lf 65424767508531) (lf 65424767508531)) (node (lf 66526963769429) (lf 1134999475678314526) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440377431) (lf 137998776188950) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 117110136283269) (lf 16107044899) (lf 1153049061109858372) (lf 117110136283269)) (node (lf 4094074909) (lf 11677319196) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 131952670539852) (lf 1843297) (lf 1843297)) (node (lf 1157563658807279808) (lf 972885282054144068) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1351717) (lf 100066833752118) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 11677925422) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 8855401025763917086774) (lf 7986798631) (lf 7986798631)) (node (lf 3244337) (lf 140754334613612) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543626759) (lf 3244397) (lf 1153052355886694412) (lf 1543626759)) (node (lf 7583686673) (lf 13087211596) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610181) (lf 109962437656604) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584194665) (lf 1044920335097200652) (lf 7584194665) (lf 7584194665))) (node (node (lf 96216999387271) (lf 107212048416784) (lf 107756837699622) (lf 96216999387271)) (node (lf 9076653869361651925142) (lf 92368641032208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 783713205037154334) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 1130522264732368932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488019) (lf 89620801110044) (lf 1108015258624950342) (lf 100615985488019)) (node (lf 8523358271) (lf 98966650126366) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 138549740421244) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 118757658394694) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 819749701120606252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 12214435894) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 1135017065716875336) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440961) (lf 630578719991365640) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548871) (lf 3490125) (lf 8707745983091911983112) (lf 548871)) (node (lf 11611234443) (lf 1080959579020197934) (lf 11611234443) (lf 11611234443)) (node (lf 5167996939) (lf 131954818023496) (lf 5167996939) (lf 5167996939)) (node (lf 62129722712141) (lf 738675560167014408) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 110512261111941) (lf 3473789) (lf 81369229475860) (lf 110512261111941)) (node (lf 31339638579221) (lf 1135039060579942512) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 1135002771930857500) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 1130531059349127182) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957261) (lf 12080144436) (lf 140749836959800) (lf 5435957261)) (node (lf 105565532881064) (lf 7822230214356251344912) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810525) (lf 810743601713020974) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 127553751547942) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663780156267462668) (lf 10939777052) (lf 9076861061328427384936) (lf 85837127663780156267462668)) (node (lf 17248559289) (lf 14362673238) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 7896026214343152943150) (lf 7047258181) (lf 7047258181)) (node (lf 3162391) (lf 138004682096720) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 9076861008551869251592) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 963877534855512118) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14899822734) (lf 14228111444) (lf 14899822734) (lf 14899822734)) (node (lf 1135039063399416036) (lf 1062934733338279944) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740957888523) (lf 711647910458277904) (lf 9076861016248450646038) (lf 24740957888523)) (node (lf 101716973625493) (lf 100065222246416) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917878962176150) (lf 138546787581980) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 134706483601589) (lf 1044920335634071572) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013723795) (lf 1597516) (lf 140750642266180) (lf 12013723795)) (node (lf 1466539) (lf 954842293893496848) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1135007172930797622) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902529086) (lf 138001057972280) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15033680016) (lf 963877533244899358) (lf 15033680016) (lf 15033680016)) (node (lf 97926681115941660810297348) (lf 11543707692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 8855446060660679245876) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 1071984265065775208) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 76971183226892) (lf 10000375941)) (node (lf 131404458745999) (lf 109964249989192) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716473473078722576) (lf 92369580179484) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 1130493675819008012) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 1008913528579162128) (lf 1062939679261327396) (lf 1171471)) (node (lf 30239992635415) (lf 1134986279256293392) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900403601495457864) (lf 7379472335485979164702) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528440148023) (lf 1071941933532561430) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 954862087049461892) (lf 983075) (lf 1153055658179723332) (lf 954862087049461892)) (node (lf 8389107741) (lf 13422362652) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348696) (lf 1080980470076670036) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3219847) (lf 1062957274601717828) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 11274911779) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 105565196386356) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1135012667535753280) (lf 16577847527) (lf 16577847527)) (node (lf 3359031) (lf 140754334629998) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 140747018125326) (lf 4764917767)) (node (lf 7583834129) (lf 963886881576763476) (lf 7583834129) (lf 7583834129)) (node (lf 102762974726248130400632900) (lf 138549740404764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1071941932861472780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745239183) (lf 10940039198) (lf 5369282598) (lf 11745239183)) (node (lf 1515577) (lf 92368641441808) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 7822320294045380313118) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440295513) (lf 1130533259848810532) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 118208171532423) (lf 94568939094044) (lf 1098997064119550032) (lf 118208171532423)) (node (lf 4228243487) (lf 10603823134) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 7379517379178834346028) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 129752774836294) (lf 3227913) (lf 3227913))) (node (node (lf 10847144912192639614982) (lf 107213927055404) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333810761) (lf 131953610063926) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992019110461640) (lf 117656200593484) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178821) (lf 1152998479547695112) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1044909887320539144) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1135014320159031342) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 14227767372) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 828747552714588168) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7379454313395251101828) (lf 3383707) (lf 1098959680724058132) (lf 7379454313395251101828)) (node (lf 64325255864357) (lf 138551552344184) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 100064014286876) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1130538755930636302) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 12214362166) (lf 1107986671322398776) (lf 9731956877)) (node (lf 1007677) (lf 7379517363785671557136) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 95668786528302) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675216444) (lf 130852286480422) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399830) (lf 878296495940796446) (lf 1153055660864077932) (lf 10551960982613777399830)) (node (lf 614467) (lf 16912810108) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 819750798149206062) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 17181139024) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 738667310071709708) (lf 2483101701)) (node (lf 1433647) (lf 1135007172595253302) (lf 1433647) (lf 1433647)) (node (lf 130856783528078) (lf 138552827412566) (lf 130856783528078) (lf 130856783528078)) (node (lf 1135037413930598572) (lf 1098963530357309448) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42334217707533) (lf 774698305241579536) (lf 140748494520356) (lf 42334217707533)) (node (lf 134702322458773) (lf 116557896908816) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 783718704742776862) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134705544077493) (lf 1130537656821645332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29139004465171) (lf 14362001443) (lf 1071964470836330564) (lf 29139004465171)) (node (lf 2056363) (lf 1080943083460100112) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 963880282695057480) (lf 6376054815) (lf 6376054815)) (node (lf 141304224686305) (lf 1130534360702631992) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15033958544) (lf 1134996726899245086) (lf 15033958544) (lf 15033958544)) (node (lf 125907571875973) (lf 100067235512366) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 900819986133090358) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 1108013062084804712) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 972854491232206860) (lf 13221666949)) (node (lf 1071961176664260750) (lf 109959619084355) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 819741997224149020) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 1130504670935449612) (lf 1974385) (lf 1974385))) (node (node (lf 81604190059559036492267526) (lf 1080971122617221136) (lf 140748494864420) (lf 81604190059559036492267526)) (node (lf 93696104730989123407855638) (lf 6715326490739862650896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 9297933719155262193694) (lf 123709622509769) (lf 123709622509769)) (node (lf 113038991888536552793096246) (lf 140754333909014) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 30238650327059) (lf 16912449571) (lf 130849266335814) (lf 30238650327059)) (node (lf 12685058221) (lf 15033171996) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 117659019444310) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293443) (lf 1130537660042870852) (lf 3293443) (lf 3293443))) (node (node (lf 125906229469349) (lf 11275624568) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852103) (lf 117659824472116) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282196226605860044900) (lf 109959216463944) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277113) (lf 140753998405750) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134610055) (lf 3391859) (lf 1153029266276384782) (lf 10134610055)) (node (lf 1369155863667130384) (lf 116556286296131) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 134704470319301) (lf 819749693805658140) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153054011731837160) (lf 1107970729880502284) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671480967) (lf 1376323) (lf 118753162035238) (lf 10671480967)) (node (lf 66524816023605) (lf 774698305845559312) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056413) (lf 963857190132301854) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 1130537657895387172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 963857191810515078) (lf 109955995164700) (lf 1071984262045827152) (lf 963857191810515078)) (node (lf 12953575599) (lf 131951999451166) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 954857684640301100) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 134150821412934) (lf 3178765) (lf 3178765))) (node (node (lf 128104447385737) (lf 1080971124496269356) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 109964048269376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992018976014504) (lf 116556689244244) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3342661) (lf 1152999579059339272) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 140746615734280) (lf 1204359)) (node (lf 7315234829) (lf 1008913530995081268) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947140) (lf 983116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 85221278531592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1006739467) (lf 3506559) (lf 9076861015148939018260) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 138546921832515) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 109959216431132) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329415253) (lf 1130493676355878932) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 12885450816) (lf 9076861034940148318264) (lf 1204243)) (node (lf 1548467) (lf 7822320286348798918672) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 95668786937902) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719069) (lf 138005219033126) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14966579351) (lf 819744752982736926) (lf 14966579351) (lf 14966579351)) (node (lf 1728707) (lf 100067101294636) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 7896026217641687826484) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 1062968269717995608) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 7969822179145682452492) (lf 4630618117)) (node (lf 3154436111) (lf 1080969474624847936) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192781) (lf 138553498501216) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 140747891343368) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95117487743115) (lf 810737552788455440) (lf 882795692287361060) (lf 95117487743115)) (node (lf 9002839869819446395028) (lf 9664659472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 900812295054622750) (lf 53332287348809) (lf 53332287348809)) (node (lf 1103514964915290292) (lf 137998775926806) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801187861) (lf 15033172003) (lf 8560262135479863541828) (lf 46732801187861)) (node (lf 4362575917) (lf 1134986279391297552) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 1135017068535447624) (lf 15101321375) (lf 15101321375)) (node (lf 141304157569248) (lf 107762541969476) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 417827) (lf 107212987940894) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 116559910174766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 9298059833138968330294) (lf 7986864231) (lf 7986864231)) (node (lf 3309863) (lf 1099008061853302892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 140746884251660) (lf 1006706695)) (node (lf 3154485265) (lf 117658683621452) (lf 3154485265) (lf 3154485265)) (node (lf 14430134419) (lf 86869874556956) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 137998105100300) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87420906365067) (lf 1134986279256612880) (lf 1153055656032239652) (lf 87420906365067)) (node (lf 135802102669463) (lf 774711504548495376) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311374647496) (lf 7379481342685233922078) (lf 119311374647496) (lf 119311374647496)) (node (lf 135805928259766) (lf 882795697320525860) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10256632915856606773254) (lf 1032227) (lf 1062977062656868422) (lf 10256632915856606773254)) (node (lf 1564735) (lf 1032220) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 131952670605424) (lf 15101305049) (lf 15101305049)) (node (lf 3416479) (lf 140754334285892) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436549) (lf 11275624574) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 138550545711156) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860028488) (lf 963880279473832008) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522875) (lf 630578717172793352) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 972855590743834638) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 117658683899990) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237781) (lf 94566053412892) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663525096) (lf 85221680922638) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1187857) (lf 11543273516) (lf 140751984590886) (lf 1187857)) (node (lf 1405189058732695604) (lf 6641611572038928285712) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 2056415) (lf 810742502201393196) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164280) (lf 138001057775654) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 237595) (lf 116553870237724) (lf 1108015258624950352) (lf 237595)) (node (lf 12819226783) (lf 11544100908) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 1135001672419475500) (lf 1925315) (lf 1925315)) (node (lf 3211535) (lf 17181139014) (lf 3211535) (lf 3211535))) (node (node (lf 127554691563656) (lf 1135001675037114412) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107668906121) (lf 123158187999296) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 698134917183275016) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 738665111048454152) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 882780299124572168) (lf 286725)) (node (lf 3154485291) (lf 864786796906020910) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296242312) (lf 13422395464) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224444023324234301610) (lf 1130484879457419272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499207) (lf 3391869) (lf 1153052356020912142) (lf 110510650499207)) (node (lf 16308920467) (lf 123158389522528) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 1008901980485435420) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 137998239318030) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957263) (lf 13087653934) (lf 1153029269094957112) (lf 5435957263)) (node (lf 105565532897460) (lf 783705508053106704) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 94569275260972) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 10402529318) (lf 1007731) (lf 1007731))) (node (node (lf 10478164980977407000588) (lf 138549404860444) (lf 9076861052532334362712) (lf 10478164980977407000588)) (node (lf 17248559295) (lf 13423149128) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 6715425586424339398702) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 138004279394384) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3178841) (lf 8560262102494514708488) (lf 1597579)) (node (lf 130303739076749) (lf 98966986276916) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681615) (lf 131955623329876) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823917) (lf 1130522262853320712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624270987) (lf 13087408144) (lf 972859988790345750) (lf 13624270987)) (node (lf 134702322573461) (lf 94567664025616) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881943) (lf 8456339484) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727329169461) (lf 85222083837972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 622627) (lf 1044942872669372484) (lf 10134659219)) (node (lf 1564843) (lf 79172890886160) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 963870387090407478) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 101165472202808) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15101075615) (lf 89620801486878) (lf 15101075615) (lf 15101075615)) (node (lf 97926681115943860034904130) (lf 117659287601196) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 954862085102796852) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 140754334449752) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 7969876222341210996748) (lf 10000343173)) (node (lf 61026049777679) (lf 1080973869248479299) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843385361) (lf 16912449656) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090799) (lf 698140415009931276) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 94567664820362) (lf 107212048007184) (lf 140748494782500) (lf 94567664820362)) (node (lf 31339772698647) (lf 783705503086903312) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 92369580965918) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440377399) (lf 137998776270870) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 98966046916740) (lf 16107462768) (lf 9076861041537218084932) (lf 98966046916740)) (node (lf 8389107765) (lf 12080021532) (lf 8389107765) (lf 8389107765)) (node (lf 53332690018385) (lf 11275272268) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162371) (lf 1130522266879852612) (lf 3162371) (lf 3162371))) (node (node (lf 10773132750418740527108) (lf 109962437656611) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821732469624815622) (lf 138550143057966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 963870384271835190) (lf 6912794663) (lf 6912794663)) (node (lf 3309875) (lf 1130537662861443182) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 738668406764765198) (lf 2617368583)) (node (lf 4362444817) (lf 138551552344140) (lf 4362444817) (lf 4362444817)) (node (lf 48933972254741) (lf 11274911772) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194641) (lf 1130531059214909452) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731956871) (lf 1335324) (lf 107757508788262) (lf 9731956871)) (node (lf 1107986675685277846) (lf 963862688898400272) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 761931) (lf 7379508364282998194206) (lf 761931) (lf 761931)) (node (lf 66528440393833) (lf 1044925283906158628) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118208171532435) (lf 107212987154460) (lf 1044953867785797712) (lf 118208171532435)) (node (lf 4228309039) (lf 100066161770526) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 8855220876281263800364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 138003205521478) (lf 3383707) (lf 3383707))) (node (node (lf 10846928735012479320070) (lf 864785697394393132) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 116560447045686) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388457) (lf 963886874261880908) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506497) (lf 7969624018563054534664) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539277) (lf 1153029265873731592) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 95668451344430) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 13422755912) (lf 1925323) (lf 1925323)) (node (lf 68726792478797) (lf 1130493675550572552) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 110512261177481) (lf 3506557) (lf 1098959680723795988) (lf 110512261177481)) (node (lf 64325255864371) (lf 131949851967555) (lf 64325255864371) (lf 64325255864371)) (node (lf 9002984002601856041108) (lf 900819985864507420) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 1062934733740933134) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957257) (lf 13087703092) (lf 972878680488017976) (lf 5435957257)) (node (lf 516157) (lf 810727105817378832) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 819750800967778350) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 138004279394342) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 13087260700) (lf 1153052362060709992) (lf 1302559)) (node (lf 1153027620231151800) (lf 15033761888) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 8855256906177794457646) (lf 7047258149) (lf 7047258149)) (node (lf 3211543) (lf 134150821412944) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3391835) (lf 639588118269378572) (lf 1089541)) (node (lf 1062952877763674252) (lf 100066497855542) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15973564558) (lf 123159664394326) (lf 15973564558) (lf 15973564558)) (node (lf 9298240007368016167084) (lf 1130533257969762312) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42333143932939) (lf 878288798419763216) (lf 1153056754604359702) (lf 42333143932939)) (node (lf 134702591025317) (lf 105562780467216) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 8456699932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461525) (lf 1130531059751780372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161436819) (lf 14228414548) (lf 972885277557784644) (lf 14161436819)) (node (lf 1466523) (lf 9298113855443775946768) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 100066833449014) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902398014) (lf 1130522266074546232) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15033958558) (lf 1080950779504255006) (lf 15033958558) (lf 15033958558)) (node (lf 97926681115943859833552900) (lf 138550008840236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 9298167918430513791028) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 1130534363923857512) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 972854491232124940) (lf 11074117765)) (node (lf 104465350082702) (lf 1135017065582231619) (lf 104465350082702) (lf 104465350082702)) (node (lf 1728595) (lf 774706000279355420) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 85221546704908) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603766799) (lf 1080943082922598416) (lf 1071946878650286116) (lf 25840603766799)) (node (lf 65424633258007) (lf 79173293146128) (lf 65424633258007) (lf 65424633258007)) (node (lf 12691900407449987481672) (lf 774706002426953758) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69826975260759) (lf 1130534358420930582) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 954862087049461892) (lf 1335416) (lf 118753162035270) (lf 954862087049461892)) (node (lf 12953559221) (lf 622620) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 116559507816532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227907) (lf 1130533261996294212) (lf 3227907) (lf 3227907))) (node (node (lf 95119098552453) (lf 13087604812) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 109963242962996) (lf 48933166964805) (lf 48933166964805)) (node (lf 135255904026855) (lf 963875881427320896) (lf 135255904026855) (lf 135255904026855)) (node (lf 3408183) (lf 1130538762775740532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3342703) (lf 9076626824669780443150) (lf 4765048839)) (node (lf 1369155863667130412) (lf 1008922877850550356) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 102762974726248130400632852) (lf 11275321372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 1130534357749841932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96217938911371) (lf 10603749406) (lf 118753161953318) (lf 96217938911371)) (node (lf 35737953558581) (lf 6420241635954756255760) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 9298059819944828796958) (lf 1827037) (lf 1827037)) (node (lf 66528440295481) (lf 1071946881670430756) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 118209782210711) (lf 107213926793244) (lf 1108004263508508752) (lf 118209782210711)) (node (lf 8523341871) (lf 116558836432926) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 9297978762848117375020) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 138004547862598) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952352403462) (lf 963864889196724268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 12214796342) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461608) (lf 131949449314380) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195205) (lf 639585918575034376) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 1062924286098456584) (lf 1335429)) (node (lf 1417261) (lf 954862087988478004) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 14362001484) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1130504670667014152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 900812293645844612) (lf 3408255) (lf 972858889278717972) (lf 900812293645844612)) (node (lf 64325255864341) (lf 10939777144) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254355) (lf 1135012667535654940) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727597867123) (lf 140754333843470) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956873) (lf 13087719478) (lf 140749837041720) (lf 9731956873)) (node (lf 417835) (lf 819734302119346192) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1008901985317683246) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050138345532) (lf 138004682096678) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960982613777399822) (lf 783713201077731358) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 1376382) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1080959575597350958) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 17181925456) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 8707601870102859120652) (lf 4630585349)) (node (lf 3154468903) (lf 100066497904694) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 14362329174) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399366828) (lf 1130537656016338952) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 42333143932933) (lf 878296495001272336) (lf 828752496758816804) (lf 42333143932933)) (node (lf 6936804533563976614036) (lf 117657408552976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 810740302507048990) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 1130538756333289492) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46731190509587) (lf 14362632278) (lf 1098986069003206724) (lf 46731190509587)) (node (lf 9224227824150015983770) (lf 9298239956233342550032) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 1008916278968844360) (lf 8523603999) (lf 8523603999)) (node (lf 141304224686273) (lf 1130537659237564472) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 303139) (lf 1134993975838007326) (lf 303139) (lf 303139)) (node (lf 1026937276696404162) (lf 105564793733166) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986815079) (lf 7822320307239519846454) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 1130538761970434152) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 1044912086343876620) (lf 13221798021)) (node (lf 130854635823246) (lf 109964250038344) (lf 130854635823246) (lf 130854635823246)) (node (lf 16309199059) (lf 900806791724777500) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 882790748511567884) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961448974183116652550) (lf 89619862323216) (lf 8707908128071660404772) (lf 9961448974183116652550)) (node (lf 135802102669491) (lf 711647914015047696) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622493385) (lf 774706005782396958) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805995245751) (lf 90170355662884) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836371475) (lf 16912769148) (lf 17180524614) (lf 47830836371475)) (node (lf 16980091061) (lf 16107044892) (lf 16980091061) (lf 16980091061)) (node (lf 15101321433) (lf 1135024765116842070) (lf 15101321433) (lf 15101321433)) (node (lf 3318163) (lf 1107993270875504708) (lf 3318163) (lf 3318163))) (node (node (lf 125905424130181) (lf 13087604856) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874311) (lf 123157382692916) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 109959619117128) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359035) (lf 140754334695542) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3252619) (lf 972855590743752718) (lf 1122313)) (node (lf 1466419) (lf 116561319805012) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 94563100622876) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124990184) (lf 1130538755796418572) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222791) (lf 1597608) (lf 129749620490278) (lf 11745222791)) (node (lf 1405158271937331252) (lf 8855211853688846254096) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810587) (lf 1080950780444147742) (lf 1810587) (lf 1810587)) (node (lf 66528305946681) (lf 1130538757407031332) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 963870386419851410) (lf 109964249595932) (lf 1108013059601662032) (lf 963870386419851410)) (node (lf 12953575583) (lf 10604183582) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 963864884029259820) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 138005084799046) (lf 3195149) (lf 3195149))) (node (node (lf 128105521160329) (lf 94568939716652) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 12885524544) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 1080981566769725526) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 675614713446580232) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 972852292208951304) (lf 1335431)) (node (lf 59926403915789) (lf 1080962874132160564) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 16912449612) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091627) (lf 137997836664840) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 3539327) (lf 1153055654958497812) (lf 9597722763)) (node (lf 101716973740197) (lf 138551552360572) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 116553870311452) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867093) (lf 85222083575828) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 13087801408) (lf 1153051259327840312) (lf 1543675923)) (node (lf 1548459) (lf 8855337954478412857360) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 900818892795478068) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719037) (lf 17181138982) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12819095695) (lf 819741998096760862) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 819754096281436212) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 1130533263338471512) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 8707691942095406694412) (lf 2483200005)) (node (lf 7449468967) (lf 109956263641123) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395921) (lf 15033417824) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324271) (lf 140754333794312) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95117487743109) (lf 864780748316999696) (lf 7969876235535350530084) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 138548129792016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 954855490583167006) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135041811574325428) (lf 1130504671606538262) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10182981046450943836164) (lf 15033720928) (lf 8707836088069808390212) (lf 10182981046450943836164)) (node (lf 4362575901) (lf 10603446300) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 109962438099016) (lf 1827031) (lf 1827031)) (node (lf 141304157569216) (lf 138001863196740) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1351843) (lf 94569275613228) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 117659421818926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927751) (lf 900819989488533558) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 1130537662727225452) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3359083) (lf 8707836057283482812428) (lf 1543577607)) (node (lf 7583686701) (lf 123156241842252) (lf 7583686701) (lf 7583686701)) (node (lf 16309182611) (lf 94569274638364) (lf 16309182611) (lf 16309182611)) (node (lf 7584211049) (lf 85221547048972) (lf 7584211049) (lf 7584211049))) (node (node (lf 96216999387275) (lf 1135014318145765392) (lf 972878680487821350) (lf 96216999387275)) (node (lf 135801968418967) (lf 819747500822282256) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687688) (lf 8855220868584682405918) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805928128694) (lf 1130511269615927332) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10256777031044682629126) (lf 1335422) (lf 1071984262045827142) (lf 10256777031044682629126)) (node (lf 4362592311) (lf 11275583518) (lf 4362592311) (lf 4362592311)) (node (lf 17248821469) (lf 131952670654576) (lf 17248821469) (lf 17248821469)) (node (lf 3449251) (lf 10402529350) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113757855906) (lf 13087604862) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259986953) (lf 12080627764) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 1080973870188331080) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 6789032397843495747592) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989884648439812) (lf 3449251) (lf 1071934784022380558) (lf 1188989884648439812)) (node (lf 12148170899) (lf 117660831383638) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 1135001672419213340) (lf 134704738771141) (lf 134704738771141)) (node (lf 1990771) (lf 137998239055886) (lf 1990771) (lf 1990771))) (node (node (lf 1140973581) (lf 13087637548) (lf 1108015258624950310) (lf 1140973581)) (node (lf 106115288719541) (lf 6715398548333900709904) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 864785697729937452) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466033208) (lf 107762541953062) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 253979) (lf 131954482479132) (lf 140753326932048) (lf 253979)) (node (lf 864796144030826654) (lf 11678318638) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925283) (lf 94566456328236) (lf 1925283) (lf 1925283)) (node (lf 3244303) (lf 17181925446) (lf 3244303) (lf 3244303))) (node (node (lf 1044936279962452104) (lf 1135014320024813612) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 127557845983428) (lf 131954281152576) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906726091) (lf 1130480481410842632) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 74771488620552) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 7969876220142187741192) (lf 548869)) (node (lf 7181033515) (lf 900827139535339566) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 116561655005256) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 698140414741495816) (lf 1941613) (lf 1941613))) (node (node (lf 110512261111943) (lf 3416479) (lf 675621313334919188) (lf 110512261111943)) (node (lf 8929043885775664726162) (lf 131949449314371) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406084) (lf 1080959575597105180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662547) (lf 85221681266702) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957193) (lf 12080021539) (lf 101160439038008) (lf 1140957193)) (node (lf 101717040857256) (lf 9297942718657935556624) (lf 101717040857256) (lf 101717040857256)) (node (lf 1663131) (lf 1135001675372658732) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 16844980262) (lf 1007723) (lf 1007723))) (node (node (lf 10478164998020038606868) (lf 138546787147804) (lf 1153051261475323992) (lf 10478164998020038606868)) (node (lf 12953559225) (lf 1376332) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 819750794793762862) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 129752774836304) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3277145) (lf 1153040260990173192) (lf 1335443)) (node (lf 846771849111306380) (lf 900827140072210486) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845455) (lf 14228062292) (lf 16040845455) (lf 16040845455)) (node (lf 139104396091565) (lf 1044920334828765192) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7453250302387237781643) (lf 79169333723152) (lf 140747555340310) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 95667175669776) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 116556286296092) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576213) (lf 137998641971220) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 1335372) (lf 1062957271447289924) (lf 12013707411)) (node (lf 1564827) (lf 1134986279256686608) (lf 1564827) (lf 1564827)) (node (lf 138553499295956) (lf 1008906383364194358) (lf 138553499295956) (lf 138553499295956)) (node (lf 9335178535360133824700) (lf 138001057890360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15101075601) (lf 107212987531294) (lf 15101075601) (lf 15101075601)) (node (lf 97926090784102505085681668) (lf 123156845821996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 963869284357554228) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 1062977065811017832) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 8707745985290935238668) (lf 11074084997)) (node (lf 91277957943849737030778894) (lf 1080973874818842696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192721) (lf 1032312) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 1130485979237498892) (lf 16175194343) (lf 16175194343))) (node (node (lf 94567463469188) (lf 963859940119330832) (lf 972867685371740196) (lf 94567463469188)) (node (lf 65424767508519) (lf 900799095143366672) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526963769417) (lf 6420241643651337650206) (lf 66526963769417) (lf 66526963769417)) (node (lf 69827109511255) (lf 1130522263792844822) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 116558232961156) (lf 16107044931) (lf 1153051260133146692) (lf 116558232961156)) (node (lf 4094009373) (lf 12214255644) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 138549740404812) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 1044942876092203076) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923200854310916) (lf 109962438402120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504384708614) (lf 11677974574) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 1008906380545622070) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 1108016360619688046) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3162479) (lf 738668409583337486) (lf 4764852231)) (node (lf 7583834157) (lf 10939777100) (lf 7583834157) (lf 7583834157)) (node (lf 64327403610133) (lf 117659019165724) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584161873) (lf 1062934733606715404) (lf 7584161873) (lf 7584161873))) (node (node (lf 96217938927759) (lf 548892) (lf 972885277557686310) (lf 96217938927759)) (node (lf 1107989974287310998) (lf 1080956279210246160) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 778315) (lf 810734802801426462) (lf 778315) (lf 778315)) (node (lf 66528440393817) (lf 1130531060825522212) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 118209782145171) (lf 11275624476) (lf 1062968266563715152) (lf 118209782145171)) (node (lf 4228309023) (lf 105563719991326) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 9297942734051098345516) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 127553751547974) (lf 3178761) (lf 3178761))) (node (node (lf 10847144912193109418018) (lf 900827139401121836) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166948361) (lf 117659958689846) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 1135023662652096588) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522881) (lf 8559919828922833928200) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 74772159971336) (lf 1106053)) (node (lf 11745452171) (lf 95665565229102) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 138551887888456) (lf 1663115) (lf 1663115)) (node (lf 68726792478765) (lf 85221278269448) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 756683911430455428) (lf 3539325) (lf 828743700665794580) (lf 756683911430455428)) (node (lf 64324987412501) (lf 131954482593904) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 100060658843676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 1071941932995690510) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389073414974177288) (lf 12214255651) (lf 1044936275599687736) (lf 10035389073414974177288)) (node (lf 499763) (lf 9297969740255699828752) (lf 499763) (lf 499763)) (node (lf 6510321741) (lf 864786797241565230) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 129752774836262) (lf 2072701) (lf 2072701))) (node (node (lf 10551816850382935736334) (lf 92369580482590) (lf 9076870070726705397868) (lf 10551816850382935736334)) (node (lf 565315) (lf 16107503728) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 819750797746552878) (lf 7852630117) (lf 7852630117)) (node (lf 3277079) (lf 138005084799056) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3440987) (lf 1152999579327774732) (lf 872488965)) (node (lf 8707709974640019669132) (lf 100063611740214) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528078) (lf 131955757547606) (lf 130856783528078) (lf 130856783528078)) (node (lf 1080994218402152620) (lf 1071941932593037320) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 24740957921293) (lf 107213659176976) (lf 90165322498084) (lf 24740957921293)) (node (lf 134702591025301) (lf 109960827043856) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068054) (lf 138546921832476) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139104664461493) (lf 1130533258775068692) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 1044942872669454404) (lf 7748434236364146507923)) (node (lf 2056371) (lf 954842294296150032) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 109962437689416) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544365527102) (lf 1130531062167699512) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123158188507280) (lf 1080971123556745246) (lf 123158188507280) (lf 123158188507280)) (node (lf 125908377215173) (lf 11543756844) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 98964503199796) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309861) (lf 1099005862830047336) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 1044912086343794700) (lf 13221601413)) (node (lf 130854635823274) (lf 1135017070347386952) (lf 130854635823274) (lf 130854635823274)) (node (lf 5839167571) (lf 783713199668314140) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 137998104838156) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603750411) (lf 1080953530431176720) (lf 1098968476817162276) (lf 25840603750411)) (node (lf 65424633159703) (lf 6420178585559972954128) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509781) (lf 8855211861385427648542) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975260727) (lf 1107970730551590934) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 116560313360516) (lf 983107) (lf 127550328799302) (lf 116560313360516)) (node (lf 12953559213) (lf 14227767324) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 1135023665605214292) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260675) (lf 1130534361507938372) (lf 3260675) (lf 3260675))) (node (node (lf 125905692598437) (lf 116561320149076) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 12080218164) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1135012667670364224) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 140753864188020) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 1153022669206519822) (lf 9597689991)) (node (lf 1369155862459154448) (lf 1080980471888609364) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 134704738771155) (lf 783720896249823260) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303419363561) (lf 1098963530625744908) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671480971) (lf 13087522846) (lf 127550328717350) (lf 10671480971)) (node (lf 66524279136309) (lf 6715389541134645952528) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810643) (lf 1134993975838081054) (lf 1810643) (lf 1810643)) (node (lf 66528440164409) (lf 1130534359360454692) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 118209782145159) (lf 95668450738204) (lf 140751984590928) (lf 118209782145159)) (node (lf 8523341855) (lf 117658348077086) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 819749698637578284) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 130852286480454) (lf 3293449) (lf 3293449))) (node (node (lf 101716168319113) (lf 1008900885470511148) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 138550679928886) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 131949851967564) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227973) (lf 639585919246123016) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1071931485487415304) (lf 1597573)) (node (lf 3020201997) (lf 954870335466537012) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 15033172044) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 882790748243132424) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 900812294115631238) (lf 3441023) (lf 140747421122580) (lf 900812294115631238)) (node (lf 64324987297813) (lf 13087260792) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 109956263641116) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306159701) (lf 1130485979774369812) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731940489) (lf 12885426211) (lf 8560262128882793775160) (lf 9731940489)) (node (lf 94905178124558540946620442) (lf 8855256889685120040976) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 95668786888750) (lf 8389369941) (lf 8389369941)) (node (lf 114852565098911132447113276) (lf 134150821412902) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86441664369572064459407374) (lf 878297595452440606) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 95669054717996) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 963865986225324078) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 1044953871208480856) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1153011673955860492) (lf 1409392645)) (node (lf 3154468879) (lf 107214598553654) (lf 3154468879) (lf 3154468879)) (node (lf 62127843418185) (lf 131956428636256) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 1107970729612066824) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 783715955024183312) (lf 1153022670682914852) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 123154966773776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 819747501761806366) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 140754333892628) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29139004465157) (lf 14362001475) (lf 1107993268392165444) (lf 29139004465157)) (node (lf 1548349) (lf 1080943083862753296) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1080973873006903368) (lf 15101321431) (lf 15101321431)) (node (lf 141304224555201) (lf 1130538758749208632) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 319523) (lf 1135014319085289502) (lf 319523) (lf 319523)) (node (lf 954873085387358340) (lf 109962840309806) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274567) (lf 7896107283534492270646) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 140754334580840) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3260777) (lf 1062926485121794060) (lf 7231862348606289805445)) (node (lf 1071961176664260750) (lf 116559171977292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 1080950779503951900) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 1130511268005314572) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9961448981879765196810) (lf 107212048367632) (lf 9076861023945032040484) (lf 9961448981879765196810)) (node (lf 105015777091735) (lf 9297870661063897497616) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008925627905638600) (lf 6641611579735509680158) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 135805189939383) (lf 137999715450916) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47830836371463) (lf 16912449603) (lf 1044953867785797702) (lf 47830836371463)) (node (lf 16980091053) (lf 983068) (lf 16980091053) (lf 16980091053)) (node (lf 17248821471) (lf 117659019493462) (lf 17248821471) (lf 17248821471)) (node (lf 3326211) (lf 1130538759554515012) (lf 3326211) (lf 3326211))) (node (node (lf 99517413499013) (lf 138549740724348) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 131953475846196) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004680) (lf 954873080219074632) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391803) (lf 5239505895649074839560) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188959098322862084) (lf 3342711) (lf 1044913185855422478) (lf 1188959098322862084)) (node (lf 3691421747) (lf 1080981565829988419) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 963864884028997660) (lf 121510599237829) (lf 121510599237829)) (node (lf 140753663541484) (lf 140747891376140) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745353871) (lf 11543085091) (lf 130849266335782) (lf 11745353871)) (node (lf 1405189058262908980) (lf 9297933711458680799248) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1827027) (lf 86869875294238) (lf 1827027) (lf 1827027)) (node (lf 66527500640313) (lf 140748495478820) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963870385950048390) (lf 10939367452) (lf 140753058463824) (lf 963870385950048390)) (node (lf 12819292335) (lf 138549069316126) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 1008900880974053420) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 135250333057094) (lf 3244301) (lf 3244301))) (node (node (lf 101166412497032) (lf 94566053601324) (lf 101166412497032) (lf 101166412497032)) (node (lf 119310502109321) (lf 116561118134336) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 117656200872022) (lf 7449976939) (lf 7449976939)) (node (lf 3211591) (lf 675614715594063880) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1044909887320621064) (lf 1597575)) (node (lf 130303739125925) (lf 1080971125033140276) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 1032268) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 85221278613512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476770955) (lf 9663963152) (lf 738672807629848598) (lf 11476770955)) (node (lf 134702591025331) (lf 9663905808) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151174) (lf 117653516156956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867061) (lf 137998641709076) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 13423108168) (lf 1153055657374416952) (lf 3422724115)) (node (lf 1548443) (lf 900799098364952592) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 98967321411636) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653533) (lf 17181925414) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140077751713934) (lf 878301993499017246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 109962706092076) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 900818886621462580) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 1130534362850115672) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 1153022669072302092) (lf 4630683653)) (node (lf 7449468943) (lf 109962102145096) (lf 7449468943) (lf 7449468943)) (node (lf 62127843418129) (lf 16107110512) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438291503) (lf 698136016963354636) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774698310208405636) (lf 900809545336029200) (lf 90165322760228) (lf 774698310208405636)) (node (lf 9002857885867424645268) (lf 9664708624) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882121) (lf 1080956280149770270) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023543) (lf 1130511268676403222) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 15033172035) (lf 8781623064364780814404) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 1376284) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 116559507521612) (lf 14967038111) (lf 14967038111)) (node (lf 141304157438144) (lf 107762542051396) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1400995) (lf 107213927809068) (lf 1400995) (lf 1400995)) (node (lf 56630687899719) (lf 123156980039726) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927719) (lf 963870381587398710) (lf 7449927719) (lf 7449927719)) (node (lf 3359023) (lf 1108015261108060268) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3391851) (lf 1153040261258608652) (lf 2617319431)) (node (lf 4362461201) (lf 123158389325900) (lf 4362461201) (lf 4362461201)) (node (lf 1744981) (lf 95668786282524) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 137998105182220) (lf 7584211025) (lf 7584211025))) (node (node (lf 9731956875) (lf 89619862372368) (lf 1107986671322202150) (lf 9731956875)) (node (lf 855785096552530070) (lf 864783497096069136) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 123159866671304) (lf 783713204634501150) (lf 123159866671304) (lf 123159866671304)) (node (lf 1112522164304265398) (lf 90170355925028) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256777044238822162438) (lf 1032259) (lf 1108013059601662022) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 94568603549726) (lf 4362592303) (lf 4362592303)) (node (lf 17248821465) (lf 138549740404856) (lf 17248821465) (lf 17248821465)) (node (lf 3482023) (lf 8255045702) (lf 3482023) (lf 3482023))) (node (node (lf 8412490009117514285188) (lf 878297596391964716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852101) (lf 105565330604086) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789404841) (lf 1135017065582624840) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375425) (lf 7231754255613330292744) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188989885118226438) (lf 3187075) (lf 140747018469390) (lf 1188989885118226438)) (node (lf 16308936883) (lf 1135024764781297750) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 94566456066076) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913395) (lf 1130504671069667342) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898509) (lf 11677319203) (lf 140753461166118) (lf 44531361898509)) (node (lf 101717107974313) (lf 7379481334988652527632) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 900814494748966956) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 138001863180326) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302683) (lf 10939727900) (lf 140753461166160) (lf 1302683)) (node (lf 1581121) (lf 12080971828) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1080958477025542188) (lf 1990851) (lf 1990851)) (node (lf 3293455) (lf 118757658394704) (lf 3293455) (lf 3293455))) (node (node (lf 127555698237576) (lf 94568939765804) (lf 127555698237576) (lf 127555698237576)) (node (lf 118760746287240) (lf 12885884992) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906726059) (lf 698136016694919176) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 828737102924939272) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p38393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bee2bc8650a5f3161c2eb52f78bae001e9338005a4822142001d0af217e1714039906700060004002800704764af40f4818d0f7a1f743ff83c50926125c0ba92f585b64342979c23d03d14bc62bc86b4a5df0e3c2ca846307554bb63fa887f0ece4bae03e807f005a12c496b52e98ee24b9e3ee87ff24cd4b9614a813e896303ec080927920cd12be25784f709614b8e34285a90b054b8623283aaa5bf16a423e924aa3570e5c8d552dd806a01f296dc04b24f14b6616792b0a5af00cc0179032a5ab4aac3fd52d38b8212741e252d1a54a018442c807d259f20dc3b742e780e20252172c2e506460b9a966c04302224a0a965c45309194b262ce85eea58f018c04d800ca58b1ad413f8630a56306dc95852c38e3218aa960c17702ea004c0748090a57f06dc16381eb24b6176295ec1b7047607a406992bb8f6e4ae643a877ca56f004c0078170a56b06dc0f492b3a49201f2958c5b900d207aa957c1b7023a0b140f592ad82be1ee4955c86b0f1d4aa60fa86bd87f6026215fc1d102860aee15f831b05751ae60be87030a5a0dbc396919f032505e629e84a882eb05e400d81748c6b04940a246318d7a15ac35c45698c6a15a431852a7886210a405280f8a54b16dc2eb52a385b607e223ac4750a114a8634286b6a53f1a1494ec5a90d6d0b6616c82d506694a6e0599056a5332d9c5b182ed16c94a5e1bb82dea52b04940b952938ace4a462b48650a51f1f7442d528d90fe4a2e3fa9266843b16dc2dc90ea838f06d401c821d038d4a26342886ea50f04940a55285813a03e2941c09d01851b86384873e8dbb1b742b986e0a5030dcc8fc527f913a1f6e18b87e90fb51f3e43e87cea4fb1b2c3638bf0a4f708a4118820b018149e604e80c0a4ef060c060527588aa1a42939c145091549c60df820b005549be0309258a4db0b1c0f5526b803a160a934c5c524cf0e441e15265872201b41e2526384f60cd2930c1eb24931f9c3b34fe987ae4922587c10b021a3fa2585d261161e1a7458552618d3e1a8c59647a980f61ea492fc8810ed1215642a87c390ea1f0a92ec5d503d2496e3f38850a4a721fc3e05249a492494c03d525987220f0c92bc07b24ab1fd4929c87f0ecd49461f783d51c39493e104824ca49b3cd41488eb2911311ac444881b90fa206a925c39707ee01241dd5249872206dc3d987f503d61b2c1e2488587ea17aa43dc5c70bd91c4628f87110eb722143ad883b0a951c4628f87108ebb1d7443d52478a221c42922c38f07510f061c883c0a4871e9c920c87f0fe948fe1638d22a47b06d40e3523b80e20242388c7010e2148e655a8aab02b22a82343c70b0d0d48de1c7858b07c20ea291ac7770f551a1e3438508a467162c1f285d6a46306dc03482c503d20bde17b87b310fe1f42917c209014603e2916c6b10e4503260928146818b031400880c8a4571ab43538582a4531c0c363872889cb0d2430c87148847210442187e4883f107c27284228e4b12848f387a088cf05ec2a58467030d053e38487230e4a1a142d1858282930524009814ea44f06f402385ab055a07bc0f040998132003c04b522580a60eda3a5c00d0e961d22911c54d0e5e48864488838a43f167c1da520b8cba16cc2ec47898b1a071a3aac7550f11002e0058001241548761418334a43709ec17051758332486c07c5113a2ea443488786eb222545d690e91650dde45d290ec6f70dda45b290dc02102e5209e43f88508ea31d4441384caa43304940bb47d390d61f4a90bc397037a0154015486790fe219a747ce911d1e142290ac5ad00aa0ee2909c8370fe148460cc8171004203e2907c8810f51049e0938334a41b04943d8c0510566052a3acc7590f61029e0c180a6a417162c2eb91df0755482605880b318f147a643588269b4b0a546d2479da3d21e72903c1cd005547fe8ff879ca40b18dc12947658f3a1d9441c854c825704ac0b85203824a05c2900c0f704a547fe4498838a3fb15e435b51fb81ee47e61048252a3ef069459e51f5a3d615323bbc8750eed1e1e435878690c721d443151f38d0a1ad28f8c7090e4947be44087eca3db1e4c41d51eba34620ea8f4c8931105208e4218822a3cf1d7441051e58fe220dc3d751e3869e472a3e4c7c910fa1e528f0c2092385477e3f6888110a5477634f83450e25476e3e4887d11114766104824ea3af17242f545f38ace1b6a2f8c5f10ace17ca8eac7611119474e0548607239521be2e586da8ebf1d7c43751bb868e46ea8e8c891110547261a191c8a39f115c015425785d20cac12b51cd837e070419a51cb841208b28d7c701235d4726380851f0d3e1c4a8e3d1b3070147163f08793910e1e4a8e1c1cb06a6089a3e3c8870f8d47061cc839b0a1122fe46188bf005511b625c844f08d946fe14e91b6a37b04c4349848aa377147c3098714a37309ec8dbc20906a60cd28dac17b0a3e061a8d9d1a30fc146c613b82d2a35f147c38951ad8b3a17aa8d5c5a90775211e3d387e790fe1eca3b1c7630fcd1d1e3a388470ac946a61b9873c8f7f224c3df51a7824a00aa8d2c4530915468e4438884a343224c3ce519f91361e8e42187a29123224c448519d815208b28cdc353045146662b2885110fe211a3ccc89111261f7a3b0c7610f31465e82b865920b115460bd8513067a061a2a7c55109c2153a8cac40d0851) (ReplayFast.packedGroup 6 0xe4407d8da5078a1ff441b87bb266e07a41608233047648448334da5a18e42d4857931b21a2124c9928da526971a1436c5325a636434403686f5219e1a149ba86dea60b171403681b701f600440098043206603f4833819901f205c4934823305824c143fe413d80d60e4407d90af0b8a0b1499b87b50f7a22043ee87ed0f0a1ffc1e284930932431c1fd84db0122117c0168049008a010c85d908920660e9c08e80b10279369686390bb2112119485a90cf057612346d24877836e045c08a903320ce026c11d806503da4aec06a46d3810219fc36988770f791246022808e891b12342778490a63701b49c2530b80da4c6c04052cb858a4de25e6d089216a433c15d8295179946a686484b11ff646a40fa90bf264a0fec1fc90c721764c2c999808f0026011402190892066119455992f5156a4b2c229859d091213b42548ab10b9210649b185eca5eb124c24b92f502ed4cce86390c909623fec0fa90bf0722427c0358499215e06dc2e283c50fee22043f687490f0a023c016804500864224819811d08ca003409e80ad074d4c2e86484b11ff642fc8d4932507f242ec1fd90c703ea045c819803b269642bc2e2806d036e0e4408a9067013608ec9998309034205c40ba811b092600341e2930b0ead4d2e86484b11ff642fc8d4932507f242ec08b903300760fec8638391213e01ac24c90af0b8a0f143fe87f9106e21d43dd877d0b8a06dc035811520ce1dec04d823b01a6054c0f653338b8a06dc16082db03da43443de930b0b814c960fa809703ea42bc2f89325213e02540219033022a419c11d8bb7256e0b5c1268255041219ac5cf821b21954ade9a592b6a64b07d485781172066025401680452112047408a90670ef7171403681b70722026c11d92c70eae1d4c3a487dd106e22043ff87bb0ef60f140f6815901a54c861cb83baa52b171403683910f6a1ef444087dd0fda1ffc1e2849309b64ccc23f803b217546a685a90bf264216148d48b8507f60fe486390bb0b22432c94a8b90a607035495c87f8a52b1bbc86990d10ce24e9a8d4c585216a42bc94a85e10bd20fec1fc808d218e42ec45288a1157616442ca86ef2196433c86990d10e321a142c185fb0bfe433411e8aa72352093a94ad303213e42bc9c99294a64342d485f839126424e8484f9325170a0fec1fc90c721764e8c8195305a60a07b29d3c5c90bd94e8e5c888f511e21bd437790d3219e43442ce86850b924e8c2f685830fe2194c33885f5106e432c432821b0832186a9d2c4ff09f212a2992d033216a0e44857806d252a17841fd83f90bce023486390bb15761bd437790cf21a6434434293a30fe21fac41b887f0f761fd499253a380760ea41d5841908be4d048655295a0662abc94a92bd822a419a94ac5c500da06dc1c8823b013607a495e87b50f7a063444087dd0e921ffc1e28493252a05cc844811b006e00329d0d303217d4de69bc83c4a73f4a5c1bb939d865609329cdd24107894c0e03590b5072242bc0db85c5058a07ac3de87dd0ffe0f142498499218e0fec9815321a64242fa9cac043022e023a990d39526414e660f4827324a7494c3d95395a15e171403681b7216a4e4c1fd808d218e2aec37786f521a2433c3429395266e07a4160823d272f21bc86653958b8a01b49735393822e2aba9c8c043271f045c0485329a65243329abc3f926ad4c8608b8aa28f1721fc3c544b189624c829c6c2c503d54e2e27f84a8a6c311fc240936121754e2618181a8a70f0b6c18453858b824ddc040c1b701014e0e2fb861aa7030abc0a4537f89261b729bec11d02bd4dee1c882cf25a64de699b9377a60a1ff29bac2c126364cda9b9c06100f912c625890bea6df06640ba44b1a15e041c819936f006212c29b8c53d0a114c6e98d87bca6df017c989536d8b8a0e4416082db266e427c3de84990fba1ffc1e25313a62649a29b5c469219d4c661cb859f07ea4c62258c4b121114da62de92668963012c2585367809603029b2c39726314b9e97387bca6c74cfc86553618b2a433a9afc0610b811a263448334a6bb158c93748778fba21da9adc881109215929acc76900f14d5e2cf85eea6ab497c03c5353890a0abc35d535180c24c7403c526d836e017c040c5c324d901fe03f800101014d3e9a090d2a69b0e3c01a83aaa6970684184534989260b040bb5347842a18ba996c39726594d16978862aa687129c90c53418d0a1c6435a533f8ce2434a99ec7930f3d4cee1088334a4bf497c3f65339806a4bba996c05326594cde0db85c503d54cd63ff9269215d4cce22f847f075642ea998c261187d4cbe01680350062422485d847f072e167c996c3f5077549860db82c524c201fa995c19920cd4ca633790d2a64f08ec0f45325872206dc2e281eb078a0b0424986dea6471ff498281e8a64342fc8578061263f01fc98ec77126371f743ff9268a633013c1dc45c18722170424b83c4a62f157c26e42f7858a1bcc14a82f725614c56974807ca6271fd443f876700f94c460fe8b84a61f11fc0a3530d894e4c0e98184dca6171f743ff5309801e006c983c481055e052a982c8370f754c0e2af90d2a60306dc1e7838f0baa194c32a90cd25fe1ed43de88810fba21243f687ff07520f14969860b092643442b285cb0cfa1b6297fc1b703d64b640f482c121a208cc97ec5cb10de)) (q (ReplayFast.packedGroup 6 0x21ac3c787b310fe1f443de87dd10da01bc833823b0b8a4324264876f2176020c96f86df219e422408e829502b64ab417a44c981a610c47fd90af00e2427c85a90bf0b8a01641c884b10f7a1f743ff84c926391dbe00183c9219217c42f7859b2196186c99444c981a6016485f84311ff601c484f90af09621ef43ee87ff0b8a13242b58391265a1b6230dc5f70cb21902264c0d308623fec02c90bf00e2427c85784b10f7a1f7443687b5110221240379067047617140db801d003e0e4400183c9219217ac264867d0d0a433c2ca856521a619bc33893268993194c2c185f50c824ca2218c0d3001e007c85f8003079243241e890bb0b3e0ee2216c78503d904f621684f90861034e85f80030792432409e80d3218e0f6c1e68ffb217607d40248094875b21d443440d38722000c1e490c901a607d49549309012a42240168049008642ec81983ad0b62171c2e490af219a434411e84c90c36427a3a4c21b0b2210649c1461b81f64adc1608876899306dc1c8806b023a0b3c0f687b511021d2496392bc875b000c1e490c90be2194c2f785850b36432c10d8419075a1fc441b88650c3617dc99440d39ff6432400183d121761b7c84484c9215e1724868876f213e16c403081b70b8e433411e81e90f6e21d43be859f0792494c0279033020e4c640c6819920ce026c069531980060f247fd83d1217643242cf84c9215e171c86686df21121724868876f213e494c00985b100c206dc11e81e90f7a1f743ff93328edf018408e876e899313247fd52ad86fe06340d45253872e0ee2414d25304dd1326864800307a242ec2648107263240ca3b7c2cf093a4ab499b44c980c2000c1e890bb21920f242cf85eb215e17140db932f00ee1dbc41b87bb03d208f4994413da17e04f485a90af218e43242e2806d072213242e490d1092e02043c2c7bd0fba1ffc1e344c9a15e431c00183db1ff60f3485d90c90b3e0f2402485c500da06dc2f584c920ce08ec0f487b310fe1f04992865300060f24864826f267e432c10d938f2065132600183c9218e0f3485d83db0f0a3fea17cc1b72731058622f85c500da0b1424c84b1255e1ef43d987b921121f7443f886b090a20a43e8878f219e058437a818d09920be42a1837f035904f609e90bea613011404a52e588fa136a96bc641252b1ef43ee886c8dbf167c97243ad8b3e42ec2c292d7007e0eb2345c19902e504f694a8ffb215e171403681b700060f2409e9067047607a43db88750efa4c9406a809b261104f694a8ffb00060f24345811502791a2e94a8ffb0dbe42bc85a806d00060f2486487850d16434404087bd0fba1ffc08a8091002606642e2806d26670e440b9932d89260f1a345c5c9094e136c26e85210db21a14345848e8f0b01243bdc11501211b7e94a8ffb215e42d42e2806d00060f24864909f058a12c43da88810f0a1b7c3bd9089027a03ec43b477b8b3a433c2cf90bb25ae00fc3bd46dfa15e01b485a909f09621ef43ee87ff0b8a0e4436f931da1a212741e346dfa15e01b485a909f09621ecc43f87c1252a3fec00183c9219217242f586df20ce08ec98e932581fa4c2298ec65300060f24864933f04de432c10d9309a72240ca36fc00307924a547fd81150dbe42ec982c04901211b7e94a8ffb00060f2408a813d21921724857806d216a427c25887b511021e142e29089255e00fc08e849326121b7c9825309a13e047485a845f027e0a54975d34b219d4a5600183c9219201d41e881f72176167c2f785c9252a4342972c47f26594a5694a92cba1a6157c26f47d591261f5418b5295a16a11fc23e90890576433c14a86e917b11dee08e92e4812f06dc080823b00fe49240f24003812e432485f92cb000642bc037906704760164038909f0b8a06dc0fa8391001e00643bd90c709320f143fb87fd110220dc3f687850f7607b416082cf060e434414485c926ae42ec94a9089055e433c977803b2066045c0605295823a119401f813e8ef742bc037906704760164038909f0b8a06dc0fa83fb255203ec08b90330ef6422498490cf25d64a540f682c106120e2c86952eb8b0a1654959d361249642ea3bdc11d006e1dea001d0c9012e4bac0399067217e42bc2e28ffb2596016498e90c700e6419c02c810100064acc989531da17e4cbc98e9324a64f43342fb90caa62706dc99352eba13e42fc85785c50722016498990c709320f143fa887f0ece4baa98fc5390ac14bae9758ffaa627016485f8ffb215e4cbc98952d78b3e16749b590baa59742fc96b90af0b8a42d4038909f0722016498f90c709324b2a98fc06f00e20fec85790b5213e0b148338be104764e7c5db52d7a17e01647fd90af001e006498f80fb2626030496b4da58932369298fcffb215e016498f532b8b3617ec335862ea64b040403c5305a19e0a54234813ea353158c9334da58722369236fc59d0d0a1aec35a86df04f60d5415a4da58b8a4b2a258c2c5266d04f60228090812f46a407d84b11ff6432485f813d03ea023c98284b11ff643248d4813d03ea03ec04b83f921764aa4999413da17e03ec85a813d213e36940479305a60a42ba6d2d0b5027a427c1c880fb215e06dc03685c5260a02441fd83f90bc2369499283c50ffa20dc3dd933703d20b0411d932b24054c9624990af00da04949ba81769b4b42bc2e2806d036e) (q (ReplayFast.packedGroup 6 0x8ae115831d04611e3e278842e8beb00fc2fa4785828a008405f45d380920ff21dcc5b70ba6209c95243ab8b4a4d921d4c3772371001e08a813c800742fc00183ab000e431c1ec86f70dd61bc485a90d1219e1a14857936d0f1d001e00390bf00060ea41e483cf217611fc96543a9800e0ea41d590bf215e0ee485a8785213e2f3443f8851000616dc3f685d5219a194c86492fe8f671f743de4785899201140018071024a4c1c86786e521a20b6c9a143b98752000c2db83910de61bb486790d121a612043428ffb21960ee484f92b70f7a1f743ff885b078a17542498655109243321dcc3a90992000c2db8071024a129c2e9884910fe4334428886c8757000c85f83ab218e0f6426480070b6e0e442e790af181a0ff4412878500060f6426485b7072201c409292f507711e1600183d90b6e0e4485a931b21a21e1400183d90b6e4a9443b92f90b0a433c8658485269d174e0db83910f661fd40f5934907890eae2648007217e0eac1e48003079e42ec23f924b0b4a137c86580030b9e198c61f83c38abe19ea1d5d0af000616dc1c884c9075620dc3fe83c28753132400185850b164aca003c003217e422400390af07520f642e986eb0de2434486786850f1e000c1ec85b707220b0416d909f09324df496a83c48f1f000c43790cd036e16dc1c8823d03d21ef43ee87ff0f1d174e00190bf07520f6485780070b6e0e4426485d3104b427c24c83b987720f122e9c5d321a20b6c00183d90b6e0e4426483ab106e1ff43c7d37f0789174e264800307b216dc2e083b98ffa20dc1d5c8590f7630340db8b910bb207a4046826315750ea685790bf0006431c1d483c9079e42ec1d5800309924b7c86790d30dca4344844930d213e04741dc82c125621ee4435878f02be124c98b43b9800616dc1dc87bd0fba1ffc00185b707224dfc1e343b9899201241cb81b703d208f4866886f0ad60ee21d5c0030992431c85f83a9079e42ec96f90cf0b1201241cb83c9215e06dc2db85d30992012403783ab0121174e833823b03d21ef43ee885b0ba6198c86585a507710eae08a84c88753001c86390af211242fc41283a90756427a424c5cb0db10eae00185b707224dec86883ab219e16243f690cd266a1f743de92b125fe0b0432986dd0baa124c9cd885087574dec86880030b6e132496f86852176162c01f83ab05824e5c3f6c1b710910eae001858b26f643442db839125624c643da93011102432c3f685a321a60eac22f93408753422486380030752433c37290d105b6129c36e4849847a197492e467da4b617521d4c4c9218e06dc00185b707224b7c85d858b007e4a3c1e287f70ffa220441b88490fda21641d585d508be198c86990cb0752168c38c867d0d694a3e24990c9266e0b0436586dd21a1209685f8825218d4a2e02483f705cd432600190338b6e4b9a412c4c9000616dc1c88c0d07ee42ec2c592ac800f42fc00390c7216a422400185b7215e209484f8499255d209686384c9000616dc84483d9216a1bdc857861b217601241cb931b21a22f3443f882510a2175c43b92f90b0a433c86590330926132c22f83bca0671a141cb80030b6e0e4481984c900e2000c2db817502ee06640139067251e43342e585fb0b052f3600185b72515186e01f923323be17d217bc5a9072e01241de4007800e422485a84c9000642fc1e790bb25be433c14a82bb000642d426490bf079e42ec96f90cf0de62f62003d0b5000642fc2db82f7213e2f3485d858b215e4bcc86884a7000e4a942ea90c90b96186a98cc7d100054bce376808125db496c2eb4bcd89924b7c1fb8bcc85ef42d484490bf05ee42ba975c0050ba90bde00185b7072213249bd92b705ee43443da87bd219e22043ee92df0fda216c85d858b007e4c041d590cb08be3fec86952e189fe12ca40cc887103121b632a85d48beb0e3c2c592e089070e444364475890611d21d4c003071e162c1d485650baa17d4329860b21964b0e2d192c2a58f0e3c1d552bd836e07aa95bc1b70b724e32819c2c120664cda956c78525494a3e0db9369048a4c8a911c5b725d140ce3de87dd2065432600186f325d540ce3ff83c29ff7168c9a0487d8b6e499a43bc5890de24a92436c499078920be0db92f289b711fc26d4821893e13ac410887d105d21a62dc93128143028428447f98b1616cc32e85d48fe3041c03d47d18b6e001a3c2c85110fe1fd41e147818d0a16a49a944c9a17e3fec030800307ba16dc1c884c907851df62fd92c28edf1dc494785d48da74a3c3b8461b8cba4332264c00307ba4bb2238c6630ba910c63d9887f0ece01da216c4710a110eee15d82951791058602983b882b7017c2e186e90da5034e296922281071304613400381a6016485f8391219210c47fd807100de427c8579067036e171400185c70b9243348688245093a0b3c216400388623fec04190c9000642fc0fa935721760f3486392a901f60f242f7859b219617c4069806f20ce42bc038909f00b24ca411d85c5036e0e4430d886910da21d43ee87f90f6e1e041e381ed02b20362041d0bf01a610c47fd90af0b8a01c484f80590722432485a84b10f7a1f743ff815b218e020c2e4931c82b7034c8578071213e003c00f90bf00060f2486483cd2176167c0b083ba8107034c02c90bf08623fec038909f215e42d416284b10f72) (ReplayFast.packedGroup 6 0x4d241e2535380e247bc9a99305a60a45129a9c041258e117c232814b21354cde038930587f20242971d0d70b1a0f642db92d1a1fa45ec95bc66724674b2c2ea41eba2c6046c8c2804703d6462c919911b03de4baa919d0fd0dee0f64968917a83d7011c08d81f325d5046e8b1811b230a12bc8bd90ab21060414971411b83d64184021806f011e07ac83090ab230a48cc87e83c922c6046c86b85c5266e4b040fa8851231616349af523383d641840378043012148a624c83d307892b962e392288237027403781ef03e6446c87e918b00d216e495b82c50dee1ee43f392ab10a248cc8a292170236057c24c916283d742ac8c2935321062b9403781eb260a45120f5c09900de02a49ab9369042e435c0f781f303d6446a9b4c091173e4d8e023822a83d743f40f5918aa6c3166491e91e5258d4d5e1ef917a95cb458c8c290ab26ae4d8424c84af15c94d5e9ab9361821645ea9abc3c9215643f49ab911b03de07d486b918b0072085c2c685b90f12483c429935f8baa199c8bd535785d60b141728aaaa6a703f4855918522c612bc971534f8b5a07829a5c1f522354d0e12c8aa48ff716b40ef47518ea21fea9a0d305256e01c4855533f8dbe451299bc4b502a212bc24c90fd22360b941628be68f5b011c04747878f0e1eb20f5c069058a07aa99ac3c901214cce020858d0baa214c907923d042a4b32997c111011d4b4e2dc92d2a4b71714036823d217147de2db83d524ce4904428925a88f747dc867442d88f610b2241c06b09054c1e11085ff260d4c0e1b8838c901f00ec20a880ea353152c3e2883a901f1124408880f23de49048d4509f80ce427c11f9302a65b19b409e44f78422160a06cc4f709fe10ba06bc0d90012035a994c66f0bd94c9e27e850708554c9611f8640a64712141de531d8b6e162c97b53198a82067a986c603260f027c10953018cce4b2c8ba52ff987e12f461752f9831a4bd62a181aca5e7171c2cd866b0bd948de20992368bb7176c22452ed8a8606aa975c071011d4b9e2d283bca5c7126455a52d5897a2ad2969c58b0cce175442887e710d14b4633392cb0bb1196e933865b25d54b2e42892c1a48221aa0f5c58b0dee07aa95fc141025d4aee2c486f30bad433e01d90cea5731a1442452b58b2a4b1a959d1df07494abe95e93770789496e92d85d48e9b15041bc819e81ab1d3406a52ad8092167c929528f8c9604f293ac23b217549a62e485eea4bb1bdc2ec525b8b0a494a916c2c521a948a633785eaa44b17249a5521f8ac649123a6d2b90e99176e40987ee8bb3176c2b185d8a42b026c3a551ab890a46aa442c6ed1109484676f8ee10a11095e1bb8256a1430b1416390a0a35346a492251f7a3be45d28eed1750b1600fc42991ef258d46ee25e8c0890d3019443451b98b7207a28bac58b0ba9435643590d3a6ee419a868c23b0136171485d50cf882a48da866c067217942e685c886aa197169492950c98cce199486a50c789ee13fc21550bf86ee0b8285ec86b0b8a08ec85c50bb81aa4aec0f450b98ffe1ecc0f450b5a16a43041e590bca16b0f7c1e990b89b4b13b46d250af8f0e00327f4c5f725ad3696278842a9127170c7f444678a26119a0b0c39702c1221e03992c0910b16e495f488180be4ad243fc3dd25a11e1602587848fdb16e43f644718b0e11c243bc5b925e521d60368da490e701cc908487180e645d242fc3d910ed217602d886882b70b1c0ad47498cb21d22427c39725c52136036937a90970e4496944b180da12c23c4c1b50f11139638084e490871c2491648418a6248a241bc59f110920d68fb8b48830f05ec0c3418f82fa063a0cac17d03291c5e3808716838b06d40e241c9836a07220c4c17b0311062e0bd818a830b05ec0c243a5871e0e921d3c38f074d065e0be8196832705f40c9419182fa06420f6c1b703d907960db81e4878b0e441e241e9836e07a20f3c1b703cd1cae381872a8e631c0c398472d8e061cb2394c7030e5120ce38091ba8fd31c048ee47138e021c4a1e3c391078d1c5638087148e5f1c0c39745f587ca17d23d2c7e90f491e6e3f4879a8faf210c3eb480b908621023eec84310151d5e3ee87568ee31f743b84753906e1d4a3fec8370ff91dfe41b877e8ef320dc3bc480990e22022400c87110011e0e43887828d07221c3414831910e20c23e2c8870f891d3e443874e900b221c40245f9912617e23ecc8930fb11f2e44987ca902721d4409477591021dd2228c87f08a11d1643f87448d0721cc34145f990ba17e2418c85f0bf115964278564905b21342b2482b90961592275c83509d5205641884ea8fb320ac27547d7906613aa3e2c82d09d5114640a8450862f1f6418b474f8fae0c5a13cc7c504f100363a7800c8e9b1d3400647458e8a00323a9c75300191d5e3ab800ca13f019c9b4508980e24e52833c06d266d2f361ed935e90db1c2c93a41c78b26071a435c06d24d1216e1cb9224904f0e5c90f412f830204ba348c70b0d21084e0df821283c706f40f141e1837a07820eec1bd03b9077e0de81de876f0e5c1db43bd872e0ef2302c70d0c091c8e38487228e431c24390428783820a1a0cfc17f033d1c9e3848726904b0d2c8d743b5872e0ed23fac39724291ef6195832505c1000e85f800300da42ba30dc453095108c61f2861a83d716e40db92ed03d5)))) (q (q (ReplayFast.packedGroup 6 0x217c08183bb023640ac7e08fbf084e109488d802d006600d401890d7228a426c2d084752641446e99f9163023640ac8bd83d722364ca299fd163023640ac8bd83d7267d4c561e49163262a4cfe9bd8766a653043403d5315a2f60f2408d902b25d3043403f52b580e64abe0929216a32317140f4518ba60a041c3d4511b8236446c815485f823640ac42f911b80c2458a42fd163231616dc08d902b07ba4ad401a91450062426c93392af21ae046c815918b07ba16dc3fe885922360aac0a4847f10bd446e95790d72316446c95d9190a56b046c815918b07ba16dc974811b00fa40aa957c11b2056462c8b183dd0b6e01840199314a30b00cc08387a9274d43f633385d4a107171c994488788d24ad242ec49305824aba081c103023640ac9d890828207040c8a2811b20560f8c8bd4103910e43f408d902b2106016c08191850dbe462c99f90d7006621749c2811b020240aa42ec7670fce217299fd0fd110e014c081918508fe420c2d6932122c60f248664103910e420c08d902b2766462c8bd8103267e4ea29d9c11b2056420c1f893b182024ea69d893a8a3234644159848502914ec687e811b2056420c3b387e7276221748c553b18ece490444390fd22f64cfc4359162a70b4e1403d53af85220712443c88721354e3e2d6938e910f420c87e811b20560404018805b00ee1d9c3f3888726254b4602892d0a75b01442d582b303c14eae02783b6a753046c03f902aa74f163498253a38b5a01541de53a18fc20e029cdc5b707ba00cc2c6876ea733084c19a46038c06084a9cbc58d0b66197499b9304a727041c03f538f80aa4c823b7c76f00f54e161f7917a8f0f1e1c0e4518f8556051242fc485230a217c8c8465b8b66196a1ddd1630776463c8b1925b21f946ae02991aaa6db10849b4c80910294cfe08d902b07da0f8c99f9184905f16fc417534982264a0a968c1f10b4249d615581e0a4b30a4c2cb81c8825709ec09550d184f60b8a3c3c787027d42ae03d924903d141863fe92668d7b16f4030802f021249621ddc11b20560f5c8bd414b822e026208dd1630236171487e411b8776046c0a5911b0d7a462c08b92a88d7b4db435e806f21fa420c43487e710a242aa35ec3bb00861af4048811121fa45ec84183d521991af69b683c925a10eee35e814b223643f40fa918b0b7207bc86b90610072085c3c4920f10a64db41dd50aba2f62bbe33383d50ba91af68bd906102362bbc35e809507920fdc1fd9163228a462c33385b708f51af68308049008e451486b822b042e1af2577c10b00b201bc8b190fd21a2420a3c2c11501311af620a8d00877745ec33385d507aa458a0a5c11b02960fec8bd92750776418408586bd03e61e1486b822b2156085c91d8af122c601241e591448f0b05448bd83bb20c2042c93a814b05d607cc86b822b21fa0b9410b82c515dd0eee93a811b02960fec175804321fa1af40f9923b21560b941628785228a4b7c36f91910776426a3c2c14b0d7a07cc86b80410b3249d487e936926e21ed4907923d270a072410a909b05121e1235ed2750d794b8e20a8b86a4eb43f49a480fb26d2019493a809b25c51af608d86bd0297462c0a5917aa71b1e2c3d3537da48a477c2ea534180ca4d020a5c11b02961bcc8c892df228a4da433383e122ea21448b1937ba58243f29bcc11101214da644390fc829743f40a588878b8a458a0a5c88702954c1601c82172479221e08d888721ae165c2cc9368910f4c148c590fd05d6046c0f9937d21560b941628d2882974c148c590fd05d6052c85582e5058a4dc43da920f110e435c0f98d28910f4c148c5811b110e451496f86df2322426c14a9378910f046c02093850392426c1448293232212040a4414ba60a462c87e811b22c601b4443908326261ed4907937b228a4df486b93850082426c0e48045024a0a24149814b090246429c2c03f052207229bec3fb008e07cc173537ba60a462c08d92df0dbe4a2c8c8909b03e60a5486b9379807a0722443d3052316046c8b183fb21fa04540368071012200b4023804321ae418410b923d0f4e1f9c92090670582221c9bac493078d4dc603482c525794c169829162a6db046c2c5858926d3451496f9190a60b4da49825341813603f493a530582364db48a292df232216241fb90fd00da16e42eb88510fce4c149a0536da1fa01b42dc858b079e4bda9b5c5ab03c14da61ea917aa6a7011c04a534b86a6472a982c8692691046e08d918522c64c148c583d926954c168b19185260a0f4c8bd530582364d2498290d703e616849a99163023603ec08b90610136427c8c785c70bdd4d5e2d081dea6a7458c08d83c9269743f48669349822a420a99bd20f10a61752982c1c30236461408b90610456085c982808d16f54c168308217038608ac982533588a64dc2982d17b173e0f4c8b152e3822e41820f5c0410b324d5c14887f30eb2072208dd18522c607ac86b811b005a01240228043228a426c83083cd08ca085c9b0411b823601c499a91850236458c0f592e32316435c03893370b324c1299bd2e32316435c0389353266e4d248a281250082426c9ab87f30eb20724148934b011d4d4e971918b21ae0a249a9535f80da1714417535788ca4b1a9a9c07101220fe487e91450082072496087a6a69301c49a987b50fee43f403685c520ce) (ReplayFast.packedGroup 6 0x483c91e85850b2e3eec6be8f9b173e3daa6bec47d07692e7e1ed8b9e838b0124715810700aa3ba401683b3076235f43b48767241e490491e81c5274e165c1448fa71f760fd47b58f9b179a1aec3428fbe9afb0f2403f407783aa0c7c198822d00ee519418f8331045a075403b94611af951b604d80fd0171518610d831f066208b4a308e1ea8d319bc71d54659afa012410d94689afb37ec0248047251a51a203bc0771cb201dc0ea802d199a39741eb8d77a4de17147264ccd821a39723b7c0610cc6161c1ee85b70edd01de666946d199a01dc0ea831f066208b47ae821b00ea35f46b88d77080135f61f78f669aef015476f8f671ae74e9c3d792cf2725333603b8107043601d40ea831f066208b40bf946518ea33345798119019651bc33283d71af235c433d84010762100c2af8d73096a35dc28c852f285a0dbc6be546f80c201d40c081831f06198c9cd83dd000635c490b8400a8cb0184083841728a23e0c02a86632736000a03bc10703aa00b4a328593260a1ebc967946b0b264c143d792cf0f561ddc083821b005a01dc00480b928db105c7ae546b80c201daa32d44f04360c7c198822d0302060ca32921728d351445d0546584360c7c198822d28ca000c3328d790cde3bda432c86524264912a33c10d020e3972a32c4170005518e297942ca8c3105c5d0545f8da601eaa2ec6d32725514e1f78f3ea5af4b5c0f441d583aa513e28384fd08514a36946944f1ccd4a3610b821b1dd14186830823f04763c4a830c50709fa13d42818e7b047a3a3a0ead32720c20c7c198822d0302060c0ea821b28a6514420b8397242e3c147ae802b00061714036856f038e494c3d383c9251907560c0818302fe3974332945d1c920864a299451072e00ac2c0856f0aee15f44de89f124a6192c0ea808d01f1517672c8e5d0302060c0bf81bd242e00ac72a9451079627345308a410c9617a407c808d0801516e04685e908015166924807aa8af0d841c054538302060c4f489eb00555146a28841708263952a28ce5d08323cfa830c31f066208b40c081831e1e418401594511e963dac2e28e67037a3ba410b89bd12d600e42b789e924a602c41e488b124de02347155451863e0cc411681bd1dd2399c10b945113d1418618f8331045a399c1cb8f4b20c2514c77450619e1e3dac2e283971e9600ec2b681df20c23e9c0f98e2b020e0f4493750619e1e3dac03685c5072e3d2c1e7858b20c2171442c8aef1f0d51562db926ea8a7085c4f59451882a3e1a99bd3370f11513e10c8e48908714941aa88428ea3125c3a885c0a89b02dc0c441d58bd207ec0de802b03aa160aa25c39b095551262d285a3090d511e07b928e8c031c343008508a88b05940b5802aa88714b4381817b0a261f12a20c4af0966114c26f543f88a61344244543d8c4618742c1543b8d521abc2c154398a5a4954910854aa86f15cc2b386baa86b144ca11525586d24952a19c513284650c68f6854aa85f144ca1191ed0a9913e627f84f9095950b60ca942ba3fe152aa14c89123420dbca0681950c6e032c21954278a7a4b84219542588a614f426886b982f212ac35f81510d71508e1a380af03115086897901f07a2453a7ffc3cb07c63ffa814c3e307c240a2a0fd139201a0fbc8a1541d81ca04f20cbc36f032d506e96282b4a83316ac0f142558a7a10ca128c255064a09429e1c0eb0c96094a272c50f27861392a0bc7bd049d376634f86a31bb150262919408a82b14443f4541388b604baa08c35123e1503e31d940d86de14d4397540b881e029a9fec5a703bd4f1e09893c683170d1c0c586a50f36223c9fe54098e6e47c297dc57325f5501e28d8714a80b0abc35b527f8e061b2413b927f0e59065e8cf8196a807032c90254018e061c046f153ff8c761caa92ac52d24a94ff630c851b0e2d4fee28d84e4a3b71a948ed53f98c9603ac21744a1889e12e425053f7881e037c053461f8c4a187c2c153d78a624f5a9fac3630e594fce447937aa7e30d143528712a7b30d5c9ec53ed817a4fb29f7c63b0e5d4fb605d802aa7d7072c0fb53e9880e1f629f3c27b05714c862d29320a7cb1afc0a882e4a7c714d498a47dd8fba106a8edc34523b61c4a9f0c7cf0f414f6629193d8a67f1b24396933f0df54f7e448872ea7bb0a049edc457025d4f6639993c4a7af1b1c39653d5844e4f4e2d381e0a7a30d2c28f86070e294f3e0e593cb279b1c6411453cb83960ada9e4c45309554f1e34982b8a78b189c8f853c3911a202c2a353c181d64a0266dc36d06de336a9dfc4bd0a9d4ef61b7872d2777467c0ca53b98b3618ac2b885eaa3b7476c14d53b7912a468c3f453b5857a4ece1958228a7630c9411453a98a2e1a74389538589ce10829bdc69d10494da68e88712a67f1d7444b444d889a1f12237c46f0a114ca6368872ca62b0da492ac6c90e59469e9b4841aa2f745ec20e418b8682145405b813b031545ee40487969047208c44d47dd8fba22328b1c75d0dfd451644588090841446e11390d7841a18aa851c4872137014c8655083890218c2815c1510d7e0b8a0eec5a103b93fd6815908300da01ac7fa5083a0563ff40348ff6a057017402f806121453f0602f83db0b8a01f492a83c490bf166498244758b42011c0ef43bb8b3a420a0a6c04b029905862cf8160823701cc8d34103a62a)) (q (ReplayFast.packedGroup 6 0x3e0c1e7886a8e9717140368e5d00f20cc40c0831f0306089c0018217116222d40f4802b0f6a0124907885f1e7d08c67828e5d00f20cc40c0831f064e060c1268e87047622e445b802b008e089c001821715d902ae1498cfa80f302ac70f8f5d0e96519c28384fd085201e49a88f0480f308c403c807708930f2451e40ab80ee08c403c859b0a0e0cc40c0831f09fa060c22480ab28ce1d2c214866b2656089c90b8f8d0eea105479d93511df91dd66bb8e588e9706040c1909f242e4e02055c449046201e403b85070662060418f84fd030637ec20a8e17242e089c055444980ee08c403c859b0302060c3a58dfb1c36325c70592171c2e00ec1e5944f0bf619ac3158e3b0e3238cc2ca92450fd602e6920886b1c1d00261e5803b0892203c40880090eea02e264bc50709fa10a418f83310386089c03b8231265601e251ec59b0bb51d2e03b823100f2166c3a583c907ae28f47b785db8cd6176a51ec50709fa18dc214474ba8ce08c403c874b1cb201840c08183147a392490b93811caa01ec3b491ef26ba491251ec06100ee0cc418f81c30066089c03d876b1026325c9958e6a8e971d2c51e831f0662070c1138ba0947b00bca33850709fa13d42818d9f2422018492b8a3c9b3f00bca338077046201e40c08183242e367c79d8b8703e23c04792805f00f61da43b391ef0fce49141d380810b2a117c7df4d9f805e519c030925728ce01840c18181242e00bc6cf886b24ce487c77e4d9f80c24d5264bc65f089128f628384fd09ea140c51e92108e9701dc118874b00f128f64358ed48e97085428384fd01574cac21440798302060c7318e271f063d9c017946707ae0e44030940500f2085c77281bd242e10047a38c97147a2904055802b00a23aac9ac91ef0e9604d41d340799cc6389c7c18f6728ce501403083d7005e06040c1918b1dca06f490b84011e8e325c6b88a41005601440eb8eab1b3e04ec03c925f074d462e03083d7005e462aa02c06107ae00bc0c08183082a3d1c90b8ee523174d748c553bd844e15a29cdc53527794e4e3388e3aa49301ec924882e8863017c218882e9cf70604028918e9ae739347898f011ae639ea9c0c02f006a39528fed1fd0c594ce62de926ea46b48d405c528d908e07a284fc033005e39227fdc06124ae2f327c6c3c91f1a0f442ed8f669f1b0f247a385db8b8e17aa118c2310bb63c5e70f83d51c35176e2ed8230999b2e7c1f49452973f387c1f08e168bb70fbc1ee8f5c89af02dc57642318bb6519c1188e5d0cce3332118c5db28ce08c42e78181030600bc78b9217173e10043338f7f1eba3cfc7c985b700c2162c2af807b0ed21d9c8f79241258e3ca422f849309ad3c5e2ed94671e2e141c27e84f50a0648448c28f5580be3c02790cf3b0efa3b6a5cfc02f28ce06040c19217173e515479d4b9f805e2e7c7ae85b700c23c825cfcb9f219d1d160558744999b06040c18e59199a16dc03092171caa00d4790d45f22e93c5e0179454999b392472c877d80c24e6a2edcccd1c5e19743be8e171bf6176c70f4ef180da1fb26b9c09b01fa427a666c0771c7619b43be8e171bf6173c70f8667082a10046e845dba19e105408585da8efb37ec03b833103020c7c0c19217044e382c9cb8e2f0bf61df43368e3a8efb1694317423180ee0cc40c0831f030608c43be8dfb1c2e169490b82271c164e9c9cb920f1c5e214c2fd8f8d0de238cc71d87190f6319b4316477d8efa1ec472a945d0bb2199c79f47b180ee0cc40c0831f0306485c11387b11ae621649678ccc9ddb014c31a4d738bb2199c72e47b18b4a1ec40c18181242e4e4c96788590bb2199c00147b1a74e46149cb920f00c2214c2ec86530c5e17ec7b7477d896a01dc1988181063e060c37b86f10dd61df490b82270f6239bc778918500be3c5a3d8c1830302485c3d88e771ae63bda3d8c1830302485c38c85690ca619b43d88ccd0b66141c27e84f50a064b3c42c85d50b1a392400186bd24211ec67358d731dd91df627a85031e423d447ac87b11ea908c625a8077073a08c437b86f10dd61df427a85031c2638cc71d8e370f63168c7fd86850e325014244477d80ee08c437b8035251a1df43f591ef0fce214c3d8917526724dcc780533980be07a4131807a8f6316dc3d8528d806a1bac378858b0ed247bc963845f09724a342db8fbea51b00d42c5876923de4b1c22f876724823efc794c06107891ec62dc8f008efb00d42c585f5258e4bbc22f877d1ca2433c794477da72639049c08e6e8463162c0c0877d0bae08c4429885923de483c9678ccd1bf6380c01d885f258e4bbc705845f0f6238ca3bec77d0ed2214c6668f8d8bb23c763338e1e8efb16dc8f7877d0bb221649678e1b199b01fc9c98ccc8efb16e42da85b30b16194c3338e1f006a4ce4963845f1f1a168c78e8fc70efa3f4a78ecffb1e393efe7bb8f7b1ff63dca7ddc11501f13e9e2da86eb0bad3e6e0c081469e97157c1c581ac9afb15c43194b9f8fe61dc49c941d5892e3f020e2c3f50bdd01de03b81d5173e38ac023831f066208b40e28f4b1cce4a347c3841517412e7e03b831f066208b40ea81c51cce00b47a58b9f1afa1d9c9208f6b10d63c3a774c3ff0bdd35f6083807b00c23daa5cfc3e31f0d0716733802d00aa01249468ee91c56041c0e28b9f005a51ac7b54b9f8ed2) (q (ReplayFast.packedGroup 6 0x1ec9c0802f006239647228e411bf616dc2418e6084df4c9c4578f6b04de01dc2fd807900e6007400f874b063e13d413985b724de4e0401785a51f0e172c7c6814f0c5509ce99388af1ed609bc03b807900e63c0476092d91eee172c7c68f7a84df01e403980590466038c1378f671e023d7413991b884df01e402c874b072209bc7318f0b005e1714855426f80f201643a580751f7609cc8dc8e4d1d724614333802f1daa2b9c4668ac900f607fc3b3876b1cf61f0c74e826f023a1d12139c74b02fe1edc3e181a90cce0dfc1394fbb9cba3c14017945923713e1e7318e451c9a39cc1ee884c915f01dc3368079264e01cc02c800f0e963dec7c3802f1cc6391472683dd0b6e49844578e509f0f1d2c03b866d1ef63eec7c393511e153eee2db83dd0e9649ba7cbc58b24893e362fd866d0ca13dae7b583dd1f0f0f5c7c14f6b9ece0fbc7ae4f4ba3ea1c52787c04d1e1d3c7638c8e3a9e1f169c11281de9d1b003c02180789ccf141c27e8e2b80de10aa03bc0771f0d1d4637787508f0f165c14b878698cb211c91e410986620c7c0c180c1018a0134114407798ca01dc733810906620c7c1148117018931967158f1d1ed63194746805b217a3c3a792c17f1e9538fe2cc80410f531ea491e4c65821201dc7338331063e08a408980c48213141c27e842b00ee399c026811324ed01de03b81091e1d01de03b8f1d1c55042603b8e2b00be00bc0848f2500f501de71f8e8d015201da560cc6515813c963b3924110d63daa78ec3d71ed53c5e12285bf2175319668080af18c93b3e29a819480ef01bc03b4e878b0e1752741c51f06961c52724c1590da23b3a0d7c17f035d37ee0c0930e9b1b172c1744d798e962a8a598c3d70d79203e03c8e49063e0cc4407822d00b21d2c7158dfb04362cc4a348dfb1c56086c70f8665082e35e2598ce0f1c5e217e32c8828901f203c42f8e2f0cbe387a42fc5fb1c92171c407865300f238fc6ff80f50ca1203e72480791c7e37fc70d8e0f00e6381c6fd800f09fa0c9c19685031662085c42f8e0b03e2384c16f82c51b1a19ac4078e23095612646e14d8d9c1e0cc41938e2f049e08f49c98d8c9663392403c8e3f1bfe01cc7038e0f1c361d2c02c84fd0a0620a4717866b101e388c255849901ca2cc2407ce49147a0f244074829847a20a4417480f9c3e392403c8e3f1bfe01cc7038e0f1c3637ec3a58059109a496c71b8e2f0b9219ac41b880f1c2d392603c8e3f1bfe386c70785c500e6381c6fd874b003a389c724823d1c5e387c33383d5109a11ec71b8e170b963a0c2fd884f1c66162495b4e839c36389c70f83d50cce37ec198831f02fe08b4715821b082e34046b88d7903fe100c7a5867a9c9337fc7078e271c3617140398059003a07a43da87b70fce47bc3e188511c9238ac74381ff1d06038c78e8f171c3e1714577925b219e16247178e171c6617ec2e5884e9e3b381c7078e1b09fa0c9c19685031c6e0ba4259849d059e362a741ce871c1e016470d85c503d21edc3e18e491c561ed490793a71c16169c007817f1d0608549c481e29d07383c02c8e1b0b8a07a43db87c31d053a1e70780591c3617140f487b70f863924715800f10be3a0e78e826e9cab42bc09f4e498436198c1374e3f81964c9a42fc21510bd367e0bf81aa90bf085c9fe8e0a8e971d2c42f94671bf535de1ed8874992f12647e048af830200c484f918f1c81217e3a5810b020e387a3a5c07900de1d2c71f810b1d0d1d2e07e81051cb908c632e8a46812701042cc885f23ca4912004c415001101e603c8331064e060c0bf93270126093c7dd4093a64e1d2c18f83310462089c049818302fe22bc07c8e59192e192c0858af51b3e199c7b34c978a0e13f427a85031cb2085c90848bf8302060c1cb804900551d2e28384fd0856325c18f83310462089c049807900ee35dca278d9f117e1d2c1ea83cb1e8d1d2e085874b1c92045458c8ac7016e2bc2724c08b01122b065608ae3016e2b6a3a5c10b0302060c3a5802a917f042c0c08183009200ac724874b917e395410b874b011a22c272ac10b030605fc7728667022a03e432588ce917f06040c18115117d392618f832d07920f541e993211dca3e5c23e847f042e3ebc75582bd052e27826cfc077063e0cc41188227265535de7268181030635dc72a85a50092494c01583c90afa496c3178e6b0cda39da6bbc5c50796496c735932b2602398a64bd3270af60c7c1988231044e01dc2b6862f00f20c9c64b864b049d325e0c1817f1f7508c628384fd0856024c0c18181242e06f403c8047005608c403b8c971caa39341e581150b8a01b40c1817f01f208cc85c4c97830606040de80470056485c28384fd02fe042c64b811501f210a432588d30cce3d1c0f992f2992f042c20a8115118908c603c8e591e76042c20a88c5022a3c041988327049a3a0c11d8a0881273d747828e5d00f2141c27e818302fe01b42e2823101f603f474380f90852193c32582330126000c0f487b50f76483c3fe93a7260a21ac7c18585079217aa049c5c500da06040c19217008e3cfc0f487bb0ffa21ac1e483cf012607cc7c14231846222be03c88118a0e13f43bac11508551d2e0c08183137a26fc01542319e0a01e40c0818302fe08c407c82330e9606f490b80471e7e00ac2e2806d03d222bc3dd81f30ffa) (ReplayFast.packedGroup 6 0x165c07a41c58b3e071274ec35327953a6601e93ae9d1b01ac914468b80e61a2a73dc04126c120c626391ba8e0f019498945f98e0e17e2228c39508a109e60dd82788e0b1c1c41846838e0a1a0a72ac3471ca938ee29a8e3a9c5f0da47174d79869635e2739c5cb1f1939be03691909cd7145c9f84887807e221a425c06b1095388e2a08e229023169c408476d8b521db23fdc0550ff5399e1a8940888eb07cc23a4e6387f24ab2730c36f2342224429a8e3b03261afc0a884ac9cb3143c21d854c9cab1474a264e518a3a0e048e2944c9c9b1fd41d582269c8b14d444191a111220654720c23f281938ee1b7872c9c670d2c28f87932346061c9e388249c5f14c49944e278a6a4684448819305921cb2466c51d1199388e1bd80f7033d387e296854a9c3714ac289854a8e9b05b43a647258e4a064a70bc09b006e3952709c52f0e06153406988390c6e468494080cb0329383e2a58e0ba4421cb2703c3770499380e195831b039608a26ffc35327660ada6fdc33f275135e628f8188999b06245cfc79b111e1c5251ec765032923360588188915f181c33b48158dc23e52408c04d044a078a189c11325b50c4618983111029203e019858d10fd1f0e02f91b88edb014c991474580e2486233ec18103061f0a2edc5a3268916d62da86e50bad03d614b81c8817301b432d40878cfa07a202cd32701ea021c2ed8e1b0172388c0398e071c1e171402c80771c3e0f4c92d9229109a38bc3ff8e370f66172c8c882331f1a38ea2edc0b901ea021c711880f02fe176c94282331c3e383c70d83d30931176e07a80870226203a043c811010d09be1378f631eba0f7c79d426f84de3d0c1e98f3e84df0f341e58f7e810f3a34043814da4ee01e2043c14d1d1a021c55192770e9505367468e67012102e62ed80f504de053403b880f07562e7c70b858b1c3616dc70f8aef017221420a6c14d01ea389c2edc26f0a0e13f4715939100f1126603688cc84df03d41378e0f029a386c40783c90802013c8669277022637fa137c26f00f202140438d7884df010c08b9276829b01dc28384fd029a19ac214414d81ea28f41fd83f51c2e386c1e480770b36383c13785fb0b8e4c9c0a685ed03e2382c96087a7268e11220a6c5c700ee17ec07a83fb07ea385c40783c9030612640a68225009a132e08980be8933203c2cd85ed03ee089478e862c829b384c70580410b32060418f832d056e38cc92c87af24264b1c443845f029a380a224c0410b3248f2137ce1b1c3e38bc70b8e0f0796496a07ac0770a0e13f413780f5089210a207ac5db093201e43a5805900ee09bc72c802f00f61d9c3f38f01105e03d47b74499915e176c9c0909f274609bc2ed88af005e00c472093810dbe3984030874b213e4b44728807f0ece49042e08e730b921db48f487e700ee01e422f84851cde1bd426584991c8a39dc03987451999176e2ed8dfa915f176c4578dfba4ee141c27e87809ae7007c93548af80ee09bc03c88af01eb17ec33585c701e928f603b8a3d289d33366b99061232122be3a5935124de16f478940f58a0e13f407a86508f03044c21547458a0e13f47c680f581ea10aa2edc5db001e01e4026804f00ee09bc19883271dfa3b54780806107a2513c2e387451e0a0934075810d1c7e085406245db801e01e4027878100ee09bc2cd8075289e0ffc2ed478180be00b403b826f0f02513c2e38745046622bc4668f771eba170c08690aa919b171485c48af80ee09bc03a944f0cd6171c00a859b002e17ec00780790c56013418f84f5029e4bcc79281f68f03003c03c804f0f020f441f18f5c8f033cec1eb8f3e8e8b17ec35ec66b0ca11326554813b153d120e089842e84df01d403b826f09060f241d58ccd090609bc03b83c907563d1c1f18f82890713247858f670d7a1e042e284828d7b1324785805f04de1d147a3803500ea01dc3c086bd00f63b943b485a71e1e08940f191ef03fe0aac1568eab110e3eba3e1c1bd009a00aa35ec7451e8e060c3c086bd1c7d1e060868f828e8b01dc0c185a5009e0eac1de80c724ee08541128ee51e1600cc07d807500be01ec3b4920f247a165c7d7847d08051326137807500ee513c264802d006a00cc0188183018e089476d8e990b4a0eac1de847f080513260c184c90e8a1dae07d80c08e8b1d14a2a8f5c8e8b13240868781021a01dc28384fd09ea140c0c1920f018e0854112878928aa4842264c0770bf61d1402680750a0e13f427a8503042a1dac90787892422515408684c88ed71dac3b487f700f6043443e8f5c8e8b0134025804f018a03ec3a287818ed201ec3b5c0611ea91d1603b920f0e8a3a8c7908edb0ca616340e4862f052e168c7a84745a41e47bc03b858b258e117ca2a8ea51dbe221c0e48f730512168c03f86bb0c5e4b3c342865310b23ddc2da91748d7b08540634483805a49ba137c26f1ed6120c7268f011e261af4782448380f24c9c1378f6b090601cc02c874b0b721d149c0802f006239647228f871cd6390477892610b1239443c08e6e8e8b01e402c874b00f61d9c3f391b9047a01e402c85b90e9601ec3b387e7257a0b0492080731ede3b2c42683c526fe3f1a241c07900b21d2c7318f0b1f5600bc924426f8e963dac1378f671cc63c2c139c02f26a109be9938f6b00f201cc02c800f0e9609bc3dd92cf0ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbaa71c1bf049d53862069334a77750341b785352775537e15a94c903bd53763688730a6771c3499d54db8c9a193c2c154d9824a0ae2a6bc89129021c0c1b3817d2342224476782cd01961f541018252a95b05a40b1802a990b3214a6994ac859b0da429a8e3b059a064a642cc850c96321407d81ab29ab03dc12854d384d230da7ddc70b1f75180e025804d0575028e0518602a9a317a433c45f38d0a17cc35a54cf9046127aa66c45b0a11297e15c94c90d0e1ad252eca5d14be00aaa65d0c7096540ae29a836f2342224481554c9856a16ac15c54c78d7e12caa62c37905c1530e2a0813d08520674a5454c1881a10ba78ec27b1e3952fe15b85a7215d52f636480cd273552ee1c68375035552e64488e3aa96f01cc0b854b582824332120c36511221f2c12087d4a96714fc0cf54b1a3662092642cc85295f2efc12d8ba6a95b32145d354ab8ec2226a8dfd1bf1df951ee3cd947aa9531414052840d2731529e28084f3091152968e28380a947012c93d54a18d961c9622785330e49527e942800f24f15276037824c990b32149a354998a824702151c32b054608a2642cc8506a62e3418181cb29320dcc104838d238608a438c82bb29370c4c1265499990a0d4c5c6830303964ec461b8263177d4ec639a862727620e327aec70906a63d7411484f5055a1c9a85ec37321791cae1b2872aa6c34bac9b0808ea92f0ef49d1804f044d525616981511c45524e1a981d728991d2e02c874b0213181c0845491802e523e0148146a91b006c0a3548b86a61abc3148720a91314d41b7827b05c251fc969c6bf02a24b4aa43c0b10309520e1a588cca90318dca06544f869646d2642d44f190a0dd4a3a547d8c3e18163028582a56f0dbc29a92b728193216a27947d29060bf4a408c84a90b0f3c807548386a632141c691d90c961ceaa40d48118794e4e1b79392a9032fa45b88367272551fe13d82dea8fb321485ec2092811321685e8bfb190a0c0c5c64ccd8696147c666547b911e1c5aa3cc043011d321685e8c8517f551de8669318a8eb03ec0d5478f89da1e3aa38c66f027951ae3cf8192a7131ad415b52618a0a10ca642cc3b01f62e340d5926127123212930c1cb06a60d2c9308e9d056a1a4c098882523aa46d2930c51f06960cac70191c30c0e49829c4cb8d039607dc9c481f906a60e340bf946b1d3a0ad492b859d28e2007c00d801d028e1aac39d94738bbe160aa38c0fb012217a4a37c263186d51ae70186710e7551a691792850459519e29e8428a713072c1a9804500864e22990c53d264151962e486daa7e70d2c8da879b27e5518600880f8a8bf14cc1b78e2f02b24adaa2ec36b27e151661b693d6a8ab101c210545380e205daa27d0bd17f551360218226a81303dc12654078d7e1cc2a02c073245d4e4e104824d23b2032c31b93931d9d500e0ec8dfea7ff01c497593fd802605da8cfd19f0b694fc631d8faf2727467ca0650bd86fe4e4c85e53ef8a6216d29e5c0fb03614f1e1049328a75f0dec8db4edb8c4a3b6a9c9c0fb270208240d8932986f64ca29c4d1c306560ad29c0c25f177d4d860379318a6bb146c20b8714a6b3431c255534781f606ca9a2c37704120d4c0e582ff0452476433581f89f8f04c47e3533f84fa049415a532b867e1c4a274c4e90e594ca632592008e571b249ff424184821caa117c353045e0ad2991c1cb045508461088604a6433efc255471b8e364704a1d531d8e320aea989c33d11994a36034928ca61f3d0c44e5301819604f220fc439073e107a96dc32323154b4e71d92b7a33e064a815ce3b2056064a956c1c1213d48a61b19228a5035034a018ecea4d7106488052618152333292fc3230569495e386820d06693ebe29a8faea49318dc33a52299106223c7138f42a43f1a4c74e50cd81e6433290cc1cb03f10c5628f871484830c5412082d0a42f0dac0ca5211a3461c528fac18104fa46da078c51f069646fc0c340ed81e203b28f2c0cd06d63c928dfd1d51049349e6938d58a377075c93c51b9a32a04f40778212a3231ad415c518f98720bc45f44d2785e2349a8c5c32b049d46162fd822885430d4c19582a1044d4336077802aa17b09ac61b44f786560c7419884f6a1770cac18e82b681db03b401550b984fe1a42857c2b7057201440ef4605881a181284fc27d005541861a991b7239a3fee13f8582973f0d2428f8b9f1df93f1e34982bc9f8303c41284fbf89fe10a227bd1cd09ee0cd27ddc27f06693ebe06681949f570ebc35985ae9f1b09fc15e4f87845e0af23d5c8630f553e0e19a91cd041a160a7b9c39908513d761a98f5c9edf013c1de4f6b804205da7b3c20906a601648df82269ec7028c1094f5d84523d5614e83349ea311542434f4786ba471a7a1c76307013cee41281310d261232792c53303293c863c988cc9e3b0de419a4f178396380c15a4f1382b214cc0c94f0b86a6072c70182bc9e0b1844a034f0183a6080277ec51f284508be195822e9dcb190c32385829dbf072c1004edb86a60764324c2090451191632286490b053b561b4933e9d970f2c3e840d38e06034a05cc3d501713b060328f169d0f16e4743407d80be01f275cc3db26e53aae1ed8ffa8cb70f5432d4aef8b6e2bba23dc3e108f53a961f092d29d470f3c98e409780be025a2dac36d27dd165e2c485b481eb) (ReplayFast.packedGroup 6 0x3c07c4479a5aa2aea237c47908dd0ac627884ff02fe1224243814302820ac48e690ccab5f169433a55ad828652d2ad5c35305713e0e1a98f82a4d71aac2455111a4d64442654c33d067e32a425e8caaab5303a40d654518f26395203bd45100ed569e3b682b6a76b0d4c9da538ba71610a284fc353043e075c84f55a58b4a0ed27b7c5a51edd10c601a84309063518c41851ff867a0cec19f8c7c9eab47fc0c94c278a5e50ac0c94c21984e12f42618c20854f0a9c7aa4ae3888610d457155a3970a131c5c84f8786a6013c0298f86845f0c241174c27986212dc6135397a72e000aad0c07328fd567e2a181b295bf14449954adb95b62b7a6e5c5110a1e372aaced1cd213f427c19a559b9016153267ec101020a407256fcd0f15be33f2accd4fb0c064b142d1859d0ce932e60de81c11971565e5ba84c316d94e267dd861e997316042b79388906320c465c51199bf60cfc8e3511784b22d8286ec52f06c228f281dd0dd223240ec8869117220616fc23d559586d6518aac9c9a713264fec4db5591887a34ba56fc25b15bd379e288850f0a1a379a659cbf709862ffa658cbab097a2e92418c8311966096465848318a5e0d84a1644bb906230c425d8c0ca7b70664866827d27b54646a649190ab1f2a8c12f8b7c95b7562c56d8aa6ab1b13c4214558b84be09945cb5589888610f46024f6b80323daa56dc25915b5561e5ce8bb504b62ab2940c891234208241bb9280ab0b15fc2b686baab0714949158722aab7193c128529190f6171c948431586961e4c8d18d79062a02a4aad55818d460a6a8e8c5b523a23c12a91c1a116e146d61a195232369368e6d18ab6aaff03ac126557d84ee0812abdc69f17a955e61e78e7aaaef16ac35b555d86020c0c1434d73aaba35cc2c1546180de518404854b7803652daabac59b03f1006e010801b01f135ce6b9802501f155ce0e08027003a05cc17455718d1a0a1a169c36705a555be29291f0aa6b0d0ca9a54dd86d253727d7c36d1f5d54a61bb9528aadb09dc14d540986f65022ab5c53d1cc113a60b68e228483224438184e9048155a619f8714aacf11642544dc786ce0dbc6e34205840a0d043a755658b4e07e2969c37706de14d494b92d305c1558e1ab8334aac3073c0fc54738bca51caaafc5a70c550a6e1a1829b2a415576011801d01f1556e303822aaa370d2ca8d55598d1e116c1434da39b4630f2aabc2ed2a39474e1b9834f23a5555636494b8aaa70ddc9c9429984ee0a62aa8c37723b14c3e1b1930eaa9f1174348554d913a1cbaaa5d4af021604347f55533a0fe040481154afa0b6041c81153478d3e51ea6d1cda3268d51d6385828506694ca601080c09b47368ca3a4dada34222449404dab88aa122a6d1cb53190a2f541a19533295e4ca46d1834f02fe0dcc1048709066a552c13a8791068605ec1b9870317d20da4a044da384123214aa68dad1b460d2ca41879b111e3c146d5554d82f60dcc38183432a9a1e44aa58be906d209dca04554d868654caaa5c2092a9303dc7035547867254eaa6ec53129b94ca69949474aa8b0d147825543aa424754735489d8696225444e8f4384923d0aa9ec1bd03f14ca69949346a8df0dd4183838ca6532e346428bd516a652bcaa1953d265230f45df946f07160d3caa2862728221c84292869306862fa460b8c2304ee233414dc13b053555161a18c3717d230e460b872b29562332a37cbbf06ea0d3ca37838caa8752bca9e8bbf069e543ca37c73528dd54f66428bd52a7a2d4aaa0c043018154fe2b38650aa7b30ec1a18c39239222343b09532aa770d8c1798380aa731f7c44893d6aa6b1b24a9a54afa95e2e9aa9bc5e90cf550660fc941903fd54d61b4817d0a6a4e6c93f80cb04060932a69c6850db552be07d81ab295e511ca695533919a305aa87c37106020e32350c8951c751a6634c86a10ac9505e34294370db54e7e1bb8301273e1e8c44d8e3b281a1afc31b9416a73f0c041b785351d9e064c0658151273d09261a5950e814709240515419808e5062a98c7bd05ca066470354098faa080ca044757826604dc3ab552f8c6e1afc394532998720bbc5f451fd8b4647f26d5d3291b5554b6114804d2a5716840f05529a3422244815832b2501474e10491d3112a1e7c94055278b4208aaa92c79d0fd1548e3cd888f239154861a185190276061a8edc51f0276476aa8fc7e12a3b0d741c051d38696147c3c991a323a54a061b79280aa37520c8ea8f049e270d9c78955198d3e46faa8bc8830fd1474e6bc91d30e294ede28f93b727c55456104951386f65022a88c793030d4d3e02a934eaa1f1e4c8d191b527c30a5441242d382b214cc16993e1032554362ce86b68f930dcc1c6429b8f920a6aa85c0130036023aa3dc51f069651ec6bc536b845a08a4026936aaa13008c00a80c0a9f7013402582b4a97352e43ef53fda9f64ff4061550791224fd2219c5fd086554161aa94bf0e4d540e06494deaa030d5400b943b29ff0ae402882b6a9fb01140fb54fb8032003c0614e2786d2389c3c854f98a6a0dbc0c954f786aa1ac429287269d9f0dbc76754f5a9be011c15a518fa31e2feaa79cfbb0b05481610192049a4f349c5fd54f18b42167415d53598a7a4d62a77c63729db032c12854eb8c322e7aa74c169252d539e2d1862ca9cb076c15d530fa61e)) (q (ReplayFast.packedGroup 6 0x28e2a181ab2b3e1cd41a6838502fe066402b80a31f7646fc325866f0ca607fca3f8aa310de2c3c57195a316292c3e1e48403096a2c3a923d3a3080146e61b180d29fb3330465b943919892bae301927895d313ec282842882c314f47b940578a86015c0d54069802609f40a094de80af06740cc91bf01ee01a40b085411ee62ba4a3f86750c0e2bac25a80ef02fe3f64571854f107620148d1959f069a1cd46518add162a015c05480c129f6180c197869308de491c20384211a8d015e68082b10286075c02b847d05753f660ce8199237e03dc03481610a8615047b98ae928fe19d457584b502fe194c1e484d10dba17340d9834d0e6a328c56e8b0f1fb2542411093889fb3340415883b100ad34060de81bf044d015e0a181d700ad2c3e0628b0f162b153c41c883b11221e4c8d18b14961f04345874aeb8a823dcc0b091bf00d22bac574d5c315d20802575c1610332067407b91bf28fe100c57195a3221a45a485290f3058a08f45d94161833215048df80690a8619c47b994f70e7e05849628aeb1a0246e2575c34d0a823dcc0cc80ef02fe2bac2148fe509fe141411592bf03ae3f628dcd1b9262d4b162b795ad29e146e6934944095d715047b980f301de03dc0bf85dd0bc6530c57592ac82c3150c034867129ee1cfc1a685411ee603bc8df81611fca08ac0de81d705613f9606081d7276653ea0b0c0690a823dcc8df81611a03570c0fb8ae983a20ac6a5a93da82c301a433894f70a861cfc651834d0a823dcc0cc819d01ee05fc8df947f1a0213b4a61842926420cbc27f82b109760584245869315d13406a3f867129ee328c2a1873f069a17748dc8d0108f232c412d8b7c9a030314668cac115b9332666a8cc92872334258fd5bd155d115e22b92be962b2c546808d072906317258acca31fca323a589cb13258a2c546554b13963e2c84a1c8b12a37315040bf845302f246e47dd86da9e3b05fc78e4e51868e3942ac6c73f1fbb189ca7b4b1b918a10d4461482786260ad2151c39b0afe15d436d84a880d34bb4413959f0e6a0e2c1c2837f05461504077819906a6194cac68b1b1dbe51fcad180689637194c338822b03b24c8c2a1947f0bde01a42e49441097501a62a184df163645a480e9053214a43cc0838069047a3f72ac6d599018152fe296854ca9330e6c2bf85750db612caa0dc0a925070cf40c44caf995e44ec1e89156a46306fc114503b879e4042657c3dd07d2448a655cb29086a2c82648c60700b131366268c8f991e4fec6488caf24aa32aa626cc4d1d9e31fa7f2c25b1a3253ac6894fbf9f7e12ca571cae32b222b8242dc7f5076a216c2d482ba904f46fc2a18d9f036606ac1a688270a823dcc07980ef01ee07dc0e892ad2985209e8df854303660d3439a81ab03320e14151882695833f9480e810720a5209e94195a30a86137c3298289104e19c46be95a525e252fca3f903b04fe2c6c36d9169214a43cc889823d0b7e48c2413c54309be19d4413941b04f62c6c89690531582459a58dcde70a86137c7f292c516362afc58ac43528722c52978c5a325e218ca941d5992505506e97385ef215e15cc35a52e78b3a168415b4fe5821a042c7f24b1b96262c6c58c8b210a2a50e2962d5bf163d46fe1c5959e9ff714b42724fe78b163bc27eec5bf05f13e6e02982ba9b9b1b243688dcc9f0f47ac38942a3854617a4200959f06064e8c1004c9d8a26143c2868c9c994301547c342a399420a8c20092e70ce90a8e15187351f36328433885dd0bc6150c1c5838503560d4c65c8de70a8203dc07780f303323dcc2149195255a00ac27f858328fe04bc1de927b02620ffc15984b52172383e35f8fdd0a5a383c2a5836d06d220ec6c88c839c66320a7eecb5b189230ac9f98c469fb30d4c079837524e256726b9cd1b2b2a3312151cf9b06a6328427685430e7e189c39386af05460ef420042a38a861cfc1a9862709da1c9c35486af0dc21774151927906a608b49a58325066208347c194991ae50a8e1a982a29f3732842a18fd9080256bc7cd4fd99942150c2f18f9b83660d3439a838b1fb23e6c0d5814701ee09f4a614ca199420d4c0eb8fdd0802013c029822706560ad42a186750c4e34227eecca103ae0d4c2a184ed0ce21774115822900960cac10682b518d234261c5873e9943150c65084010766014c02a81b3069a1cd4a0d4ca18a8619c42ee85e31a1203dc0d54c8f99423294a1c8c8e9a13005400b84ed002205fc2a08429232a160c13f8c690e7e0d341ba94a898d3005400b8c5f86aa50ec3934aeb802a005c0088541298646547fd44ed89da5632560c41915812ba662f8add95d22baca1c8adc98bf3424296854b107220ec44891a318be50cc4128d0698bf317c634945918cd34266368d63237e34227edc52d1c1d3f660ef92c4961f2c3c0858fdb1fce3f647ee806911094b16a6f92c50575506e1c5941b05755726a3195c786de0d9c5f855c586d6309a0fec1bd03f921fe379887eab8706f40fb55c18fea0aea0c8c52f0eca0642adfc435164956f62638abaab7753ec06352bf84fa4afa635c5110a2631aaadcc56f0afa18ca6bec5671af949ae0a0926aa85714bca158190ab6f08ac114927b065653eaad8c7f52b6156d635982b6ab67009c2c14ca38a22144c2878ca2ab6312241598486a5ab050401540118022) (q (ReplayFast.packedGroup 6 0x9f61c2805703420d34051864b04fa032cad18c6b2b3635cc52b854b04f65634a44883b1c66330a158d59b2b322e5213ec0a30c96015c08c930d01520e140d0834d0cde18dc2a18ca329e6568cacd854b107220ec44887932b2209f4158885b075e32eca068d3c8563431c6d280a9056204c40c28b3e84fb137c26e853d0856141c282840f1f7656748e686031dc905861b1835f06ba364a051c057027a03a497a8057014619c409e80eb03421cd41a68161070a100c30380590196328c0ff827d0a7a568c2148a5704f652a213ec1ff019612ec13e947f14ad0afe5ba84bd16dd020e263808282570adc8d582b4814719d41a68161025617a42ee85e307fe0e5c3fd80a325e104ae02b813d0226015c09e80e501d606841a6816100f20e1415f853d264210a409594a8857f1cd402b8ca315d20e141a6813d01ca01e48e684ed0cea037c07580cb0342058467984bb0a9620ec8d182bf0bbe17940fb81d10c0a20c42bf95930db2486cae4483199e6328c2a5883b23461e4c41c88912342032c051959d1ec615e48c886d902621ef4ae48c4d27122d7a302d5b10736473a15fc0cb069a0afc13ec68b024a004c13e94de857f12eca3f8c8e83fb0d2438940218042051a0b0c54300ae04f441881612b5219c478080df01ca0d3439a81fd0c0a2c3c26e853d08a635f415f416182c2015c09e80e925e90586418867100ae04f406f80e50a860d3439a8160991f31ac52bd59b1ae63f641b7942c82c318145878a5702c21372302c4df0c0a100252bc4ed00d22c3c26e853d08a64654adc863300561acc0a190a29063015c09e80eb01d2032c25a85430cea323c39f835529ee13b426f84d9258a17a42ee85e30a7a519c3548f73232a141c051858329520d6c418850f0a1a295a647c0570cea04f406f80e50a86323c2ef95c30bd2179426f84dd0a7a114c15fcf7309da46542c186ab21460afc96a4c8f80ae04f4089834d00ae19d409e80e501d6150c03c8385191e137c26c85dd0bc614f4a338f732969323e02b8ae9069a0e148e68735194613b407280df01d2032c25a854300d256dc647857f07323dcc99a85290d161b642a590d1107657248d19592991f01a465184b50056050ca7880a30bde42bc2688693244a33cc90d854b2b9220e441d8cc911221e4c8d18c8f104a395467755b78bba172426e921b0a7a05c4a2055af835a150421795ad881e031a301c6b30c05569e1ad8334ab3714b42978cc4ab333f642a59221281956464ec8d7912d1563663694891895484619f9210a9e7006400780c6a94b52940c454c3a8e2189c33a54b5814652a27dfc5c91f7d33ce296852f0a5633caa4cc4fb08554d9626f840127464bc6ad382b480af015c976526188fa0ae256cc52d0a5e2b628ead1d527f5485e3c98d7901520d4c116832b1c6546767198d790656467281dc23f1d9d409606692169fe3360ca418c7e9fc7570c2f74fd7820203f40828fe29f3713ec9304dff9076153267ec53d09553346086810b1fad2b767aa854c8c0b16949d183bd25e23e6a051c1c101450ac624584890d664d92094cc47098e3042051c32b04fe181202bc0570a860ac4051866d19fa04a456e8fdd204a0d4c8dd85410e7e0dd498c84dd085633441cc840f20752b760948cfd0a86137a094ccfd014619bc33682b10a82015c2a181291fba1cfc1c5842b08020e6423e847f15b904a6051866f0562150c02b81290cda10049d18cd095bb0d4c8dd8dff0572076456e412986a619b48dd86430c8e15040bf812899fb028c33794b500ae0ac476f94992b462a8c67e84f1021a3fc2a5ac0a305620d4c33691bb0c86191c2a0817f00ae150c094c38b02515266a4c80a2876f32841db547d8b060834a3e503b83ae5112812c38b2b1a137a668c3532b6d13c667e907a875f32bc803903b20490ac602b854305620ebc66880a30cda53dc321864b0a8205fc39f834d06ea0e2c98c84dd08560e64282840f239a511410981431f7613c43598ee489e313fc27890a3ab82123a668c0570a820ac41d790a30a861cfc1a6838b014619bc32586431b4a431c2158ca3018a56c4282840f0402084c78e95a319a1428ea7b86b10a4a19b421784ff21464f6a1d7c2b100ae150c1d753db89fe13c424543af8a8205fc9ed834d06ea04f4337864b0c8e190c21584010732141420783af239a084ca7954998cde100a9edc73f27674cb4a7b5389868e061a962c3550e4d4afeacd889a9c17382c2a652318c32415a7f2d3df10712c5629693f495bb09fc77242b1a37e0ac4051866f03fd2b6e207842a958315040bf81298e7e1b846d281288e3714b4624412986aa04a2158d1bf0a8205fc02b8543014619bc325864305620d3439a837519724c6438d84df09b210ac200816b02ca0e64207821300563eec1d98ee48e37100c38d4a5f80be221238dc0c52b46109e5608aa285632b6c05141298e361c9a051c13d00af150c0d580570cda04a4a7b80a306a6109c337854301de03ccacf8375237e3b7c587819928fe31acad18add033203bc1a991bb1fca08ac0eb82b11582526426e412980ae19b4051959f0e6a0e2c21384250a8606ac2a1817f01de0d4c58a85271fca0cac199850914be08ac0288129028d46ee0de9230962b0d4c11491bb04592c3e201840108fe11f41cb83b1255a0ae256dc64b15b5) (ReplayFast.packedGroup 6 0xb0493243c186661c2c1948233049e079c2e582c123e61b8c79e84a70b164b1c7b2845f0bea4bbc753920d1ee9019e94a81f32416490419983290782093c78180671cfa01c402381150122172c8f9870b07fa21c625386d887833c0c0338e7d022a0f04438529583de482c92087e7252a4ab478180671cf94ab6434806d1d094a5693f929504664ab403681e7058e3de2956c32f06520b84781819902ea0f0624983c0a52b0cbc19482e124c949fe793806d1df549ae783806d1ec1499608a8872a4bb1bb43758f2ca41721440f781f31f8a3cbc7868f69261607cc0f788511f8a3c347b4849903e63ed47b48f0d0e1608f47d690d5058221ba8f9c70d0e1606f41cb85ad0b0546962ec920b0cce3e2a85cc47125763ef27e2cfc5234a473c85c823323e63c0c77f91fb8b162bbc78351f389323cf48ba86671ec142e68e790b91e4e3c8c2c58aef1e55473e2db85b91e0542e638684712172172c328865322ea3d347398f5aa173473c85c8f571ef2162c5778f90a1731bb416390b90b16435479e51cf9e063bfc78d86ed23214696386870b037a0e5c2d685830b62172c8d28efb1e361bb42ec86671e0d46968d291cf0dee17643338f9126363d828e7cf370dd617643338f2aa34b469403691cf1e5a3cdc96f85971e69473e95d91cf1f023e8c3338884a39f4b7c7e688850cce3e3a8d2cf271eca4aec96f8f749f8b3f147938f031ee216fc90587f925761bdc79e8f7525be3d927e2c5b7234a3ccc95d8fc5239e3d3c96f8f8b1f3e199c92e51cf8b162bbc7c551a58b6e482c32e87f90baa16248d2925b1dfd469692d8efb1e321bdc96f8f08a327162c2c48f5299df1714383884708912cd61a88cee810f01b40434b2780ca08ec043409f8876184404f4b23964e2cd430c8b22964f18543098b26a323162c1e792a4a283171c0fd50b98b72175a1e3c06b093a0f1a043c5b9010d32ee1b18511197542be31d80d288cf119c412482985e254723bcc0712611158e32f8828807300e410b946d0eee1de42b187af26091dde383946d0eee1eda84fc2c120cd3c06780909ea1470a44149909c9e3b08fc2df81e9252a4c92780cf0107a63c7284fd12b22b20f7c78e4fe585821f9c8334fd9805e1fc27a5c05f00f521962e292648e93106401d88650e913c7689c83cd22a93c068a083cb22dd3ae629692bf27e9391629084869c2714bc2a692211c75383e7078b1d086a2c8a707c443087a3742687cd0f2325382e60c8ba9016e2d526b9c3691ac714b47054b198882111c58c4d0fa30e118c8a34d0186a21c82677c7370e45332629084cf234932ee19f8e1f1fb620ec42291a30ec6323e99586e9070109fe13f94db25b531a62898a9e989b0dbc9eb4ac18a5612f42a54a578686061a4cfc36d1fb5224e180953090631474a43460586f647ea198c0331d7103d601e80f4850b0a14aa742118c9a084218fc33100b2181c18f822c877301b41dc460386de384a2b9c53d0855117629a942885af0da493f42b186a64f3a072c06d1125027e2888f4a80af015c2a182b101ca044c04f8543056206b416b866d0c8e190c1a991bb15810b5e2a182b1013e530c39f42b385ae13e2051c3b108ae00aa04fc057056603a42a085430562039439f86e106aa028c78e809f288e084c98694c08147150c158873f00ae0acc074854101ca028c184845d0cde19c42ef842f0f1e56bc2068c6888bb015c15980e9265a0ac42a1873f00ae0acc07480e50cea191c3218830880b0cf4a5242b38a8606b4158c38b0145037e0c094748147028c06f866f1dbe180c05180df0cde192c76f82b11fba1cd464e863714ae2e52158c5430e7e028c02b80df0cde3b7c33686370342328c1c286032b360ac4ac6854b243620e441d86bf1122485c3948d6281bf015c05180df0a861cd4a61811301c9037e2a180df0e7d0396ad4811881bf015c051813d080a19c406f81132645037e02b813d0226015c05184050ce2328c1a9822d06560e14115813d01ca037c06581a10ae60acc1cb839900523dcc1ff94670a5212d40b9854b28fe20e4ae488911362267c98a89ba856710142ee805709da328c05181d706a619c48dd827d027a037c07280eb01960684015947d08ba181415984b507fe49ac1de4605a43651fc34294d8856711741a982b3057242e409881411c1d0ace22e82b3025e0544a158c4c8ae713b465181d706a646ec13e85ef0ae617241708c8f096a12ec30284af24064642647d5c9189b2dd45bc943916c9101602b813d0226015c05186750c4a3b7c06f80e501d6032c1a98d01080a23d402b80a3070a19d430380591dbe00ac95681a106a62ba4ace909f21764cfc15a947f0eda323c20095a2880b015c0518edf03420d4c2a181d7044e0cac85d82b50286014c9b291f3080a1ef4ad18c8e84fb1674a0140a384fa1cd402b85432b5209f439a80a30c86191c33680570a8620c408c4a5794ae216a418cda518d220c213ec0a30cde07fc13e4b0f86be391213ec54304fa1cfa52bc36306da343a42dc52d1fca152a418c1ad0a8256b42154603896a100cad1427d80ae06841a680a30c9619bc2a1827d0c06032c07280df161e100c9b284b504f6323a301c27d070a015c1a680a30cde19b42a181190c964c342018401072e013c3fd80c70046060c2078fbb08563b9429e8fab09b1)))) (q (q (ReplayFast.packedGroup 6 0x7c441787b71f16043403f46d38baa1b4c7a5407f80be20bc2dc92bd05821f447e48f7100fe20463b3924126fe21923e8d1f30d7e17323dbc2cf23e6017c03e870b0e12172c3db92231fb228ac3e886e10b2e28dc53e88112aee39c253ec70b0e1255dc7de4a378b5a1c3438482ad039618cc7de47d1859e01f402f87d10f6d28ae9748f908f6f47cc2e588690e161c247428f791ec24b640868ec30f6e4b3c42c85971eea204e15695768f6f01cc02f8fd900f6396c018809d255e3a9a370c6631d0d12661c586e088970b049b742cf893201f40f880671c523c3402f870b1f0a0434440844b1f5a3da486a9351058200d4017803110de3d247328ead1f6a027416792b51d91112e38485bf047a20bc32f82f90f6e0dfc409844b0a861cfc7db48818a0a526224cc07d03e23da40f880671c520f5c7c243c7a4b63eb203ec06700fa07fa0adc4a70d1501f66c58bcd078e019c19084fb06520cbc280807d0bbe17242f085c705c2056c24c84a91f8a0e340cb449986420ca424c838d110228ac6de8db714631b1c7ea4a2b85e237246e68fd4910336e46f08ddb0da23f520cbc19718191266384873b0e7a06940ba419797c20bc45f9415b865e0ca417084fb0a02065c9c784991e063de46c984930952056c641449987b60f5c7ca83c59f8a3e020cbce8b1f8a3a3c7be407d837a16846c58bcd078e019c386870b23e6160c1e28f3d006a01f404bc3e31ec101f678181510e1601f435f86d90db605b4160809712c223bc71d8535032d01f67818f7924da1eec967807c878b0f1401a83d11e661264197832905c2220451585e914aa289e52586c9144d28ae5158a31152e1bbc78f8fc51e1128c627d85010da21b245188a7c94570cbc19482e109f614045158a3189523f1478f4881858e28dc51886c71d79126678d85c5110217a424c925b1f9122062f588811faa08f43378fc89e670f141e8870b0db2129c1ff89229d7b434c43243c58e163bfc2e283c51eae1b6436d8493094e0b04745906726ee3ca21e2ceff0b8a0ca419786bf24da0b1c17087bb0ffa28dc0308a310d8e0f141eb8f409b173af45e683c700ce38a470e8d8b23e63ccc70c4d8b9c221714036833306520cbc2e485c705c238e41278e3101020b1c11e87bb1b161ff49ba4f33873a3874708870b1e6638e442e88711d1521762e2806d0e161b6442e86da9e67387470882c721aa38741e58e209e5b0f7403087d09da300bc0188e429d9b16b438587090ee9320e23e8f74979b3c9c7668f2323e6019c70a8ebd1e5e177c2e485c71e6e320c3dd87fd179a3cb47e28f389d9b019c0ff80671c2a3c9c1e88efb1d9a171c7684ecd9df63b34768d25b1e653b3624c866f1e71126638686510466126275ec0670b9e07fa371c05f10b24b3c3714dc3a4c24e3a6bbc41924891dd623e86b48dc70fa496e43c7865e0ca416f806709f614040ff8d850dc616c42ef85c709660f1c71c8f371e363b447bc8d771f463f147ea43c79fea0ca419782df0eea0f1c6c9c3330652093c7818f71058e364a1e3c3330652093c1e38ebb1e2a0b2424e8d8b1b8a18ec6e143c781020b1c3dd87fd078e3b346c9c23d1b17363c6c586c71b251dd61998329049e0cbc16f8efb1d7a3c9c79982cf093a1dd2747cf5b07a238f2371c1bd065e0ca416f806703fe16846c2870d0e1647cc2c181ff0dc613ec28084b3065e0ca416f90cf1d1e482c9068e391ef20f447ab520d94560b1c1678ebca417384478183d11dfd433e197832905be0f242f48c971f8a3c7c27d850109663f541638a2b946e28ac3638a309f8b1c242af873a992f3bec75e8f27109a3cda371c32f06520b7c3718e151df63af47968f27192e3c8a371c4fb0a0212cc3718ebb1e063c2478d8497059228aa371ce8b09f614042598fc50dc63b427e2c2c5146e28ac51886c71c723de47ab8fa3192f00d464b4e8f89f61404259832f06520b7c5138a4314aa3a363688f371e360b147684e8b9d1638947b283d11e893a2e7458e1907b63cf2745c3cd07ce38726c2c70b28c9320e77d8f3324fe20ba3dcc4810d691dd611e8d8a8dd73ce43768fd485eb1bac37b8f3680cf0bd403387750ef71dec1ea83e11e791dee7b083cf1e811dd61e480470b5a494a2fac5f5079e0f647a245f59eca0f9479e42f580ce0bd41e4804700e20f0628284fb0eea024217ac1f31e1a3da42e281ef1e5e3b2425887bb0ffa0bd41bf8fb70dc2157c7c28e8d1f310bd60f98f0d03de3cbc76482c506520ccc023806707923da419782df09621ee43e983c1049a3a2c11d8d9309f6067c66c853506de1c246c8832105ea3ec46c7869f0dd236143968c8311290bd638587092aee0a2417a43c180de1dea033c1f300ce3da403381f324164b047864067a41649043f381ef00ce17d41e046e39d8e4c6c76145f58bea21ac76145f58b724dc44358f268783019c90592411d76473c781806b24cd019e8e7920b0fce019c1e0886903d24af411985f524821f9c41792bd058207a411988690a0a1c2c27d84f30a023f1437185cb24ca3a3a7e2c493078a499474245f5858207bc2fa92651cfd17d690587e70102499474943c180ce482c92092671e05019e94a800103de482c7e2885323de1f9c033806d255a0f042fa823d1ee2172c8f98f3d24d648dc8678f6d1cb6089496645f583ce) (q (ReplayFast.packedGroup 6 0x262d5807f00ce1c3438483a71e1e18ac3198653042a0f1473a810b00110f1638592250db23c342e583c6874f3ea491281028297117c2db80518cce4772000c07f00ce13cc2808869275a0f1422f848700a2000401d84151a5e27346a483a709a21fac8f78d451a821f9c42986c7029627143f88aef0ef12716386870b0e1206f42d085830b9217743158102829701fc43e814b0ef33ed436e909f1e190006028806710d24eb428084f3078a121c22f807f0e161c243bc87f10002181c2098d2f1a920e9426884d523de35146a088530d8e21f47db8fb50e76212433a487d8b6e19848ba400180ce4eb43bc87f108be01fc43e87d10b4e3ea4577885310a247bc920800090fb019c9d6887f0ef2117c03f887d1e1e394c73286f30b6e002c51b487d9e623ea437985b710f921fe0338fbd1e1e39c23f8c58b0b2a3ec23bcc45f00ce4eb40a5877910fe1cac78785951f791de603f806707f62e12395c07f00ce21fc7878e2d00c200d49a6810d26a9052e2d0807f00ce1c343858709037a104c69789cd1a92134426a85831a8a35042e485dd0d8e1cec7ea405180ce21a49d6850109e60f14243845f00a201fc0de8f8f0b2a1cac7c285a125a254ac4e28f890ef2106472f814b1c42018401a934d0fe61dc403d80fb02022bac74447798e1a1c2c3848d2f139a13542c18f950bba1cea395c869078a117c53e8f890b6e019c9d68f8f0b2a014403f86630baa214c8f7934d190635dc71043c580ce21a49d6807f0e121de47c7872b1c42018401a83c51cbe28ac7c284011a6234ec34e919110b24b3c3f84a2b80ce4eb47c78709138a3e2420c860c938b16843868709110e18aa306cd47145634fa1e2c067275a3e3c2ca807f0e1a0ccc38583290e1206f47878f890c1a168434d83ff078a27642c185c71e0e093c7c5823d1a310f1625a870d0e163e541e285dd0b06273c34e89d48d371c246988d3b0d3a34e2306c3910e123e1420085b70cc634c44e28d3b1a5e175434d860d23311cae3bc88690e56019c9d68f8f1e56052c7c084630dea35320a5ca7d00ce4eb4028807f06660c846c58f8526ae0fec0a5822c9b173cac7c48f8f0b2a16dc85c885323de320c6bbce5f022e023c00c9366990700ec6bb4a7d80ce4eb47c785950e1a1c242d3862b110e3e1453e8f8b0cda3e5253ec07f1de23c1a443c6711f291de60338869275a1c343848887082610543bc85a114fa2a5c315866b15d12a5e2d0807f00ce1c3438581bd1f7a2a5c2c185c71e222f3692d8fb8952f27244e783fb08c63e7253ec05100ce168403f870d0e1606f443f8f0f1c5a00d408693391f72171ca47858290ff168403f870d0e1237f473480350c5619ac08693391cd91de620a841300ce4eb403f872b152e34c41d083a30ef221fc7298e711cca37f437980611d96464243fc067275a3c3c7988fa91f7a21fc716477980ce4eb43bc814b14f92a5e20a872b00ce4eb402884010192051ca85811714fb391c0358a379ca639c473286f31d45221e0338b8690d3019c7548a37110e21a469f80670e12351c2eb8eb314571a746a248879d5228dc03f806709e6140422f848f294e16ac51588871d5928de0338413082a3abc7878e42945734bc6a28d4909a2350491286c71d69221e38687090b6e221c721847b0ca619843158eae910f162c03f80671e1e3abc20992b308e121a675488870e161c2435a8ea900fe019c386870b06421c2419781bd1d660ae443481e1002e011c02685831c0a10047218b310b8e3ac2443c067064213cc384832f0a02169c2d594c91d5e3acc24784131a7e351c3528d1e90fb002c75147698b561da2433c8670c8121de920886b1dfd0006963800110f921a669d8d310d4a3472409c06d10ed1f4602892748f6f3edc3728fd08ed3019c3858709275a529c35a46e391ba18444624097847a344203fc3c900fe1fd404b86e307ae0f447a046e39c420f2c70c409780fe0f243fa8e1d012e3cf234bd2510d2e388203fc07f0cb701bc44042cf9ed23d241e58f8480ff0f24033935280fb01f403f8f6507963e0203fc3df079a3d8203ecf3d1e820f4c7a24067859e01fc32d8eff1e0647ec42991ef00fe0b3c0338e110cb63bfc1f4807d0bae3c64371845f110e3a7c395c2ab0291196e03f8f0300aa019c03f8e1100fa0b3c0f880610896100c783866723ed112e78385d71e3216241ee806123e6015432d8aef021a3c5442888590b9649049678f1b109601ec75d80311d3e0aac23f928680ff0b3c033807f00fa16e439588510fce21a470087b724821da471c92d91c123874036937508951ede8338e1c8ed31da416082db256238223b4c70b10de38749af8e308e57019c03e807f059e16e437085d71c6a16242ea92511c411c1671083eb1c491b863338e2080ff0b3c03f86e107ba017c81946e38b160fa49a646e180fe1f9c42882cf0b7201f42eb86e10b123dd2370cf6107de43f203fc2cf00fe0fbc34bc3dd1ec1175e3858709102501fe03e870b0e12204c03e82cf00fe175c371807f10a24b0479e45d7a326017c41785b9257a0b0437085d50bae199c7c785970e0a00d41c787c304c6098411a805f105e16e495e81b71e961da496791ef1f2e1a5c9a647058e163d5c4378f4e8d2f1c24351869d0d2e20b42048705112a1cac6e783031b6101fe02f82cf00fa) (ReplayFast.packedGroup 6 0x2470e402f80123874086800900ce00043fd821523e600bc7b48f030b8e017c2b18f70805f00241e1800123e616c403f80671eda3c3c72d8f271e0600bc33383c700be221411e8f790b963dc203dc55f0931002600091f3001201ec370865f1c52171c718407b80120f0c03f8067021a199c32f807b1f723c5478782730cc101ee00091f300fe019c2e38fa91e1a3c3c1398e64801301fc00091f300f60e9c08683c30b62019c00485c70b963ea4787865724dd00261e180670bb204341e1800123e616b4033807f0e1a1c2c0de925b1f723eb478785c90cc23f2401780e500121fd21d3c3a71c5101ee03f844b00f6384492d8e3080f7173c00091f30b9a0f0c033807f00c21824369810d00f600bc3308f0f17991b4e3b38fe51021198692d8e6c8c130f0c03385d99e223c547878b311c9d112e2e783c3000247cc033807f0b96182403086611e223c6c787810d0cae01ec75592cf1e12216422585d90dda3bea330c00100c247cc2e583c30da6018403f810d0cc23d2a369c5cf000216b403f80670062195c78781031d5e22143e88f308cc301fc9114657800216b403f8067005e3b443e886568c1300048f985cb00ce4d3c03f8e111c7201b44428e15055a38d49658596878700048f985b100fe0f0c36986091c5219842c38e1d24663842304c06700021fec3038333064208b4000806700aa141427d860908551b4e00083a723e51b3e21e8dec8d8312ac36e46579cca393c73a8a5f1ca50f0e1e18075000247cc1d386568d37017c086885e8caf100c32b460d8fa2122a1e1c10d0c1a1984000806707861fec3038333064208b4440811315cd18360338001078647cc57485cb0cae0fd4306807f1ed23c347da86651aba354436890d48787000432b83f50c0e0f0c000865707ea181c033934f06420cbc9d1847d08fe0ae424c867a8caf1fd4000460d80021fd42d5c4d127450f162dc810d0cce1b4a0dbc23d078d00062d58075078a000403f80671e7a06dc200860d1eda3c3c72d84151a5d18360008f3d036e0f142d58075080201fc03385d7882634ba0dbc5ab00023cf401a83c500fe019c0de85a10c1a3db42c88413248a1fbc43181b7042a07747b8869b0ca621ea0eec657270506de0008f3d078a18347b684130b5600d403f8591248a1fac3f385a1071e019c386870b037a07749ab80170b0617240db8f791e063dd493682ad1e4d16ae1e28001037a16ac2d08f3d0bae18347b6841315d21a6e386870b0b8e160c530866f1ef9183600082e70ce23df22ebc001078a194c33282e71ed916ae0008e1d078a000479e8f690bae3db402380670b56396c7818ea51d0a1826037932e8b5719842d545d780023cf41e280671e1e0b9c72d86530b57473c23d44698cae105c10d9382836f16c42e385c91ee23de478185f70cfe06dc3a343c7820e017c85543c580023d82088c11128f10b9e38687092abd052e1b685111fb50006000870d0e12052c7a685a70c562ba43368f5a829700047a0807f02963d242db85870cc2175443b88508297000403f80670e1a1c2c38481bd0b420f140a582e71eae17242c189d9139a18444e843c58e1a1c2c4e48583074f171c57442e78b4200047a080670e1a1c2c0de82e70cca0022173c06700fe00040a58f410cca357436486c71d7a3bfa0a5cf5b00a319bc57440099ab617744ea858280030e4403f80670e1a1c2c38481bd000200fc004859100a216840a584131a5e351c4e689cb1a9249142c187eb0b62171c2e485dd1a8a350c32b86091f921b043a3414b80a216840048591000200fc098807f00ce06f40a583a708be529c96387eb0fe649043b893731c42011c1fd82e724d23b144258f90874f1c2c38486b4829704c4386870b09e61c24280848f1f1e1a6c234860d1a9e273c30885830bba352a028c009000200fc098807f00ce13cc384850100a216ac247814b0b6e0e9c7c784691a9e34fc30891dc874f48dc8ef887c82973e147d8841308d234fa028c0090b22000401f839100fe019c386870b0e1206f4028814b1f0a104c6a389cd139635249228d430c12160c3f586570b621f9c7d687470b963c347da86cf20cd052e028800900ce052c20986611a85052e2db8009000201fc38587090cc6052a028c0090b22000401f807f0e161c2432983a70b6e17548ee885308be11a48f7923700a10e9e32980090b22000401f807f00ce1c2c0de8f85082634bc4e6924508021fbc023886303be08549c18ee51f590026000807f0e1a1c2c38480091f12169c3158653110e3e142db814ba3ba117c23480518d6a3e3a004c0090ed200040988009294e01fc03380510b9e0ff4698846508d23e82028c00102620024a53807f00ce0e9c43f84691a62273c1ff83fd078a2a5a004c00100fe019c004814b00a20e9c43f859508d234c44e783c51f522a5c39543c580ce1c343858709037a3c3c2d38e650b06177431543a780ce4b8a028c5b700a2199c23d4051800200240a585b700fe21fc234805082971c2c38485ab0d690026000813100fe13cc280848f029606f427d870b0a0a1c34033807f0b560f141d385d700ce0ca419780091aa6358435f86d105c234a21e2c4d1099e27246978d350b0610ec69b864708510e9e2eb806706520cbc00486bf074e355c36482e11a490e9e35f8329065e1b1c36582e11a59))) (q (ReplayFast.packedGroup 6 0x147c2ba856d0bd62b9433887ef0fe202a46bc87930f3620ec44787fb150a04f43f481130cad1fee2a585291ee51fc61cb900b0052007c00b80251fbe042c20b88c514ba046436980eb0196269caca8a088fdf15b41e485750bd61fae3b3811528e11f461ea83c90aea15b41cb8f012276439c03685c50bd62b943298671227e44f411e8fe9105d1ea615183c9003e005c04a82a30fa21ea23eec7d320060f4c80247d387be0f3480747a9879215d42b683970fa6401480783cf0f511f4e1e485750ada1f4c1e583e10bde404a3e9c3c90aea15b41cb900307aa17bc80447d185460f242ba856d072e25043e8883b07da153c1f183d707de17bc89243ed87ce0fb23e8c92b05460f242ba856d072e15c437b912107ba1ea62f794208ef3475472a47698cc2520a3b3c01f002e02423a8c1b903761d3a370c6e11255126628f87dd1d05119e3af866885470a8c4a0846588ce119423fc55f0aaa156c7c98f952381119623387670ea21264232847e8ecf126423f84670ece119623289308ecf15748b747519f023dfc29c91c08e870ffc2d683fc8933248c3a184d509311d1e08a83fe8e872504151c92b08fe0a8c41d86f78f26468c6bc84191d050a8e233851f0a9e153425a82a28cc302c48bd447f88ce198428f894108fe35e43cb8793101220ec2a684e7083a24aa23fc47f14c611fc2338397227219844a089230a3e1c3c2b68017016202dc37088d713f22a2439586d3136214bc2a6883b23460c5474181e10c0e342490b447f88ce0e5c89c86611282248c28f8399125602c405b86e108fe2094446880b0a9e153425a852907fe0ff42158429022a19bc469447f88ce19844a0892b0dc20e5c79f8f410e1e15d42bf869d08fe149c8e0853d0db229d453586c7226d11fe23386611282147c37b8f7309da14a423f8dfe8def119c1cb9139124615d42b686f7096a1bd41ff83fd220219bc0fa85ec8def1a7c2338397227219844a089230afe153c896883b09a21bdc424866f226e1b94897472b872e516a37bd1a31d06181c387874313e6287c1c592168dc30d2c28f809f1e0a184427387dc8cc30e5c89c8f411e7e18322ecca850a3e1c3c2b6857f072e232c32b8c852a861fa435b8a6d111a12343b08131289d15662af913888cf248c330892b0ae2176423389308aa715642a991c088cf119c37084d512811b4e1cc85410da5176623386e10dee1c3c2b6857f08be1ad44a8883b08ce0e5c34e914b0abe176237bc4d312811b8623384b50a3e24ac2b8883b0a9614b44b046d381d210aa2ecc467096a147c4a085d90a9519862b1892a88cf0e5c1fe84670bd223d2304c3630701119e23389410e1e15ec2b6862b12920d2c304879b111e3c1449546099af202a449585630a72182232bc8cb190a286a304c39700ee195c20b91471e9a182232bc3972092395c304460d8aae18262ae91c088cf0a8c233883b0ae224aa151c5290a5e14b42ec944b054605b44dd45d98a5a14ac541446788ce147c2a585cd92a212f449c446788ce25822b8c34b0f26468c9ae8d7888cf0e5c23389310ae21e4c8d18f3b289d16b62f4808e88cf15c41a587932346119a2b8c8950ae11626456843d134d15c61cc839b02f254bca334563882a104c6664499872e0e6c290849909121336349813101e112661cb839b1c8911fe1cb839b0f26468ca27882502621a4c247446588c6119407843ed872e0fb41ed9120889717ec2ff825287ef159c2b8862e83cf0b1c11e81e687870f242cd91d6874f018401987a885f716342ea42738692184c28887148127105404941b78436217a03fc5fb2a7e18aa033d1f10a4606b202ac041258d00be2918b348013086491e40018002002422f93a2801300240db8f2b005e3e0400091f300fe01547c285c900cd015600481b71e5600bc7c0800123e601fc02a8f8b0b96019e7b0926b0ea23e4202ac02f00123e040db8f2b00ce0154000934f051201fc31b91a510ae1f4c8f482fb099a0dfc2a18814836f00bc0338001269e16b42798501055a06da02ac02f00123e0400091f300ce4d3c0728f2b055a3e3c37886e700a9039637786f700ab3e442e48f8480633ce437b8fb6805f00bc00480311f0900be017806700024d3c190832f07ea1b7c6e14031805e002479580551f1e1624379803080ab3b340004031805e002400091f30b62019c9a785ad00fe0c841978693057211fc7b0924b1c42018497b402f80f63e54004c00100ce015428284fb001200c41fb802e806300048f980310b962ba2018c0e50062019c27d850104e60bd42548d5285eb497417a8fa285cf0d2c8e38e8284e7126400083c30b5a0e5c38581bd089609cc1d38ee505cd1266033803101ca0f0c7ce8fa324ba199c2258d5b1f3e19b47d240e581ca002400085ad00ce13cc28092270c19112e31b8ae8874f3db424b810284e73dc47e484971f3d03969d180008063002400080670b5a13cc280803107ee039491381b78fa2122c9d140e58012000401883f907ee3e647b491f300fe3cbc786931b24b63ed42e58fac80630004004806700aa141427d802f9c560252004c3c3000216b40338009005e1f440728273000247cc2d8807f00ce3db47b48ea71e1e171c0188e5b1ee206dc781427381ca019c00085ad005e1f449a782ad001201fc7ba8ea70b1200c41e28f0281cb) (q (ReplayFast.packedGroup 6 0xe641cd8fcf1fa21422258c1510d7e12ba232c43d0a9907ce910854683cb0794291846483cb07942ec81f30bd225a40f285d903e617a413789d883e707cc232c1e50bb214e41f2866f0ac107ce00484b083c307cc0f041e58c1a14e42ec857b0ada007c00b857f072e009434d83ff08ca158429185210c560304047949103ea07cc35a822b03ca2a2c46e826913f9079615d81e48dc309bc4c6446587ca14e41cc842b0c1a15ec2ba865101ee119439b81a888cb0f9429c8399085615d42bd865101ee18dc065800912b211944c693bb12c91a6e0ee85d88c1b17642ba856d072e17ac2f6808d07fd0f0e291870907320e6c1e1414d803e005c0a645f7887e415a2ecc39707fa16fe00489228963148c527826f12e90f0e0bf876a83cb056c1cb8d0f21b244748518a1682b7056c530861913e5056e308861313d50206486891512b224c4474827723b500ee1b9924e8013002401d83c90aea15b404085eb00120f240ad81e500761fac04040098076056c1e4801f002e0f341ef8009012907961cb8f0081030e5c040912507d64482040c3d907a644ba01dc3970d36020487381e51e02194c2ec866f0ce216fc01d913c83d314dc2b041e58d360e5c0f285d881030e5c34d86f702b617640fa85f703e618341e4857507960104879806d03d2459c25883c3235a45b4040916a89631a6c1e581e922ce0e5c37085d883d31a6c0ad86f7072e17641e590f30b8a01b40fa85f703e618340db87730f4e41ec3f381e920ce12c411982c124ca42922fbd1030796443201dc5f7007506de10c8448810306dc0404773843233ba3b5c53b0a1100ee2de803a8d3743b41cb91230ee643040ad914d0ed6045c34d841520991dce1cb91230dee056c0f9915707c245323b5c0170792007c048815a8def056c1e4801f002e0252370c6711e0118361cb90b5000517662ec912d079e45922ecc3d5079644ea2dfd169079644fa2b9ccaf07b60fc41f3912489970f341ec900882b7056c265456384de25e22aec96d016227aa265c3970996401c80883cb2039132e1cb84cb07ae0f8c89144cb872e44b41e8914c88d314bc1b38adc87db296434e8a6287cb14e47b942a38d8e040a137c2a30072079e0f38399073609bc23f855f0aaa156c1e58f7b1efa1422137c39707da09bc1f243ed872e01f21f2c3970c1a3c020f3c399072e0e6c0e38f010aba155c03e826f0a11071e1cb855f0aaa156c7ad8f59238106de4239258807701b411e92d680730a8c1e485750ada0e5c3d48039036e00241ef83eb224a17ac1cb87a9007206dc151800907be056c1f5912521c612d478086530cde19c489491270bee00ec83881150bb2131c22188d68013056c1cb84b51e0244841f2914f03e6000c87580410b32071c8a9823d0b7e079c329867122a217dc00488670f4d079e1cb912107ca453c0f2c3c903bb15d42b685ea838f0e5c89083e5229e12d478083c90ada2b920dbc2a302b60e5c25a8f01079215b41e983cd07b244bc0fa81f32202000c872806d036e2b9489941b78e1e15ec2b68397105e1ed490781b71d0644c444686710ec218b4a2782151d3106de41787b5241e005c1cb80250432071c42f876b2085056e1f683970fb900e63d482a307921c3c2ba856d036e15cc1f1856307960f8437080392036404c2f58ae50ca619c480b90150b22056c7fc8041043248f43d5938282b716442fb83e307c20f2c809802903e23ff47ff85bf00763fb40ee88610fce4dc40f38ff702b640620eec017004a11a40ee8fe1042a132a01dc0651e3900e61f083cb079215ec2b6801f0ece4e4407d8115007207cc83b904f22c243bc04d8ec1007645740f2821504361ec48ad41e5847601942ba857f0eee51b42e1877322be1f9c0f282c10db500e61e583e10dee00e487887ef21dd1bde86187ef218900e61e48767022a03ec00f939107c20f2c020859900721bdc0fa9077209e026c10b923526091bde88487ef221500e61e48767022a007c9c882eb03f21fbc83c803920a11b860db82a30ae60f841e5856307c61ea41e4801f002e0e5c808915703e642d487680910d37045c08a904d007241d22b9c1b70ae6250232bc3e9290915ce2a7883b0dee24aa0dbc2a3079215d42b683970ae6448489c869b0ece401403083dd225e17ac5728671226644c432b854f10761e4c6bc8107036d195e387856d0afe0e5c4658657150a321434f86b722691a6e1cb85732272448415183c90aea15b400f869b2722044c80283dd0fe244ba34dc0fb072e15cc89c912105460f242ba856d20861a6c802806107ba44bc2f58ae50ce244cc89881b7836e439234dc3970ae644e408a869b265a0e5c2b990430f5244c410d89410a9e20ec47e822b264607bc486824922011a6e2b989410dc225222b9c2a307920e5c3e891230d3644941f7857320051a6e1cb87d122560a8c1e4851f0aea15b43f785eb15ca400c3389129021a1a6c0548d790f2620ec40887fb119520463e88397054644ac3f790030ada0f242ba85eb0ce22b94894869b0226204234dc397224e410410d869b21c520463e88397225615b415183c90aea1fc6a3885ea8fa30a8c1e4801f072e0f5c3e8900d0ece4e4408a904921d241cc2e293408fa30a8c3e883d507ae0f241cb87f1201215ce3b3811505460f241cc857309b91fc615183d70792) (ReplayFast.packedGroup 6 0x465c058896c89cb14b4a19424b87f612d400f8077128213940d080cb0ab6153a0dbc01f07da06dc39a8671002e009406388e9125623f41258958836f06dc00f80170ada1cac0ef8003004a031c82d855d842e23f20dbc3ed036e1cd400b801f0ada17a40ef8003002e0094063905b042e157445a41b7836e0fb42f48982836f007c1cb83ff080212d42f48077036e25022c4c5910e9106de0db852d13b9158e4d3843b135d007e014813d01960e6421485410a52007c25a8077128221a42a5855b907220ec8d0879312c23b3c4d389651caa264a2aac029073210a42a080770355139600b802508ff031c08c43ed805215ec2b686790cea1cd4319401f872e0ffc1fe80771282007c00b83ed0b5a1dca1f6c029027a0e5c3a343c380522ba2137c0011dc63b742318ef283cb1d6c38a41c78002086400140818666272a03bc3e500530204014856314c900a61e18081038e00a44a081e50af615b400b8397004a156c2aa81a7018211fc3198077238209bc05b80b1116909be1cb826f1cd2104c72b43c38102071c014894103ca005c012855b0aaa069c06088a908fe26242bd856d072e18cc4b680770c3202cc73491c0838f071c1e189790a3e020453243c3838e146c28e80811311071e48e83ed038e0f0a23fc01f00f247041908333085b00041134081805225040f285550ab6020400f8017004a1c249ec91c103cf031c03c41c7805225040d1808103ca18dc0f381c7085a134c39589dd06c611fc44a879309ca105449544e5a50623a223fd40d0e5e14c44d5442d94aa29044ba89a3082a0cf4a0694ab03110f0e21686e1005225041e181a8885b0fb44528029128223a419e81e50c6e24ac21c88cd12461e442698891127221044a843ed8052250423f81e484df079472e8e5f0ab615548e0402980521392125c0b7246100a6216824b0b1209bc4b0863710d222b4069802906da24c2125c58904de258429680810c6e19bc3368735071621f4069854d061a0db441c883b1122468c39486bf126221f42a18017004a030443f91e3222612d412580390e2a25e430c896c80530dd40bf85410b1209bc2a180810af600a42bf80250e120d448e085250e8619ac31394bb04260cd4aae83ec8e870d4438485890a86020400b8d010e8649eca5d82ad11091d0e2c485430af60094109833529760a7cac245cd81ce1d32272c91d04de258431b84e5125509be13785898da623bc4b0852d0c6e0e64a06836f11361e8c0ca80cb085614f42e6886910b509be31b896104de0204462864b11720db4287885b0fe2007c00b8397096a1d0a137c081087a192c504826f04be28e2137c63712c214b421e80810c9628241b6872f11361e8c44a87930fe2005c1cb802510d203044bc826f286a1ee442d8faf13d60d4439a84b50b12189c115885f07fe0dd4913838c8fe32c6c21e844314811ee646e843d14c91d9e3dc82b48dc744e48aa83d1204517668879101079e441a2dfc34d0fe1154e10c903689cb143c8dc444586d2034a216c64b0101092e43e8a65153a26244fe852d04950fb600f8017072e023c47a840112450a8e4be861512f1092e443854682b7056c54589fd0c2a29920dbc9bf139a13944ec414da5821e9c0db40818aea15ec328898d0b7e15b41cc857f085a18ac43b85390856092c0758081029a135426986d912920fb447188d70dc60a8c46443ed8ada15fc35a895908fe10fc2af855b07da17620a6c14d139e111453088d3087227247e28552888b15ec2b6862b088a231446b86e3086e17448b844458ece11124e7ca471482230c21f847e888b23d421c844514c102062af856d0aea17ac26a84d3010206a24e5c001045102060a685750afe1b64040855b23810206a48856d0afe1ad4014801f02e60cbc190800105d20af41c682eb010121de216894110fa15d42bd8651131a16fc25a863710ee1b841b7885a93930e5c89c9155079e45da4b8d029283d10b62bd8575085a14e44a085290ca216fc25a863710d2152c41c8891131a25c23f7c13108df02a40c2442d8aea15ec3288399085603ac384814d2382148c4c681aa87370e641cb839b085a11bc3f749c5868e086c0c446e18dc22a724dbc52d0a5e26ea4d8c00106660c8411445bf8b7e15d42bd898d0ca116fe0f285750ada0e5c2df83ff07fa17b404681aa931b0e642a080f70855260e00f8017011d25c6477940d12c122b6434852d01a61534186836f107622b44b28f21134d1dce3b988d3087a29823b9c43b0ee525a607381b2926325c41378a12922b383c21d8b1891eb0e5c47a9421079e24361ee900491eb0e5c8908657229d212e1e4884a9197108c1c04887a8a220ea442c35710be189cab7958490ff260c1378a9290ef21dc4b2487d8a22143c532487784de26da434c5130a1e25e2433c6510279218692f838c90bf0d5c313872090af0d5c9e248518b9e1bfa425c4df0011212629288478e6a189ca0848158c4e1922408c73510851fee8d994568fd70d8c3f547f185fa4c0a3d5c34d0f551fbe292848e8fd70ce4a9c953a85a709dc17786cb05a5170e1778ed483db170c0f647dd9c063a723e8d1c5030d1ec689c841920b51eae13d82fd05711ea613d82fd06e20b7a3bbc975148202dc4f34773888e23123b5c36d10b51bde474826f12b11a6e1b18fda8c1b3d6c1e58f948bb3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8542e787b707ba000477c80330b6e16341c881b50e121b2c3628f290fee1ff4907935b10b2072430782fb05123f0c32991fc86631c246f186c91b7507560008ef90e1a1c2c38485a329ce1ad410a845f08fa39ec7ad4125821a3e5201ecfd506623df478f807108ca00f40ea8f5a807b01c40008ef90b1a173c96f8fd10f6e165c1dc8853024a483c01e8eb688cb11d47be43319faa3df47698f1f08ea213201ec0011df200f43858709039203d4144929d1fa107567ca80011df2024c9c88e78806307547db83310062119471e80011df2203c7be41d58aaa3f542328e3d0a523e940008ef900663df40ea8f1e8aab0cc46c24529866214a46c28fd48a533ce42b6833100620004190832f0ac60adc6ce82c71e3d00c679c80311b0a3f5437486ef1fa2158c7d240319e72000438583210e120cbc7db80310de61bac7d28fd10db617cc2b3855a86630b0479c80011df2119471e803306520cbc78f82e105be3df483387b50f76483c967925906623f447d28555094e0724912858d1f6d119679c84650a5215b42ae870b06520cbc17082df0b9221c22b1c0010e160c84384832f0ac515b60008ef90e161c2414482932a1a3f422aec52908ca0004190870b0e120cbc2ae85638b3a1d9ca86455d9b0a3f5479c800106420cbc7e882b71e3e1ba41638d9c8a533ce423285550a51156e9508481056915560008ef90e120a2414982911fa2420c75b45299f6e11947be85b700023be42c687090a524b7c7ad8041079e07243d7920f2426214c02a85d508e2117c32985db1f8514a67db8f7d1e720004190832f1fa20adc3798da108eb0f547ca44659e3e3e9479c84651da63df41e9887488cb3e9423287bb0ffa3df443583d387a63e52232cf7d0b8a419c7378707058208cc9328e9488470ca419786bf05c248fa1f6c453099e121a1f2c009045a08a404e9206878708247038377066a4a5c02c80730c0e0f0c114418380120ddc104827b075247d40c1831f29f600acad0824c87a30cac18e82b4878f2e441798b7e8787002433e807887370e6c1e19053082641121e1c417083244b21cdd16720ba105489e4399867a20a21cbc6c727e901de40d88068013002403b89408053144c70f8423036d00262a18009005206ca17cc0e706f647e2014c02907ca002436981ac836f0cf43044009872e0e6403b894105f226dc2a68839112206dc2aa800900520e6c4dd85b52782265a1cdc397073201dc4a082f9136e153441c8891036e0e6c48285b512c10e6e1cb839900ee2504004860312c10e6603b8869128106de0db8948872f0be40db8077128200a41cc8429027a14f40658397135e2a3c4be8a791d9e144c8d0883915822a221cbc077128210ec2aa8029027a03ac0658399085214a417c81b70ac629a4504919f1d9d0be60d0855482b70dc40ad42a385fa486a125c52d0b6908c6223821d86da42ba0fec37323b1078e2619438836f06dc37b41df8a5a11920eec1f324a906de00480290c4e1cd433b415b85fa4342081c53d0965030e34e81fc80731b1c709401f8716080200bc0eb0279002603b8941003e005c3f88869073200a409e80cb085214f407586d300721374004403994aa336c4d18a43149612f4a314017803e15d42b6815b0bde0e5c01c8017226245440ad801f0aea15fc06181f50602408436d83d114aa289c08140c38072005c1cb91310186000c2cc802922f2454487a806d036e20bc3da920f260a156c82b41b783ee030e0148039002e45e48a885bd072e44c40ad801f08ea43d4810823d07a200d450383c7018609440899056802f01dc2bd856d0c5e18cc0ad8671003e005c004803900b20f0c42584dd0a7a0e6a012c4ed0e45005e00b8025018e1ddc82d415b8af615b40ad83ed0c5d056e01c801f00520e5c8a89179226245c41e783ed0461030e52089e7002e0094061929b118500e601c81b70cc600e400f80290c0e056c0ee81df036e0dfc2b68017072e009453089f30aba086c00181e329ee0874537839f22664484872904300da08f406180fb05f1077639a867282b700e41f6815a8073181c03b802903ba19dc39a824b13fa00e44b6424b80ee077430380290cee1cd41258a65007225e2125c1dd0c0e00a433b87350c3225620eec01f03b906de00f83ed005245cc1cb81b7225d077e4f38a410c2a291a0dbc15b0c0e15b400b865914c2291c4f9839f043229bc00194f703c5007e2bd856d002e0e5c01283c9003e06dc317824b08020a8c00181df011a030c2f685ad0b0e44bc2c490548b5b00a482c821b0b59161e2c38017004a030c32a8a6113e6234c059904b1de240e22f6c029072e45448bc913122e23f9c87a42a3872e092c0db801f0052005c01282a30bda44bc8b9821913e628044f5863b0832277c82a813d01d6030a2f6c2a3036e15722d6c029072e44cc00b802513d626fc20c808d018641622aec2190cc627ca2add2cd02790a8e1cb857b0ada06dc317801f226216641259171005245e48a883c91de243d2125c1b7003e092c1cb83ff08ea000c2bd856d0c5e00a42ba8017004a17b404680c3129215748cb424b849612d400b80250186007c03b89410a9e20ec3c982a3118a22d472a88a8854715ec2b681b70c5e007c03b89410ab650d415180b312f10a8e15190568ab715ec2b681b70c5e007c01489f313d6) (ReplayFast.packedGroup 6 0x3eb205cce6507563ea2043c70b0e1216a43ba40618e0a0fbc1f88f8080631dec167400b8062141427d8e2b00160184018407b9d120f54742406d9e1a3c0c1ea8f0680c301241e04031801600d40188005000201b403d8087000643247738eeb1c1a3b8408680610ede00b48fb40878002021c34b81fb19fd021e7c28fa91c523da4086859307ae0e9a03dc0350e1a1c242d2862d0cda2ba2036c03500021c34384806d0b4a0eac31686530cda01ec0018e0d1dc2392c5988eee80f7085c7328e5f1bfa396c086877c80db00040288055021a01b47758fa91eda199c3be406d80aa00fc0278001043219947738ee100c247da02ac0011c1a08647164051838e3e22020c55f095900fe000803f00a23baa01fc219042e39a201ac00106660c8411383ab0101002e018800b1f0a3d2401a8001042a3b9c2cc80411e1a48f43d38f6907964b0201ac03100163d247c28005038a00c40058f49007e0014386870900f618cc0188f9900023b9c2cc804109e61c2428085a328923ec497784630fe61d640e48dd91bad002e01f800500021c34384800b00063d040208599006a3e2c043877b0ff2214c8f7920f0c6601540e485a308be3e3c6ec806d1bbd021e00080031e82010410a8789241e214c3bd87f8806b3d04384866d006a388404382150ad1021e33680010006010438487890f4e01fc3f382330f863c1a01ac09300020ccc19087092779002e01f800500020ccc1908709010e00d4005866d277a024e32d888100864de2005c3e1001606d4021811701223c540378ea51d21002e04985b307c2162c333800101723bcc03d8ee304de1bc400587ed1dad02e6000870b0e12168c35a86b708be0abc8ee8e9a812716cc1f086670e1a1c2404982fb10a6483c22482150c66168c05c93331f3502e62c58041024900d6002803f010e0f842c5866700021c3419983210e1202e411386330ad2168c33680f5006a06d42d987f908f6214c72581259ce2483c09281c8836b000477780931cd903d607a8e3081730014018803f0172021a07ac0011c1a01042c5870d0e121fe442991ef241e015422481c9042a18cc2d180f51c6904968f780550e1203d603680f481730f8433380010a0a13ec0fd80b91c22043469b8ae10cda120a05cc3e10b16199c0008333065234dc336824f1a2208f47778e3100820f12043c0011dba163433380871e9e3bfc05c8f3c810f19b4043870900fd021e77f80011dba16341198f3d0ef6021a01fc031000a00041998321045200fc7a08edd1e923d343338593043206d46b88cff082e395c09281fa836b3d2403d85f4824b4b3477f8b271d0100fe0188001024a00fc2d781d506620e94001877b03690e9600483310cc60004386870b08260f846e881b5147e19d477985830b963bd43728dd286630004199832104523b9c7c28219082635c41e58f6883ab00240008333064208a4386870b0b62160c0ea8ee71f0a086420989e883ab16e43bd8f07082628fa01fc031024a000419983210452075401f85b90ef63c1c2098d7104323b5a0eac00500020ccc190822900623b9c7c28219082635c40e2c3df00f63e6201fc77b0cc6164400081b50006104c00087090baa4df4429803f23de3a6c1d282af08be18c20dac6630b22010410c9336824b00043848f891dd63ea433380410b320f8409281b522ea214c8f7920f00aa072422f82890c6104967d48fbd024a06d62dc8f10824b0004775859900821c248ba885323de483c0368055039203d63518dde80a3086c7254031800a1c24574866f006100f602885f080630e2c39e4005807a3df407a83d300623df40028fb7007a07540028fb71efa00f4306859f09f614049348fd5036a3b4c259849d1aad03d601e80051f6e3df401884fb0a0203d42e48d85029a0b6c25581c5024903d601e8f7d09f6140407a84a90966071430681b5a51606d20e2cf7d007a00141988fb681eb03d47ea4125838a183207ac125007a3df478f83b91aa61b2483387b5241e03d41e9c3d31f4903d601e8f7d0c1a000407a8ef8877300147db8f7d066300c40eac1f5036b38f41eb8f94824b00f40028fb71efa00c40008ef909263c7c0a68fd5092e1b440928fa520ce07d43da8e8f241e03d697284db1fa203d475b414d8e16172436c4125800a3edc7be803d092e3e947ca8ae90796171c0e28f5a807b3c7c0048f7d000a3edc01e870d0e1604947e585c7029a160c52884930e161b645188a48829b000477c859f0b363d6c0a68fc2812f093c04b4125a4b63df201ecf7d007a3f2c09287ff0f664d7c78f403d801200147db8f7d0062000477c870d0e161c242e3803d138e34ec96485831fa216142cf8f5b00da1fdc092c8651e3d01b602091ef241e015435281c8807b000477c81f51e3e38f443280330ffe1dc40928f4a800b3c7c7be80051f9600f47d283d900023be42c68ef0800b3df401e8fa51e3e0f640008ef90b1a01b40da8fd51f4e00142e041b587b2172c42e403d9efa11d401e8f1f00023be42c68f7d10ba172c7e580b91f2900f67be803d1c7a0f740008ef900663f542db858d0b9e0e440da87091e3e3cb495282fb0f6e0cc432982c103aa419c75e8fc30f6a1ecc36386c3241e15946f1860f0f110cc67be83dd00023be401985b70b1a0cc423286cb07723ca4921923c88cb3af43638dbc8773)) (q (ReplayFast.packedGroup 6 0xa8418f833481570dcc104949a810315cc1d787d30996400a010c34d065e1c243858001056e008404085a30d6a0d341978001056a0dcc1998021056e02042d181310d260e34002870d0e161c242408485049e0fc439d81a50156039407889b327262a62072c9632726262a055c0350b8e0ff2010c3eb069a0cbc00082b502620adc349870d06661c2c3848373071a104c0d2855f0e72539c01086b5090a02ac01f83ef18f225ac5618c7b18ea00d421f839b01ca3caa1f7c0f11b062bdc6698d7b1b5a1e4441840218e1a0cbc1a68001056e1c241b9838d08261ce4a7382b502621a4c3598021007e0fba209c3eb018a0d343848373071a1cec1a6832f00020ad409882b70e161c24209804502861ad497385a30402108a209c34d065e000415a8131056e1c2c384841302821ad497385a3007e07e420b441386e60d341c683eb0666118c0d584650cda00fc209446584a6538c0764463869a0cbc00082b5056e1acc0a34423807e105e6828d071a064fcc62e441380021c2c0a6866f03f226f2055c0ab04990fc619980810cda093a1f5c373069a0e340d383ea87df2d040788bac87d7141427d870927f21cea010d5bb29f600821f1c15905de1b2c1b391b087bf12e4a5043d98a3a02c420243d78c6e034a1ead53b1cc21f7a1e9d359027a054431b92b6879714ac17d43c5a7ae1e640db43c18a5e40921dcc52d0a1a1d6c73543a78c0e51521d2c33d0fa206da111c48b1dda121a02fc7932346513c8de8712806700cc02f8c652579087e10f8223066902762e4868d0069002604e804b00110cc62e591f10bf6014217dc50d0a950b8e44a889b0f261e8c0ca82e1a89e385c6bc42cf8a6e186a163c52f1eaa152208dc04f1ede0ef42d487268013002408d427f801209fa051c00901450b160048f82855f0024a3e42978012317a137c0092b05079600494ac83c30024a6d41d580123b920e4c00928ed071e00490cc81db002407641c5801241820dac00909ed062e004867c829f002430f414d80121912095c009288903d6004943c810f0024a1d407b80124fb2036c00924e10186004922a80a300240a740358012160a015c009005500c61a688608017011c0f04005800a03d400580310b9e00040fc87850d2d001607a80350062173c005800500020ccc19481f9049a0184028806d047601ea028c6bf001600d425a800500020c84384832f1a36346468b808700a20adc685869f0255021e00580310e12346468d86bf01ea00d425a8005010e1bcc095c1250abe3452092c5110a5a3f6c2a5830d1f0d021e79183e11e5501861998329049a00042e781f9096a1c2419782e100c2021c092855f0256345468d8d191a2e34342889438825708ec74083e11d1104961998329049a00042e781f9096a1c2477d8f1b1cfa1bb42af8d171abe35846ac836d02550186197832905c20ccc12680010b9e07e419082b700c2345c6908d29024a3bec76b82931e310496000832f06420adc11d81251cfd04ae11f851110b5049600082c71dea3f3474982930476342a07ac0310b9e002c00081f9170902e6288852d03c902ae0259348812704540cc946080c3018437986ed1f99018679a86e51e6d01560d5803d833212ca01ac031006a018401e4051a3560ad494f403d801600c42e78001262200d600580010062173c0fc803500e2025402485f5170900d6005803106520cbc16f80010b9e07e427d8501007a0bd425680351ac234a46a986d11f460fac7c8403d89f6140436040359a7a0ca419782df1a4613ec28084ad1d1a34ca018c03100160014000870d06661c2c1908709006a02e4a86803d1f8a19c4114809300aa014403e86df0156000c79582931f1d02ae05580f507c63c8c1498f5281eb1c2469c8d3b19fe1a7c10c8fbc8157000476e8eeb07c6175a028c00106660c841148d1d19f601441eb8f6d04323b82049c0092b8651ca02ac0011c2a383402a80ab1c6900f6384870b000a002c05c950d00020ccc19084f30a02024c2cf859b090e08a401e85e50e7a1cec0d38149018a01f401f8b9881270024000870d0e16024a05cc00900021c343858321065e4b9c049c0930b0602e40fb85f08173177c01e40938aee3f8a03ec00100fa3b6477982951d3501f69268293052e3a8201ac031000a002c04980b906421c2c19484f30e120cbc28080f505c21afc0a6816d15d22b94440859f25ce00d4065807d024a4e6c608412599da3154672954319d503d6199850509f60ca438480f50e7619bc1279265085d03d66c280710e1a1c2c27d87090a0203d400984a902ed03d60048071012a02440d381a30e7a05c42ef85e52b6502e6000832109e60cbc280855f0ac6137c15b8e63091e011431a4093800a002c27d8329065e1404049931705be3614259409389f6140404984ab0299024e19983210002002c0498227110201bc08a8091008a012428084f3091200041978321056a0ca4171870900fa03d464b80b921423b5a05cc0b9058a0b2478d40f59b3232346b58db31b6a062c6dd40b99d8e3a5c0f58ebe812f19c43164035aa1a398c2434031801600040fc80351e9200c404b8f68806b00047978321065e02e4095803481730004773829305223ec48d58eac80630e74018403580023b9c01a8cfb0432085c05c40979e5e0ccc1948f0d08463ed442e85cb012e) (q (ReplayFast.packedGroup 6 0x1e419682ff0552019c3038059239a00fc24b82b280f300fc17a832103d606b429b83ef0e120bac2bb801d004e160438e855f075e01e417f81710db612b428191cd05670df4472833d07021f7c8d0889112ba23ac05fcecf29de503203cc2f507de00fc19081eb035a0ebc2af871d0a6e148c384869305d615bc0df801d0b0206f423d86bb060a0e0422987e30eba0b3c0fd80bf00f247341598508859f173c37d86bf059d0cee3c88e54865b15bc2c081e90d750bd601f891908e2119417a88f883d70fe419681eb1142068c49e41eb83d61c24196817f06b20d548e6835b038206f415e813106420bfc4a683ef05d6108c19d83810fc21e4c2a888e486b30c8401f830507de11ec4a68543065a0c84175803f036611941ac84b9077603a43a644b98a2625ac12c896e87772b0449a4359908a1d8c1c0835f120107ae2a1832d02fe0c8401f83bb060a0d641bc91cd0e7e07ac47c43bb865a00fc2a181b308ca0fbc19082eb05fe0eec8ff83810fc2468c25c896b130a4fec4bb44b991f20e043f0879309720b9c4aa44b98a26271217dc4c305f5125e1b0835d13350cb61f7832105d623e44758361065907a626781e8890b14442a542b385b20aca241d44f090304c46644465837e0dec232447b86720cec4f044758a5a1cba238c3f91141108e4f1896b13fe0d7419e86c907020e943ef84e12a0d104e399931e87f30fbc13288f887df00fc48c4387882624b2190c3212b8654f401f891f011a17a41504321807e24644a688f92b86005400e83c901220454190891106ba0bc4196c8e51ca2249a190c1bf1c0e0bd612c890085430a841f788b104ce233a150c8bd147609a44f24217865a244204bc52f0692027a01fc95d012e00fc18188f0807f06f401f8319012e070415a8131056e1a4c10b837506b60a84475853505ea2a44078897e85eb1b2439688952346255447c88e5069246ba150c097037a00fc18c81c1056a0adc00a80270d62051a10bc03f06e22442102c8910faa08e43974097807e0dd4475895d007e081401f8371042e24441ad89090e0605f404b42178a6a00fc1ad88950f3e0654065835b0e5e0e140f3420586e624020f3c23f047a41aa04bc277040a23e203ec4d5263d00fe0f3803f012e01f40f5c015037a008c77c8217018e39e203ec027002a05142b785810e121adc1c5807d1211025e01f856f0b02079c38486b70afa0a847e880970e7218b44f88fbd0cca3e3a04bc03f0ade16040f387090d6e0a844de89f513f627fc7e8800513c227bc39d85110a5a17a43f4953d11060c04448931513c500fe17a81e706421c242be856f038206f40f583032b860e3415b82b5012e1a4c09880bf007e27ec078896a83d7079c190870907f2079c17e81eb13a50bd60f383210e120e1c1fc82fd05e90fe64eb81c1037a0adc15a8693026203c44b34387860654f217ac9d313b60c8438485770b0207040de86db13861b240f58fb5056e0ad465c848105e907ae4e185810aee1b6c4ed86c907163f520f3c015037e00740e0802303d60d440f3833483d707ac1fc81bf003a07041c3842283d70fe423881eb069a27ec2b785810d6e0a841a689e112d606f41c480f1223e436c09890a283d70fe40f58471837e00740e08423866a02fc03c41eb87120fe40f580bf037a086c2a940bf802a008c08b80be87f30fe421181eb0ade06fc2c081c1066a0e3447883030d6e06f477b8fcf04320a82211c38b2b8623c213fc423142a1a7451041eb80b247340f5827e88cb039c12644238d3e1a94538427f87f223c41a6856f0b020e2435b88e512aa108c13f893c8847069c450427f837a09fc458842328f6085c86d427f811a068448f894d04fe23ac263852f0e210fe60de83f911e107ae02c91cd11e207ac0de83f9870e07da0f5c0fb002a007404781eb070e54f20f5c34d037a07ac0858003042e23e20f5c1f5002a008c07d80bf0afa15bc00e8027037a02440a283c90bd20fec1fc862d208e40d481e905d03d640c2231c1bf03820d3c8dd8c910669108e46a88d90d3e22ea20bc37506a24732209c909027623921f8c01d004e07040b994c502ed0fbe132826b13e10fae0e090be87bb0c54a8f43bb86ba0d7c50143af86c20d8c4dc439b8a624fd418a889483d314840f4432d92120bb448c42a193ea278434f89fa84ff2534484869f12a909b6176956c831707340fb41839fae33447f781072059039605980b118fd02ae5918af315ea184457b402181ca13f4283831f0f0208cc1bf821501ca0c7c010837304120d34196824f071a02ac15c82b503960eec0c5949d037a060c944826d29920e6c944863709fa140c0bf827f054234b46ab86cb1ac10e6e27e85030952157c6cf42a1a51205fc1508cb70d923302136c0591c6e3ecc7bb83dd0b6e11c4331885504d90a8631b84fd0a064adc8e9815109660e6c72482a11a550e6e6aa82a18d52078213fcc6d1896318495b945f02a212cc63340e581ca02ac1b9834d071a09fc150822526390a861b980e50412466c026832f0226093213fc373004246dc1a691cd04120a848cd81d904fd0cbe93c824c854302ac07282250576168c1508373004246dc31585fb23150a861b98209069a3eec01091cd1db6053412740e5869a0824113837300424d2c2d38fbb239a07840fe40ab841200841a683730156) (ReplayFast.packedGroup 6 0x79498c445788ae07221cdd1a111220e6a2adc4fd0aab47b41f841df8a36077a271c393072a1f12270c4e309c21b1c24f455385e20bbc5e5452997b20bb45ff41478a461c9a025c04b2652051a282c363067e32ec28883810dde1bd49b48b148a07153c2a6852d0a5e33dc2618cf089fb143c0ef44fb8716008227bc59b0bdd13ce13d95aa8867111ca1740098bf610ca002c00500110cc6002833087cb00141f240a3800a028a11ac00504690a5e002829684df001413741e5800a07920f0c00503c1075600281d4839300140e441c7800a071a076c00501d9053e002814e829b00140a644db800a22fa095c005025503d600280f4810f0014043407b800a01ea265c005109d0186002806080a300140284035800a00d2015c005005512e63448722895b2f7c5cd82591765129e303924880cf03a40d9400591e2019c10a800487d3507c4b8917707d2408a24bc61105cd120e1bf959e8903148426a856088f718dc9ef44179122468429a8417032511c69b48c4c88cb0544a634463a4aa1e641cc4417a7ca38ea1fcc453099e12b21f6c37b042d03560e786488137018c04d80d487d71c642ed43e18502504a1eec11d0f0d004e27794471b4a21cc255400f8026003c0bb43c3823a0b240af43bb86c614b4aa643b786ee493a1cbc2f300450e1e09d83a4843f000410f43218a5a0e5a157c17f275d0a9e1f387d283830f8432b407d8a4201f204ec1c101390a8e1a787c885270dc415142918a420fb20cec3250339002e2d0800a84ff000477c427d9ed64ff211cd5a5076d08d60ea82ae837f166cab24015802a54020dec59b04f906d600082a6833b0ccc0da417388a605162688cfc81f34efc9108c4c8047232c2a5400591f215f42bb81bf038206f40028023069e46ec113860700b205140ce8627042e19441c1838502e608d408980f8846b079c842823b21fd05ce1a781bf037a089c45b81172b8627020a2c955037e06f41a78227015246ec3038ccd11c9008e00288f9037e06f40a291bb0456466c19b83571232242405488e5064205cc12f835f0472008c4aa817b015206f43808d790f221e6c4478825051a0a4c3ea8235046e044c832423991ca236428f840505e623520b9c8e51422147c6bc879b111e1fa45064145800a23e448c814502e5085e384956282e724041308944828b2404313895506be239419e817b0c0e06f43808e8305ce220c44682eb0ec20e1ca27890905160a443ea8235047242cc33690b0807f08f411f9068800b001447c81bf037a00fc48c834f078a00ea01fc00511f2246400a81bf037a0d3c01d9279044d001647c8005037a05141ab8815007d0516002837f064206ca013d2110fc1001647281bd067a0014013836105ea515c3f0831512aa06fc0de8357044e02a41508a66804f11940df81c1037a009c38483572376089c4d286070152147402c95a70809009e19e81bd037e11944d983dd133600761bb957e800b23c4175846506fe15bc00a801d004e0704a9e95c3011a00141dd8217028a0f0c1f5929706ae09fc9508173094e398c24643bb85d607041a983c307750f1608982268047005400e802700461014150851314b90bd617a94568737390476742418d920902150c51d080906be1ab8814833b0a8407d870907f20d5c0ce91cd08c606ba0cec3f906ae06f41ad819d07360e0c1b993b10789067620b837b08e2067451d825f141511c61fc83570c4e46ea0cec26b04c6281207cc01d0046067407c442380ae321220bc2a127950fc61a188cc87df134c25743c5928a257448093f111d50a8615093d907f10a8607d803faa1206fc0de803f05420d5c113403f837e06f41a88227007d0e6e0bf8709082d0d6619e851d030d09fe13f88e486430e6c1ac832087772534178891086430c84478435992aa0d64472856f002a009c2c083c512aa0e6c1c388e487370d64472856f002a009c2c0839b0d6e0514664827f84fe25521cdc8e506b20bac19e839b12aa23ac4a6836128ae446403c87e1125a1a4c1dd439b91ca0bac4aa81a31142099447c8353073625721efc69309010f1635b8145199209fa1ddc79309050e1e1a983ba84ff09fc1c380f0877707040de82b7075f133415a439b86c60cf40e081bd0a3e01e47e383a486b323941ac894d0b0215dc36c839b05d60fc4172439b92ba0d8c1cd83c514fd0e6e4ae83630b0215dc36c833d038206f428f839b00f20e94349869f0262286415e831906a655cc4f682650346231a1cdc36307890d66472833d038206f41ac8a99150228d454a83af06ba0e6403c87df0fc21a4c34f91a10f262894789944f137204c415e835313fe3bf40d188de86b30cf40e081bd06c60e6c0db87df0fc222443c991a306b24f5c53f8079289e35e48e486930262286415e835314b602dc4f6439b929a0bac0de82f1146628a44e186c707360c821d7ca3505e22a521acca7b1c5e28b2196c6bf02f10bd63ef80bfa342224405f42cf867e3d1c38942b3867e0bcc3fd87e8855347ac56041eb897a309a033c067129901e6a58838080cf07ac349832105d600fc2b7858100ce1adc17f891912aa244447291ff29625472033c3ef064201e417f8067126a24243f5895c80f3019c1f782f503d60c8401f8497060a1ac44758911126a24b40ac83de80cf0fbc17a870903d60c84175803f035a)))) (q (q (ReplayFast.packedGroup 6 0x2e4253885a8af74ea48f582fa8aef217c313948b0d52075411a85dd0ce512163ef883911060e0424286f515bd0b361b7870302fa468444882cd0fa914de1a6827b1c660e4a299c2370e9d146613d82ff25a5145e19f93150f3220a228ac8871cb113e628e836f0542389c941439580ee1a7c03191c901e2223408e81370ec2057c6bc92150f190e4e3cf88951c7653e435f815102b5019e033874c86231e4441c88831af24d742a6407780ee257a070c4b5062101de47380770a260e541c99443107622544a78ac124aa24dc48984f906de0db447680e11c46240a27cc8e700ee144c1ca83930e0605ec29691a9129e510c41d8ac1126e12d4271c895059113861a8826e897f114cab5449ba9fe079224cc51d016e0d84202443984ee0bbcac0441d8dce1c4a1c8c89105910e3e29f812b033d0c4627c825485931cbc39686370d7e161a154c6930f550a56268817881c305b4476407780ee24fa06dc0e101b600aa07fc51105521fa203bc95f11ce253c1648077052a069418888ed072205ec27080fe80ef01dc49b4311897e248207fc703072a0e441c985310d8e208203bc0771146069c1644077925203fc267892f087203fc25a80770a2a0e3c40e83110b5a1262188c987062226021c7c439071e0e4c404841d0162239a03bc515059203fc25a838f072a0e4c733802f0c0e1a4c03b4439852a248421c89288933146416480ff096a0e3c1ca846b0d2600bc4ab4311871e0e542bb40ff81fe0b26164891a81ff24a429b80ff0932239c24d81a70a3a0c4427188a2862314740bd81a7034a0e541c9831111c2236c46888ab0e06399c9ec85350c0e163445943118a3a06941c78395072602c420e880d10121e6c46683110a6626d429a8a9a8933069c0d280ff1252239c0bd851d0932145c1c783950726236c47088ab1cce1c0c29a8607234d145e28e838f072a0e4c058841d101a20243cd88cd062206942c188ec81ff069c4948537052a166428b851d114610e452287390ac2069429184391342293452994010a6a0dbc1a580fe8a2f145c4b945338a461582271c38f07261da224dc7370b02255a209d1a30f26513c1ef882487ab126c71d42c9859224a219dc51f0b5d0b261648533067614842be83d508262a321eac57d06760b24299829506c6138c2c88a45135a164c543857b14ee114c2cb94f7143a14dc19c83d48b2f1c64148909b1991164e2c8857d067614cc0f4884314ee28743f58a868b2315f419d85210592104a2c6c0b726d915ee25f857a8afb138c4af89570afa14d4476457d8a3623b43818395072605f43eb87c511361e7ca068ecf098b18dc980433b89c60cec4978295124213144a7433b925e253c2be895f0a6623b419d89568a2f10e445342c98592257a271c1a309c50b26164851709c7228c271858d11cd138e14a843912410b262c982c90a3a14544bd42c98b2614d40be83630e0612d41ca83930fb2138c2c887910fbe205c44a8e3b0b2e0e3c1ca898114e60d6472a81b72a4211ac09889f705d60b24511869306a64f9c5174597896a0e3c1ca892f11ce11ac37481b68b2712d42c945338a66165a2c9c4cf0b26253a03bc41b00ee11aa2cbc59711cd166621b843f1181165e47685b90b2d12661c783930931165e0d188a28a6724a447382950b0614cc3818a53086e0e447af45338a3a05f41ca83930fae1f6444d88030b2e50344af4517834623b214ac53311da068c2db82950a66145c45589b50a464c7c2cc85330e6609ac4d645178a2e228a29dc3b1287d145e29d85b70b7a148c2b087330a2d16f614a89568b7310fc2c645b78b3212d4269894f12be164e1b189370af70e541c885310d8e533c9eb4295852a135425a8599125e15f44a745178af6166214ac8a312be166428b88e7126e147c14a45178a6623b42cc837f0e1e145c0f4873d08a6239c4a7851f04ca16bc47d82f105e623cc489890b076605e42f481cb2545145e47385170b320d8c2998295129e16dc2c989368b6f0d8c13289a91322550c88c899905e209ac12f898f133a26b49a289948b271c3c2cc837f0b261cf41d9816d125e244c1789118876733f4990935908b2116c33783fd03aa0ecc0e3429586c609940bd833f0e020e541c985310fb21f143c887df11062254a278d790702097c389956927ae02a414a8a0f0c0e27dc9a58a228a2f147c28b897a8b5f0d8c19f83a507be01e22d6c51f071e0e54235869d129d166648d81a50a6623b22c9c53b0ac213bc6d28199095516361c7839326261474330453392be14cc494433b8a6a1c0c0be83950726239c4a3851d27b21f6419d88fa8a6714cc2c6853506de1c0c0be83950726239c28e87c5112a164a2cbc38f0726196432f841a8b27253c9eb89368b2305f41ca839309d61e940c9458d8a6a162e1b783d3019616260ca939b0f461afc44d94810b0f4e94a3345838a6a257a2c0c739034e239c4a388a32a3624a207fc17d072a0e4c27587a50f36065407f81888aff184474144998c2212622bec38f072a1a7428b88891bf515ee135894689c313844118c4c8aeb0cfc1b08c8e8a6712d426984d5126e253c497853302fa0e541c8857b093e207c2ba851911cd15ee363895e8aef1a7428b846a8aeb138c381895e8ae714fc9e4456f869a498a2b6c1cf0bca08022b1c6ab006903b6076819e8abb) (ReplayFast.packedGroup 6 0x4d640f1804300e202442f481f927460ff20f1c0a90bce379cac484f10d7214b40f1854d10761e4c6bc87528983060c260808b0b96150c401c72b03551306acf85cb0e6a379cac486970d7213043ffc36d01a61e0631b813c8bcf0ffc201804f0bce0ef2097c22b045a072c0e7832b00da1e0409745cb8a7a04f421593a5081a172a3a3c1ff0e8e07da3fec1ff03ee1684572448fa586123a3b3c53d0856103caa045cb8b961942060c1ef0ece08aa050c527018249dc0504107820e0f044cf8b788ff752dc67e47f9aa5a08b23fbc6ef20fd1fce1fe840300924d823f8cc2518822f5caa18b548ba7174c97547ed80de07fa3e9c1c10fa51f9e0e681f88c8b0d3c1ba931902ca0a1c32247e38e9a06aa3ebc19903551f4e6318d2f1a7a077c69d418183560e14a5941278302049a3e8c1ab070a0e3a3e1d11b04551ee60e590bb23851ede29f819f02d607fc0fc81cd01211ed61b681e701a5041e5dd8bb1178e0ee45e240fd81fa3fcc083902e8203409c080908081fb040407e8fea89832eec2608bb68f67180432847af96c208745b947abab361ca466283c11a351e3611685a7044d1e266218c4917ba164460f47878a5a2de23c2cb790a5a1e12280c5012ab20cd23c2cb7316ee2dac2c88b628f031164aac877da4ae00d23bdc447087a36523bbc447087a350a3bac5e52ac11dce1a28343192909b65f88c2b04da2d6a3b8c43b04391dbe1fe804908051da61a981cb05fe4c8ca51875a83b307642f18faa8ecf010c93d476580ae174c395475b86a63c5a2d4c5c9080508e61da85a9047110c680e9169225a10c4879475986c60d74674475783aa10a23a9c7530982131c65347539932130c64d47499b5e37cca908cac8d830d5c27784590e461b048f847478b4217aa1f6c20907d919d62f286748e87307c5ee83f116b51c463888b2e8e5714f41d9812b01de2b6a38ec0610e4d1c465668b112a862cea387caff1642087458e470783025332264c4c915650f9619583e4845f075c991822e8e0b24548b746fb8a5e28f237bc447087a3062294c5290ded1b3e22386ce8a5314a45f682f317911bde2948bde8deb0bb455446f38de62aca2a9cb39161a0ee459545298aa614a2379c4c315751bc6288850d16591bbe08280fd20b51bb60ea813c858b09ec36b82c4838350840e0890d2241029e0b5812b00da029a375cbf105da2f72373c443087a3752372c26b188503b61bd80ec8ae7114c29f8573096612d435f8fda8dc3097c1358bc08d37431c34d46df83aa177c33c46d388b21a4234dccfd096612d435f869a8d9712d49ac46c581b233f2361c3392aad1b0631486ba8d73311c2618c2a8d6f14f435c467d89a20b220f1cde718522fbc0f18c448ccb2c9421d8b328c8b01b419a4597844e08ac2cd90d68b2712d41c8454989ca16bc15483510a92161ea878b8a8a93161c2a182a90b5e211c29284e50d120d443308ab516a2164c2a485990b2e30d22a4c43d0cfa15242968df71be2371421c8da88b27164c6f54587a5da161c10495490b5e1394154854306a22ad436e86651086166426c86890c8a46222c3c5871569166618194ba89cb16bc1548737185a2ad42d782a90e6a16645a88ba50d6e111c6fa92ff09c91adea1786b58a5a30d22c3cb510b0e1ad22ccc5af0716166401082a90e6e2ad46168b51186a2f4c2ad8c148ccb2d4461a8665107219f44488de924aa36fa35ac5130d6a30d22cccab50b5e0aa439a85988d6b2ef410e8c2e8cfb20e441d88910f260fc433e8da88d4b0f449e682ba8d47072c8e1822b0e3242ea108c21100c11a662e381fe879f0f3c4094697a0a603f483d4689984230b233fc1d50c1b177433c45af97f20aa430681b327b216ba2b2c5d70ac919f66d392551b3516be2d78ab48ce714342878de48ccb13f460a415f82be0036955800c8c1b2ad43068bf88cc3144c2878c9e8cb718a431080348caf082ca054655a9720e62322cd251aa61b246ab4641867e0924a2b409b8b1e026a0efd48323da077a2e0c343031116b61b185ac8137026c9c145bd8b7a170231ac5110a9a47ac9fd462d8f26467230fc3490af502be05780b3016231da057cd75015e327a1e0c52f0eca0f02154c2a91865186e18181cb0061175632581fc85532ad415485d5182918361358c2e8beb2e941338c2e8bab17545b78265174a097c5de8c350a6a554c5f3851718610eb633f83ac8bab09945d2825f177a2d44a8d93c7185d0eb632083ad0ba917ce385921c8bdb072c8cd409b90c6175203bc07701350b8e03b82e285c301dc17045db80ee1a622ebc0770ead003603b800c8bab01dc41545c180ee20b22b2c0770ac916f603b8752855316f45fc82a9182a2d4461a81a516de474c3bc8ba48b7b2fe41548ab5177a2d4460a85bd29061e448d08faf186916662cc8bbc8b7b06945b745b986a63c2c0e5814324f5042e085902e8b6f459cad2912c85530aa40d58ab517f209ac617825f177a4f1c2d7c265174916b61af8d9685530aa4616459984c630ba154cc3518662ad45a8852d1862144415481df18290aa641c883b11221e4c8d19315289e1fa44128be702620aa45e945979aa650e469245939bd250e46df4591868a027a087c23f021d163613d8e328a6f0bf429b4587888e30ba2c1c7e1073116060e583148afb0c2c17244a78a22)) (q (ReplayFast.packedGroup 6 0x7c433e85e90ca1073e20184010b5607ea016c5d32b3e0d3c00c950f0a7a150c0e781f10d1a19ac2f281d5045611641898873288233f4ac4927b0d0a137c001802d08be425c85383dd23011a360e781f10b8e567c2e9834f0032543c10a84930a8624542f580030b0a0e142cd8313045221cc195941303563fd40c681c7005a48f43d3878b02bb425c853811d02b9073e2e9959f069e0064a87874b0a7a150c0fd81cf0e8619ec0ea838310e6087c34694408e87150c394d2fb0e4314f4437887328811bbe6258cb5196e10e465e467d841a46122e9c5d300321d9c0824657869e08b41158325039a029c0d545e786e217ca086c40108061344a4b4105aa6604340828ff28ba70064085c6ef02161fda252d1f10e421494a1b40198a8606aca8a8018877312941dc459f8e12167a16ac2d50ef9167e29293348adf2cfc5c38b8f2a362e4a278cc471786087461f44a58986565c1e08bba8773565c1e08bc287672cfc5c9937b1711029e98c8165071e103c05343858b36549a125c40307fe167c43d41818b924e920a2d3270bce13c200cd59f00321cd40c0401980321ddc0a283b32b3e129400c85430e761c2412583fb00de0e146cf818302221eb499084af1ce608aa125c1450766129400c806f2b3e0e14047801104961fca1d9c1452b3e0e14252853d003204f4863863707661cd4a38866d18d60ee425a856d263212ccacd86bf0a9620e444887ab0e5210f46a4456da1124d8c97543b98ba64d621d9c0190b961ddc1254183833215b20a2c1832b3e129400c85430ade1cd42118145087a351c68f8d131a923514a0a83450a5a0db4441857b112219f469f41458a86108c39a8145033205cc1d984b517262e545c483b916fd15be0c184a500321ddc97681990ade195c12583fe8caf0fd42cf887b264115be201824b896a092a0c1c4a50a7a10ac207959f03060e1400c834f0a8615bc39a842328e21004201804f096a13441c78145087a351c6a48d1f077234fa2b7d0c7264e14f439d85cb09a2195a252d59f03021cd448a84a48adb00441a78873280a01cc2b79469250a4f52252d59f0302006439a95a30497153c41c8891037f2e3c5be824b1729060600c8180828b566c63581450a9a20ec8d181bf282a34641e08cc2837f342c1e08cb483032e4c5ca8b3f03be2e1a0a2cd1707823302038c1cd289900662a181ab0a860064038959f070a46fc29f8199037e05140c0808b094906060378091039a010c115862503010516acf81bf0e6a00640cc807100de0e148df81450ad907262688526828b17a4045853f03920ecc22d84b509a212cc6f386bf243205142968fdb133e0c341b48d891b1e15ec6c841459bce307c21e81448adb02440e68043045619c40fc41bf80320664acf8071070a46fc1a781bf07c30f84252c1c905020b7a1f0c1cd0086089c19582de837f01c42a1959f237e006429f8199025e022c1c281c908b633f425984b509a20fec35f81f9193a072c0df82dd888e10f43678dc1287237ba0dfcc9d028b153c41d87930e863f6c4cf8369176504be0378091039a010c11581bf0fce475ca2040718a8606ac2a1959f237e00640388145033204bc26883b2858b2d6c6248bdd2392311a097c0190332567c29f91bf0a8601c40a2856d025e0606a2086d50dae08d2097c0192b3e46fc2a18071028a062c93c8735194656240cc853f1b3e0e141a780f30846510435f81ff0ce2177c0978131030214b42a68839107622443c9872d061a0da40c38b4683032d6c6248bdd236a311a0a2cd9f08a60e1400f853d030213443fd84a919fa0b74a0282170e75007e2298199028a066429f801f288101c603891bf100e150cacf91bf094a06ac0decd9f02da14fc1c2818b0392116c1f08cfd096605247e286d51dbe06f416244a58a8606acacf91bf003221cc247c53f03160e140e4845b03ee12cc0e581cf25fa05240ff9413232a02720c0c53d030201cc3f687fd1f7e1d1a0c0c7fd254d01c600c91bf2b3e0d3c2a184df00e215b40c0853d19fa13fc22c8756830301cc0cc94690ce207fa038c54309be00648df80710fae062c0d592790e761a8c0a483e1038d01c643984af003f07fc2e48746803300643a692ec8033567c2a18181003e150cacf91bf094a123c00c84d100e248ec9c881cd265a08aa0f1c1e31911006600c808b100500661c28753012200643e84753839a010c0d5822b0ce21eda247c4a5003e150c3a985cb0a7a367c292870908a614242688453101a10340e6804300920114247822a9027432c8d587268913012402284888ea7129400f959f237e1d4a407c07127911d4e1a787530b961344406475380861d4a406d23b09e11d4e0e6822b2aea1f0a252c01f237e12943a988078bd207fa3a9c4d10b951a966708cd7282a337a260cce7282a33da252d1bf0ffa04f20f1cc8b0fd23202083c1cb0d4902866f386bf2432041c21e8c1b183e50e44cf8d86803f078c2a184df014217a4acf801f0ece1302251c13d0eea0752050c5430fc613c426087670a86567c8df81e31b3e130425184a51f8a137c1a786570141007e923801e8caf369409e811b0f66171c20040a1831602822f3c53d1b4a04f486384b30dae1eca278c53d027a431c97e84b28983078c2a184df2b3e060c04586570fa1078e2a187e30982567c2e58735237e) (q (ReplayFast.packedGroup 6 0x1bc41c581f903962afc3188abb099205245859439211a3af48494045808a0f44a494043800a567c39a812700ae0e2c09787750ce2177c11a845926461d6c02180c919f9049e3798126825f1bcc1c581f90396049e3188abb099205245859098821b083438e40ef8a86137c38240a589da1222047d3d10c5901c62878770800300140008aa2804b0db457e40038c761daa000c53d0006567c1a780012a1e00142a18c6929760094229887302e62c7c0388525162647c4391870f0c0e188403080590b3e12cc9e480a5084a172423e81c103de55040474071800a150cacf800118d2000c1a7950f163e03bc589872922fe196432e917d277245da012c5432b3e0004002801f0006052426480710d8214f41a7950f10e612cc97e9417004903be58b8b3728722cca001d59f069e00042a194bb0706567c0008003069e14f4a8780ef08a6134425492fd027903beacf8543000206ac1a78d9f0006007ca5d950f000a052426480710e1204f429e819f02ca05ac1a792fb0c8a55740e6808b24ae450432840718c622aec02ecb0b213900ce38694e0803f0d3c2cc40038a860004acf834f2976150c019959f070606ac2a1891503de000c0fa959f0606001458f8001042a1d9c00f80a708be01240fd40338a86367c019853d027a369486386990f6500ce2a181ab0a86001448a8b1f2b3e0c0c000801f070631a41a7870f006601743fa804f075649ea02ec9150dc500ceacf80010a860d3c32b80a7039a089c106803309c2450409e40338b2e1f0c2d283e8803f137c0a480328003000497640118fea39341144001ab3e0d3c1ba8001060205b41f0959f00020c040088543003e06f2000c0112b3e0dd429f817f000a0d3c2a191bf033231a402e927900e201bc04883c901de08b4113878d23861404000821f021a1c7c28480a5005605cc25981270de6132435f812f0cca053c4cf943915f9053e59b843b165104be8439091211e48b4845410d8c5615e42fe82870e0e05cc29340ef80de0244195806d02e6116ca098cfd02920fec90c40718a86567c00891bf0332007c247405d8316022c0974011ab3e150c008853f0e9a0e2c02e87d106ea067c0b2817f069e1cec10b80a7081e09542cf92fb0096041c143405d869e01c40c54011ab3e0dd429f819f02d605941c5801100d900ce2649094802307340fb804304561f9c008813c800b00142e980f725d9006e25a885a800b150c00281aa803319e433b859b01de5102002c10d0ba6066402e80192b3e0d3c29f874b000a00cc05085bf029e01bc9ca87ad092208ac00d8678829f04342e9959f003200143a5805d033200cc0508375069e1d2c33c86770bba053c7dd82212a9502861a78375071a51bc33c86770b36177407780a1029d00ce00c810d013200ca086c05d0032567c1a78375071a001408681f50cf1043600c805d000a534400c80338ba606640c6821509265624019401b8bba0fec0a7801b2acd03ce1c285ea81df1b5436b82d480bb0064acf834f06ea0e3429f85d3033203cc077805d2a820064002810d0f5a02641e4946702e64c8427f8c9d096a0fec25986bf0222111c21e877b133e37ba088d17f20b64e5c8bb410d83ea07bc37b808fa2fe429c82d917721f2000c9d385b3047a4a3203fc1d7053a0aaca0981c680bb174c0cc818d0032085424986f7006752bc853902324f20c4c026804f00ba000c89c815d271a112200dc6db29a63e32008c5fb0b8e1af2002c74b0ba6109400c959f069e150c00d8005013201bc1e48111011e1eb40088045009219f4115822706ea4bcc19587d707fa05cc25a803305d21b5436b814f0ca100ce1a78c9d0a7a150ca3782bd0066191c313814f0a4e1a1a019d2fb05ba21bc016d0f922aa429c4269182800b006c3a585d30032567c1a78543000a00cc01694ba8067109429e80330c8e030433d862700fd03061b892f30bc626c40ea81830daa028614182e880ff100c268807e80670dc41a79291252604341958333041a060c6c68650805b006400d8005060e00b42bb801b000a00642e984250e9600b4323853d0a8621cc0b9807f25e6178c4d8803303a901fe33d814f0e1600ce22c85270a1100b600c929104964a4c20084b509a20ef40278c9d05ba52ba002c0192b3e0d3c2a194bb0ba6006c3a5853d0032567c2a1802d0c8e0014160807f029e00ca03fc3710e161b540c194408067085433d85ef0b0a16845718003204643e48aa85c50065001601685d3003600642a180050c4e174c00d874b0a7a109401686470a860064002814f0e16116428495890cd6073c43993c908ee1f4a002c3070c8e14f433d85ef259215ac1c285a1276a21bc0029440805b174c00d874b0a7a567c2a192fb0e4200b4384807f136100b61c1834f0306510436b82d9041a194200dc74b0ba6109429e80192b3e0d3c2a1950f005a01bc1ee80c10c8e17a433d8627029e1c2c22c85090392006c0b887fb0b5605cc25984b503de02820e4c53d0392004a2d5d22f250a089a060c34f29760d3ca8792fb10de109429e8303018201fc2cf86c100a903061a780c087bb174c016806f2b3e0d3c00c950f042a150ca30809106ea0734024838d03ea073c22f9589000607ee89c91772af24552016d59f069e00642a1802d2975073e439872109be116467e402dab3e0d3c01681cf0b8e) (ReplayFast.packedGroup 6 0x13c08c415d9892311c55f80e90e9a2d6c5f885710b05006e00c843d086a049400d8aaf181a3044074874d1696118c5f0412f8f32495200dc12f0a1e006421e812504da14b400d8bc3154e03a43a6813d16862ecc31b833d05e24c3a00dc01b00024d0a00dc0e90e9a369409e86370c86191c00d82dd060a14a40ae906e84db2f1c55f80e90e9a369409e81830c86191c1ab8627052e1c9c5ee869300c209b2097c019087610f455c80e90e9a2fac5e08c3f024a04bc3ef889124aa310a199c2eb261d008e289833d0045038629788950f3e20ec71d940d29f23b3c2a586bf0c6e054406580e0824b2fd400c8125086a2fca189c36f066504960928dcb00322fd46008b49087a2ab45ff8571112a0c4c0748c030e9a49545ef4125824a2fd21d0c36d060d0e3e29e94ca824b006421a8bf30a1e0494189438582f2191c36b85a924ca04f2155d463184e032c0a882aa866714f48d08891032a064c0658151027a431c31b940709650c4e5da8b6718060db4a128cb3060f518c174c4c510b504960928bf485bb0d540438722824b006416e8435087a049200dc36d003504962878bb518062ab45f9836d01d21d346d2813d16922f7c31b801b10ae2e7472a8791112249545ff401b8036049216ec2d90031072661381c928c50b665fa843b17f90b565ad8e55175d0aae29e813d218e0cc4259429d8c2255a214ac3a3074216f2141c39b1071092e289850f169908f65d4821d175d08a612c8ba083eb047403b41d986a60c5411e808e8393032c0a881448033006497a40a195da2c040e48b088033006405081d8829f097c9a140a18142053c0fa8229178908f60e58308845303a43a68bc7176614b428b8bc2844309645d641f5829e150c074873f03e907ee31a93fb0c32139c8a241f5a0fe058611d90f8829f053c00cc0a102c20064553416181d21d340b08bc703bb2d0c5e18bb30a261b246b1414f829e076600080a100324d0a0ebc2591751053e07480a1029e060c0eb851303b9053e074874d0142053c5ad8b57169a2d1c364850f1d71053e1ab835f0a26053c31381dd183e2fc462382f103b210142928fdd01521c9c182822b0d4e4444251934e83bb1e048dc414f8a26150c3a084f1029e0bc40ec8843060a44520ecc3990fbe1f94448880b24aa1ae42a741d784b22d02050cbb52b3e03a43a68bf51806143c1b680a0839f09745ce41c98a5a18d20e3c581107507065a18779178906f65a18bc50afe2f020ccd58b154d062e5cb8e551685060e12c8bae82e30984621416b84c230620aec23b21c1053e1308bea825f0e64093c26116a90496074872b28e21dba084c52d03b902866b1805d97be1b245ff401980ba000400c407f975649545cd405d8002562a021c2f1176500d672a8aec804b2af455f8aa51ff62ac200ccb9d04b62ed2000c0010a8654540d5400580b2042418f4001ab3e0004021801900ba00d42df884908a600145538abd0a22009425a8abf0d6e2a82012cabf004a02840a7405d8032010c0028abf00ba060c58f405d800a0004acf8043109200d400c8abf18d22b642a58839107622448d18127025e05741b7805d28c50066acf8001006a0dd400c85bf0a86007c29f804300fe13440b98873027a1fcc21586470cd6178c207856d1dd20ec41c7407f800a567c000834f006a0dd41c68019008621242df8c69163e2c4c2a7883b024a21cc03f816b004a15ca0b5cb3b062a2b32092cabf004a1ed46b18b050d922bf200cc0010a7e010c229801909a205cc0bc816d10e6004c09e82230c8e534a00cd59f000200d4002853f008631a41a78375071a05fc4248543024a05b455f8b1f0a5a152c41d91a302ba0db442d8637003104960028c69157e2c7c0224091847a43e2022cabb28722aaa01ac045024a010c229959f00020d3c29e8057012213440b98179101e4a9c336866f0c8e190c0ec946907fa00d46d284cb0daa480c2454091a8c202640e5830328e207e2047d1a3011d011609280432b3e000402b804509a20292022c3750132072c181804508ae05ac04840a588a6015c3b2872b0cde0292092c043000a049455f8c6902e2060ea128aa082e30014000959f163e010c4248125157e2b642a58839107622448d181270c6e04bc1b78c2728c6054406588911c761afca13415d960a2c1ca0a8afa825f2b54568941515ad0496021812f02da05ccacf8001008604bc1c5816d000a212455f8c69163e0b9435f899f024a2c14583869f15f50526268817310e651c43f9412f825e05240028abf004a31a442d8fdb0d7e010c22982950c6e150c29f813d033251020a4c001237e001425a8b1f0e56022c0c540c18d7e358a021c543008606aa050d46310b6017606581e680870014acf804318d201742df853f0de62afc012885b1fb618dc35f813d28ce21cc970402586d2009202ec5430356150c021959f0002001429f814909921bcc02e86270d82028426f80c102da12aa060c0050a86567c000804302921bcc264805d0c4e217c05084df0d8214fca0b84a881430d3c1ba838d1b3e54dc183816d0fc60284060867a80bb1c44318805d0aa5053e56a943915a504be0028aa280e714f49539467027a01cc9704043800a010c551412790b650341b68ace824b267c0928b068087567c00087350a86010c26f85e90792567c00284930de6))))) (q (q (q (ReplayFast.packedGroup 6 0x1465db84c71785006e00c800d0066143c00d8435087a2edc028800107d22bc4296854b10761e4c72a8ac680a330440d087350a1e14b41b6854b10b620ec31b87930cee189c0f380cb28c6332c72a8c548037014400c800d0066006c000809109122afa048c0330a86024426f8019001a1cd41a885250e461a9c8f8861d1022014400d80010e12143c4cf86bf0a7a51040d5817f06ea05940b69335050e103c9cc40918032003439a916e8037153c41d87930e6a0d442878543034245bc26f852510921c8c02a83f506d61bec065801a80ab143c1b6809110b501462a7883b100a0064006873500660d44287854300a2000423b80c51cee417c26f85250b3e0e9c8f84051978e153c41c81a108ba2d82006c0330a1e003425a808308a60e8c028805501df0db41968d6280a301445db4035834200d402acc1100a3131c2784035810612d4296854d107212fc3d7400d806a00cc00689150a9e20ec3c98001157e115c0c540358066003448a803508a60144296853d0a9e20ec3c980010a1e150c062845908820db44cf920910b61afc11f805520590146019800d122a153c41d87930002143c10e818a806b00cc00689150a9e20fc3af883b0f26150c000801909be03bc1c5910d006a0314220920920a5003601983a3001900f62878486801b003400c81a1007a143c2438b60807b003400c81a10a1e0874296854b10720e6c5b9400d978e310c0198051007a00640d083510926003211ecc931caa35ba006c0510a9e20f43ae883f0ebe20ec3c985250a1e30442788b7916b6256c2e8836b28c60b1c06880cf0322181c39394f70d262f7437c86ff0b82295c05a83c3026600320c8c5d1047e19a2028c4350876377201ecc430a9e20ec3c980330a86137c00c81a10a7a143c60884f116f22d6c5e38c2b0ba214bc1b59463184e1454a90823d073e032c0a88bdd0d8a08e4a20929323ae44ea01ad16f0a7a00d42db91670e3245ac2ca803d22d219748b2859b23ae4e2a01ed16722de18dc7398669229a43cc1e7916c806b198c32c916522d24a4c572403380320d440c88735006600d401e84b50a8a0144109c4b50d72162cacb40518a4a114c8f881790c3a0cc43068050807b00642878191006a00f4109852d0a9620e441d845d0f260a5c1b68404852f14b42a5883908ba224439a853d06a2216c164863709a204f4a3384ed232a19e4a6886771ec6141c2ee80f505ba179c3778b9084272f1c2878735091d00f639a853d06a2211c42f86270aee13bc2768da50d26129433d86370196173c2f485e326d608d41928685071a12cc175815128562de4296885b0a960db441e916319bd00d6019843d003206840008035096a084c37940358342000421e853d0a1e0a5c296854b10761e4c01a836d133e216c35f863700790a5e21e8abe8067064400c87350a1e3e4c14b82a5096a116c292845302e600cc1c284e088b7140c35c95970557117441c42a583220a5c00c84930e6a45bc152854f10761e4c41c850f055611741eb8405998e395462743d786da0f5c22d42ab8a9e20ec3c983510a1e0fd41558bc687eb335472a8c5a854b1cd403c88470c4e36948be867b02260fd43d8429780321cd429e850f0a86068400080c520b6039423b836d1ac6034c35f8637027a519c3eb92e08323064421282970a1e14b42a6883908ba064400084a30322000400c82a5096a084c202445d9122468429e845d29f2119471d44878a5a153441c91a10a7a117470994f908cb13fc23242a58a1e0a5c296854d10761e4c0c880010316143c14b836d133e034c35f8637054911065648e5515e90a9629e803d827a519c27f803c8427114c0bc81730a4a0d44384817f06ea05940b6859f0066103c109812b066a0ec42209571054a121a14bc19100022afc22b8bc6832300640d08191099210ec25584b5052e172a264c52d0342143c2a6883906261eba14bc0cb052e0db41b78cdc852f12d414b44ab887614b40d0850f0a9620e41898b728947143c296854d10761e4c251821d198e145462744a3999e395462b448f86a22de4155c36b0556518c0658da483230644245c43b1885064600c81a10a1e122c0b984d102a2172c065819116f1122e5e380190342143c35c8b7903930dac0e44035806a2b12244c25b175d11de23b80b1016631ba23bc4d7158903960728acd016e2be222dc09122fd11665818c872866359222bc25b04c635fa224c36d16c11106292853a885743dc11d907c8107020c60684c3180d0b2e1658316884b10ec21e8ab8880b10145dd84c31785101620284c3187e09745d54405984a09745d144018a2e306a1fdc2611771014e029881287d31b9c65543e18d9e19921eec6250ce90f2e25b83ca84830ce43b9412586c21d6203cc0010a91013e1b2824080530cf403c401b8d4e1ab437640198a8606b4027801b024a00646028c1b183e110c2638ab101d21d345a68be305e200a2114cc0508823062027c543009e06b20b5c16b1771013e092801b1772013c0008228809f307c02783bd8a262d321d1c43b086a302a14bcb73188614bc2c4426d86ba2faa00dc01b25e90576612815102e5006e2878019087a10d4092801b02ba14b413680e9009e1d346068c0f0a2e2f82136c001154a0964553404f86c614f4074813d08561a6c31b840f0256216c04484b507fe) (ReplayFast.packedGroup 6 0x24e25a836d0a5a024c62c80a18ae2138a049c52d086a015464d8091a84a084a02ac50f0ae20382009c52d0a1e152c41d85710342143c296854b1076468c41c889100264954a0a83a118a631440b785be80270c4c62c400b801a004c02a800b016601cc5e240838c6e1084203825480e7143c0fd400b80aa004c005800d007f00fc58340558026002c0008b9680270034005801300aa096c02a8001175a2d04a8d8ba880ab00d4028cabd007f1de454f403580022a92012c8092709004e0098bc70026002c000800d0a5a009401a8635178900d663781df1acd00960508b068027002c000800d0a1e00642a1853d006a00fc1ba802500a2015409486b902e6114c0b680c501ca416c3eb8013071651c40a480a52832088a02ac50f06da13f46b1883910761afc448805504b601fa028c53d0de62afc229836d018212a2012c03f0032002c0068024807f00d4005850f007e01441dc83c108a603bc5bc4051963e1bcc5509425157d00fe00580010a1e00fc1e0825b16bd00d600c800b001a12d401a80258a9e20ec3c98001004a014412d8ff080a3153c41d850f133e1afc02a825b00a101560b6815b04b6015463e855b1ad101568d18793290631eca0a8c7080a3143c02881df1ada50e46c0405198f6042463940258002009201ac4b50a9e20ec8d1800b000200342878051078200d41b680d30c6e12d4287800d001600042a7883b234601441e08035133e1afc0394051896a00fe0058001001a009201accf927f6335200dc7870a99002e01f80350016006c006801900a2068425a850f2b2e114c5b98b3d16ee15fc1a586111116223404f817910121d84273944f083604c41ce943f091a4a242764051806a002c006801903420c6a01fc0350016003400c81a10a861cec2df8784806b00d4287852f0a9a20ec8d1800b001a06f201ac0350a1e14bc2a6883923420dac37d80cb0326054436540358016143c0e4400b801a006401a800b007d00d600c800d0016143c01a8161096a14b41b6854d072220e201ac019001a00d40058160806b153c41c889100320034005850f0a5a0db41eb81650e5d002e0288bc7001612d4287852f0a9a20e444891a129f212c471d400b80a22f1c02880930a1e14bc2a68839112238ec35f91a129f2054476780cb06de014441d815b23461e4c28781e3178a0d2c6bc8035062a129c054800b02310146287852f0a9a20e48d0836b0df6064c06581510d960144048403f83422d8200dc0190036059c287801b0a5e153404188388037006400d803f03422d840498bc6807f00fc00c809100aa05860d08b7882432ddc9fd8b5e8123143c0b0401b8a9e20ec8d18793007e006400d865301f60034287837f092616fc048828503c605f42978e55178a3a0ca278d79104a1c0420881210f8902460d085bf0a9e20ec8d1850f03ba2ddc138809106da216c05c8637115d07762df854f1076468c16282830a9d00fe2878019007e04a4296854d1072020c0b3c1a102cd020e0948083096a12fa01fc03f003200340ee81e7050e068467142878a1e068466c810919bd0a162a7883b23460684352427199ee09c467c41e78032003400d803f03ce077414281a1069a153c41d879318b633e41fa838b011d0a162a7883b23460b12138c7e919cd079e0ee850f06da216c0b2c63702ca0a9402b416582ca06845bb41658a1e0db442d8637133e1afc2a7883b23464fec0d0838902ca02445af86930172129ca0e860703ce0f742ef8235050a1b4c1f2829683bb01445e3805101270dbc0ee40518a9e20ec8d1805107120e2c1628c4916b6468c9fd808f175d0146287836b05d21bea01fc0190a1e068401f84b500a204a4296836d1ac6153435f88390126059e5ba84c716d1024e8d094f902a212ba01fc2710a9e20ec3c980190342006c006803f0126059c1a682fd059205be287836d10b618dc003805682cf153c41d91a30342143c5bb93fb16be13040d08091069e267c1b686bf0716129c33887bd0ff102461a58090812709c42a7883b23460064006850f2b8a05443d482c50556153a01fc2710a9e20ec8d180190342006c006850f06020a1c1638b7727f62d7c1a784c1133e0db442d86bf05ca05bc0b3807b0f7a08b4338803f012607fa163c3010f2606841a682c705930fd462d808f19f10b1e287899f0d7e0a4a143c019001a09c428795c502a20a1c2a7883b23460b1400c827106d6153c41c8301082d0a1e180837128fd09c600c81a100320e2c143412184e21184340812108a21f02143c54f1076468c0068019178e0a1c2a7883906de105a143cc4f0d4a33841a6858c806b153c41d87930315006e2878019006a006416382c90a9e20ec8d181a1001a143c00d828702c30dac0b086fa8593006428780350032003416381a106360b24287801b06d6571437d8151019608fc8bf92fd071d0c6e2a7883b2346143c3d78c5b19f215fc67a42c98a9e20ec3c98839003200341b8950f060216fc18d834f03420b24297902b0f110b2625183f4858f00342a1873a854b045414bc03f08550a1e6618c4b0afe32fa0f3cb9116fe1fa45c941818d66050ca724165904a1c4c048c34518a100ce30886151759006e2a7883b234606f2006c019001a1cd401983510e12006c25a80830a4a47c439186070c3a188c35384e100b24cd40ea81810cf1)) (q (ReplayFast.packedGroup 6 0xa5c5f38beb121e2d1c5ef8611053a33344418b0f016a4684a7c8ecf02aa01da14bd45f17f20a1c617429596e62d9c5bc8b3d16ee18441b18779199a0b9c5af826101524a645b091e116b900ee01d8beb17e22d1c5ef8bef0c2215fc01ec779199a2c3c5cd80a9176647845c0403b807631046248c0116b213e413080a9016e2f145d6820923862e4a01dc03d18062d6c621803b0c222ebc666826101522f1c8f08b94807b03ec29a803d0c220a1c48b8b490afe0d2c666888323a202d48d094f91d9e054c03b403d8a362ff45aa833f0ef213e49148ba9015200f43039323171d0a161428b4717de2fa45e4954303d22f92142c28518022d6461d8bdb0a3a0bb40f483a5027630a2142c295050a07a41438bf71796550c5a44295986e2fec143c51b067e48a414e428597fa2d545eb87f105da0cea141cc0316b6310c62481250dd6125a138cc1d17ea307c5f18b6b0a6a1002136c5112ad1095629286b12a09091e1a8852528221c8c311861d0d4e19fc03042298f46226ca6e421385fe51fa0fdc2ff020d07c626c905e837b0c34466416d88160a52049c353041210b415740258c0e1da200dc1cb0f721fbc15d400b8d8e267a000c01b004a2fd4005800080e7099c5d0400b8036307c00d8c1b004a2fd45a6833d0016024c5f1400b80161734039400180022ac41328ba0825f0cfc1b1852d1976141424287e11122468c20e8b14812704bc4144073a5ea009600d8c1f003601cc60c852d012600045588ba1088e0092049c01b169a006c00581a116d60dbc07d852d00e6249411985130126180c2a686fb174220e441d834723421e4c0c3818929f200dc0fa409380362dac049822880e7006c0058073288e2daa039c01b183e14b4039816d1562110c60283131072306c296801b284a0bec6094167924a0b040858537179d042e8e48883234253e41ca8ece81270dbc04940738216000400d81670a5a01ca0b3c01b183d042e005801b0342307c5b58b4d06de144c37d94ef01a5020e31b825080e72e845588025a85e2d3200dc01b001606f401294470849009608581bd00e6059c059850f0106310c5ad8615285e009472a40838216002c00d81bd09d201cc0b380b301ee143c29684fd285e20ec5aa8b47100a1854041844482cf2ae455f852d0a2a2a7a085c01b001613a40de80010a1e2e6c5d783691ac61b245d540738016006c0de81f103f602cc03980f70002150c06281b302161cd438d816683f7143c55f852d0a9a20ec3c98e55153d07c62748001154a2ebc27e8839112201fa0dec01b0016039c3a681a1037a10ec0f3816d05b204dc621826d002e1e44296847a83cf039c0f1c37b249d06f600d800b06f6039c0d0874d02da493c28781e303ce06f42a6852d04ce310a0dec83b0f2606f409b41e796822e6c5d7817b067a0d7422287030a5a3ae431b854d04a620ec42282030ec61d3c16181b683c7300c5a48b9d17fa14b428a41dd96820e645cd403b8ef2099c6fc4025804a1e5a00dc03b16f214b400d800115422d7c21e942f1679006e01d8b79001605b400d803b16be00ec5b9852d0a2a2cf200dcb7916ea006c41c889124aa03bc5b241c984d22af20d7c1af168105ce5fe8c3f17d60e645aa416f975639545ab403b8a8600ec0d8803b02de14bc287800b02e6300c621843b1cb2437441d884501961e4c3b18267175e0edc1048bf10d862f745ad92830152470c5ca4173801605cc41c8891281a18dc00b41bd9caa06be1338b48826f2ea472a8b54807b3104ab48bfc807705bc01d8001084a00f46218abf04d22eba01dc52f026e310c72c883b0f260b540058137188610ec28780ef17e20d9c37d80cb007504de0b98839001620ec3c983731b5a082444891a11d9e53e407d8e3b0a1e08cc09b8e5516ae1b240bccb47273e2cfa09bce3b0d7e054447b807f1682056c5cc85c114ae04dc099807682e714bc287800b0a9612d407583d282df4bb40b6c0a50015059e287854d0c6a20eca288b5882cb0c0c3e441618c9653420aec37724c505262cd863282531244a7a401b8a1e04a400d852d087633d2094ce5916e503961a887c906e6082442f81af0c4e03949b581f10cf504268fa8f5d0c0e3d9c03d80e3049903be07583b681cb189c7ae40e18e6a16fa060c34b0a1e0c42052c0eb251d028617e8020812336b4a8b405586e608249e1403f887610f458140358596091a00cd48b0d52075433b40138f225482006c36d0e0655f2005c00b1772002c1de800b001a00045588c1f06da2e845a6852d284650cc2c98790801b002c5dc800b183e006400583bd03422dac0d08c1b074202442638c048017004c01a800b087a003401f8013006a002c21e800d00aa2cec3bc8acc80ab004c01a800b087a00341b680551579024e048830680ab14b41a493fb0c32220c2c980b8806b002c21e80350027004c5e38019001a002c00981a116c22f1428780e10ae22d0a009c013001610ec00680191882068421d8b73087614bc1b583a3187e2d542b8834b0f3e15ec0ae81928027002c0068019086a143c0098c49034201545bb8c0f012314b4048405587422dda009c013034201542a28b7902521ae45ad836b02e615c40a8946a80ab2de4287852f0a9620ec2b88b5a8027004c0d084b506da14b404984c300aa028459e4055886a01545a59425169d) (q (ReplayFast.packedGroup 6 0x7265da8b43178e2ec45dd851d070d016e0d1805b038609845b38b491796300c152817d06de14741a187030a6a16d43c888951136061c3d1828b0a6606520e1cbb505962f0a0cbc3570a4647c43108723010e065c17f80e2832f038c092c1cb27d607e408b85c90f7a470a071c1f516f903761ab852323e2181c02c87230b461c24104837707520edc25c821701ba038c08986bb050207a4113802b0d16093c0e683310af904460d183570a461c8c10a81110392049410182c482230d5c29191f10c421c8c2d18843010e065c11c94970eda0bdc9d1811b07920f4418485e12282044432f86672319065e1ab85230e4647c431080871086068c10a837d0c0e01640cb829f042e080c18382c504c22f7c5b38bff17ee300c364945f073e4e6c5fc81c317e50b165da8b6116862f0c5e38bb3067a0e6416687de855b2d845e18bc717662edc29a85d11da9065e1ab85230e4647c431080871086068c10a830700b6010c1308bdf16ce2ffc5fb8c030d92517c1cf939b17f2065c0e1c0cb09a6172a021cbb500862f0a092cbb5024a070a10ac3570a4647c439185a304120ab410a8e4d00fa525a10ac3050a520d5c29191f100b7441407d8215058a044c08b822500b50ab610483570a4647c431087230b46210c0439497055a082407d8215060e0c440898117044a016c9f5830c80b744548379001216e10dc02d8e3e8623470c162830d97062e441788b80860f44e432f86672292171c8a142c5a20a40fc20a9114855b082418482ad2386044c08b914104a10a6614c8bb50dc22a9a14cc26104c62ab20fac261170507260e4826117be2d9c5a48bff08720b4c5fb81e917f107261308bca83871a4c5da8b4317862ecc19e839905e21f8415087c70152089c0e182991762470c5be403b8392305c61d82c50076072461d8c17186e2d4ca8d8ab7187a548ca8d81f4858b2e9c151c77916a507d68e981f4839300ec0e482a3058a30645d08613034e2ac45cf8b4c858b00ec15181c9058a07241518569034e184406280b3199a17dc54f429591ee03ec11981a3052a2d7a174cbaf0ef22d6a059c2e9016602c45a042e9953e02dc55242a38392069c15182e905f706945b542e9956230645a68c1f23a651745dc42a3834e0a8c0e48ab916aa520c3c891a105d206945b942e99572310c8e98faf17810b960d28aa0854707240d382e5054607240d382e885db2f1c1318abe85d30ba41768b4328ba2a7a176d51b03e90ba61748b4304c62a7a174d51b157d0a8e0e481a705460b961bf81a5106a546c55042a384120dcc0e482e523a636b44419545054613ec5a242a383920dcc10482e51b5a220caa291d3034e0a8c54f8b45060615ba172c1a703922afca8d8b5a83eb14d4308834b0afe33348e88883111a02d447f91a10ec253e476781f5289d072662082e5175a069c0e442e585d2312462081a705ca307455e945d178a0dcc1048dad0f220e2c5ac802107e22f6a174c1a7157a30741748c41006615a421f917c85d3069c55e8c4105d230740d38abd189206945bb8b590a3a02c410482a306e636b43c885c117b60c0c5c942e984c62f12172c1a516ed0b6608e82e085970bcc5d842c98d3e0bcc01442c784ce09845cb42c597521de45aa428387b22d520d7c26b154900f61348aac807700ec01e8c03183e2d6c6218c490ef2546c5d78abf04c203bc5e3403d807600f40d78c01187609ac55e8267175a0a0c161c1a316ed0a0e1309553178906be0d782c305062fd2161c26b04ce2a941308aa72aa60edc07b8aa0835f06bc5fd8bf5169215fc3bc8883173a0a9415dc1a316cd0a964489281281e2ed20d7c1af182e099c5d082a50557068c5b542a584c2554c5dc41af867e0d8c3088f0504ce220c446888f04c21d843b1838105d60aac1528b3d035e554c5a142a58a3633340c380b505490aae15581a301ce0edc5d342ab83462efa152d1a101f60a74a9480ef16bd0a765b088ff052b53e40fa8ece807b00ec60c8bfd188230dc5aa83630ef22ea401e8ab92626097c1ec879117820baca9483b701ee2dca01ec03d050f068c5b9403d98822d543bc8ba917fa0cfc1b18535007a30bc1438bd704f60d4caa98bc1187e1b1c9eb939b112a08fc1998e32850f554c5e0828507361f7a142c363113a5034320879f207500f66208b550ef22ea45fe955317822c3c39e8c3f03d237ec612403b807600f460b8c1917ea068c138c26b156100f601d803d187a300c621826b03462afa01ec03d04e20a14141861106c609ac1338a9f15562a941308ccd05ce2a9c55180a923c21bd2138cbfd157231045aa8beb06c6097c13280b107b22f045d48ccd171e0bb410486070bda2f5a01ec03b007a068c61d403d807a00ec13881a316a509c613881a317d109c6143857f111e1d8c1388611199a02a43bc81b704c2068c5d38d2723c22efa138c271050f068c5fd42718d86068c5ea403d8076068c61b403b84e20a5401d803d18061b9455f403d807a3104142cc0104d62af201ec03d17d62aaca8d8b46807b00f41438283955a546c5a4403d97fa2ae45aa80b109f100ee14a80fb007a00ec141873d050900f614a82a5007a30cc14bc2ab189100f628d829717d62fc45a38bdf0c2200f414e4297852e30d45ad8c431e261e742bf42a5852a0a0c1528c330557517c5f742a58a36) (ReplayFast.packedGroup 6 0x2cf2025c3510e6e543c29c803d005e1a4c291804b01164c7c09e84d3254e527c037954b013b2aec5508aa915560b4c55a404b86a20e3419281cb2386210c02580308117022c04e80a384c62d8204ec09528ba2ec45d982ef055902561318bc281172aec5508aa9155e2aac29a85d10b85016e5518b7d28ba2d7201ec02f1cce168c39b83510a461c240d383730412001425c81e103f9004e01e8ba900262f0412d81a71571004e01e8c431832399c01785a30c5e17fc1b981370f2246840d28b7300263b3a01ec03d00b62e8412e8bb880b700f439b8e67005e168c31785fb034e031402d8bc704ba2eba02dc0b320c618ec02d8aa6807b069c01e8ab104d22e8201ec737034e0314059803d00b62a9201ec7090a460d4439b8e67005e168c31785fd034e181c29c83730af209a402c838d15464cec284812d2ab9004e065824c800f001c0098bfd18860d8c5d48c19187e2d5412c8e5104ca2f0417982f115722e3c5eb8beb034614645b94013802600f40e78bb48103068c59e403d858e004e0098b9d007a004c0d18b6717ea2e745a48e550f22468444880eb18060dbc29a94f90e5e1cb40a886370d7e095c02e405b887e416a009c0730026016a030c51d2505004e0d1801304ce2eac5a08baf16f601840ee95470a322e62030c33d0fbe1f848d087930a3a39541ac8189006e0a5202dc267035d004e1338b5e80131c8c8f885a3001218ba003c00700262e3a029d4f91d9e38ec08e80d10d92057a020c1a316e9005e0d18b788027001c00b80e2800f005c01d8007183230fc5fe8bc116aa1474621825f1572004c143833d06be01041c0954707360bac5eb879128361a8a020c5390a6a0d7c3ef91a111223b3ca7c872f27ea516406581510c6e1afc61780d90081004e5fe8bc104be2ae414383570a4647c43108bfd16aa30fc621825f15720cf41af839b0fbe05cc1c0954705d62f5c09282dc800f005c00383fb17e9001e00b803b0026014c60180071692147402d8b6703460a6202dcbb50c760d5ca2e940f256e2ab444a889b02a202343c987a31d9e032c0a2811917f202a4a2f81850b822f7c09881fb1795014e14c81a3000e014c046805b04c22d8202dc0fb00c20bac130805a80c306341b18261168614741d281b705421f7c05a91a10539016e9f581c280a709845e3401d878e0bc40294017803a00ec002801718322ff455c8c3f06ae310c1b182090e120a0c17982f117ae05745f54017803a005c1388bf4809b38ec3648be2803b068c02681a30412005c5fa8c1f169a2dac60d801d17c61b2432a404d98862dcc61f955317d655540b94017841200ec00980070a46155c2af8017035205fc1bd805b01ba022c04a820906ae178402680810e320ec4030408b81ba08240d4837b0116025643d9200811708240bf837b042e0d5c2f0804d0c42196c04e80df0be61a3c1ff84a90116514c076404d841219248e5804d065d016e0d4837b07fa016c3f940618c4218a410483570e12196c0e2845501be49ca02dc20906f60d5c06a80810762016c38c86050c9e18841bd817f0e12196c0e284550446388a02dc209065e472a00bc0130abe155c104803b000e0d5c29181a300b6025406e80a3292e03cc2f080170412018438c865b08aa03ac00e81190152089412681f706460d6c175869103de1b741e98b6705422cf2079c87b002d018610483570e4e472c030847302261804193824c81bb0d5c314859d0e4d028e1ab83ff012b045408b808d23964bcc128405b8076016c1fe408186ae525c08d878c80b708241ab87090ede100c08a8117011a021426d83b72396089c9e981f5049a1c649d183230572480c9fb80a280a705745c040499806097c55f400780b6001c14c401197fe097c55d40078abe016c07d80dd086e00442b38007017a045c92980810ba201242e380f2809344bc8b283e7203d001e2b3855f0aae0d5c29180070fea014c92983b50456012438c93db085245040714007886e03ec04a85c7000e03ce21882a722420f6c8024095886e02042e89165225e0f348a7408197fe09845e1401181ba157c1ab8523012a045c079808100220eac08693aa81e70d5c2f591ad0c52051a04ac19701e6025406e419786ae1fd4029822b0e32196c6d595a4812b020408a8095041a219a04ac357045a1884433405b812a016a06ac35701a902562af81a3032e03acaad80eb076e0d5c04a80a9022e07240fc85f10bd6035631480d483f30d5c1048011010107be60182a116b5025607583b706ae082400887092396089c18f878d02320fac2f58047049a0c8c0f781f527a60254a4682b883df03ac08c8209238607bc29481f917e62d2c6088b69067a0bd20fcc4370bb107d6185815d0611065e1ab82090022148c075955b06ae065c108872683932fcc5a58c1116d213e45f041978e323d4432d4111886e10fc55740dd97e609845db40138076004c14c805baa2a06a2009c3570a461c8c0d1811101ba065c02d81f505d6072400941f586ae148c39180e303ea0d5c29191f10c421c8c13782f72746080441b931e83eb50dc0e4c47d263d016e08880dd032e068c1ab85230e461a4c8f8805b05d6004c0f481c904c22d9c5ff8c03054a2fe443c86c70dfa14e425a856083932ed45e18bc717621fac5de4013839209845b38b491796300c152801317ed)))) (q (q (ReplayFast.packedGroup 6 0xd62029c51d06c60a8405a80ad036e0e943ef91a1112200f6a2c8052802f005c035833f0a360d846238b5b056600f2035d3d9189100f65ee835303960c543f0839907022fc4175827b075e3a7200cc00700320294a2381a8805b0d5439186af0d5205341284019803200b201dc25f156100b6ac3814f03310066016800d0032068c01d851b007a2e7447b8baf16be2eac58782b31bf64cac5d18b41009e2e9419d84130dd21a82027cb0f1bf605f429a833f06be1c0436393d727362254068823f046e1d3c1718123256d00f612c8b6718064fec1cd888280772e5c3bc8b42803300340d1800d000e0064016cbf5174209645dc4019807a00ec2918733003200b40278bb5172e2f1c0c58b4306c21e4405b84f91ca212b41758416809f0d548f887230d5203d4357804f0dbe2e0a027c35523e21c8c35480f50d5e09640ea86790bbe2dea01ec019051200f40e1804f05e6015612c8baa807b00f45da8b9709322d0a01ec03d009f2e745a48c031caa012e1cd8790807b09640c188f7175600c45a0403b98022eb412c8bc4805b2f2c5cc8259176100665b3911716bd0036003800d00324f1c003802d001a006400d8c3b182e146c02a8ab7190a2f54104837316e230f40488c3880371cd40724019805a305c00c8c3b007630e40d08ab7190a006c5ea403b977e305c00c8c3b005a003401d8c3916e22f5401e8be9127630f49f186c9112a226c9cd879323461e8c06894f902a62d4c9bd82e0807b0d3c17e8b53187a023c1c9403b977e2dc41a2851b187200ec5f4827705de30f40279516807730e434f83450a3624ec1608c3d08e2042c5a94019805a001c006834f0e6a21245a9885f18461a4c00c837503420e3455b82eb190a2f5414d827700762fa200ccb710e6a217c313803d00322f5201ec73510be1a4c4248c23108e142c2778b530c4e0a24a90813b0f221e548d0881b187a19eca7c8c39286e16740a8846d046a30b43428102801b001c006803d17aa32140528ab6807b305c01e8ba7187618645a980b728f61a7c61c403d974e0d04003802d001a305c1a88735007a30f45a9870302f639543c88b8d2a1e2fa413b8369281100f65b8800d005a001c5d38c17187205f41a0837316a639543c88761234222440258be91b8e09dc61e87030a6a3b3c364831701964814398400d974e2efc0068b71005a068412d8ab6801b2e9c60b803d18722efc1b5802d182e001c39a800d17aa16fc5f48c3d0d9214d45a98e5500cf1e448d088911d9e08fc398400d977e0dac0be804b17d20bbc13b8c3d0d9214d400688950f3e1f343988ecf048a0b42025c73506a200eea878b8c8037146c3f4888d0ec2006a016c03b17f630e40038c17005a2adc6428bd505e6012c61e83630fd6551c61687df0f9613a45f482770d925252025c007182e00b40d8403b97f6001c60b802d27022ada016c02d00764f1c0d6403d854630ea01dcbfb174e00b40d680e7187a0d8c01d918f1ca22d4a01dcc390e9a2d4c6168e5529564f5a016cc3917f62efc1af81ad005a2e9c01e8c3b0a3600ec61e873f0095016e987889505d6023a025cbfb16a60b245ea835306f203a40339319185a4f5c3638895011e15c416d9182807730e45fd8be9231e00ecabd82ce807b00b45d381ad17f62efc1af8c3906ae189c5a9851d067a30f401e8be9231e20a415083a50fbe02a40988891009e08b4a2c8277064a30b45ea80e9045e029a01ecc39035a00b45d38c3d177e00f45ea8fdd18460de40748067263230b40a886c70a62516441184a0807b2fec3f58067185900ee61c8bfb067e2fa441487e103b22d4a018c51d06be0bcc3f5954705420e943ef80b5015a46844488052805b2fec12c8bbe80273c4c31d8228800f001c0098da280370fc45a9401380260684003803b0026305c5b88b530a3a30e41a88c370e1200f45d38c3d00360dcc07591f9076e19343278be92a6a2f54010808707161c8ca4584f50389006e61e836f186e14d40be8351177e503c31d839b112a226c95b8791171a1e8c0a88ecf046e006c5f4804b17aa0c0c0e5802d071a00c4192813108de470a025c34305ad006e1a883712a1e0c040258bd504f6049400d82b1041a021a025cc3d0e060d0c3a7827505bd00f61a3825d1caa2efc3c88b8d06e630f49cf94d717d100b635187ef020d004e0038c3717f6004c1358ab68027001c61b8013035a2fec074826103c62efa009c00717f630dc1338ba6800f00ec0038013007a00b460c8b55178230fc621836d0a3a05ec38189431cce188401786930c0e1cdc29181a5034e2dcc55c85351f5e02c43cf87a10f461e943c988051032479c44d83f1106223345eb830f10860b7461285b1026a107c605931f09a612d461786c7089e127c398872508d61a0c275806b0c7a05b2016c1a7002600f40168bb9183e2ac4a2e82fa805b069c009803d005e399c2d186070e6e0d44291804b0c6e4bec19881a505da016c21f809501464adc0378151079200b2037d45d281a2edc44c85d108cd016e55d8aa71542503495b8899113605443af87a31d9e016c03e83ef0d76056c91c405b82220644557404b834e004c01e82ed002600f40d381a500b600140d2803d005e1a4c73385a30e6e0d4429187092a1e012c1c1830301164c7c03e84d30d76027425c843f260e416c0588b4328ba) (q (ReplayFast.packedGroup 6 0x2a7c5ab94bd168d00d628d85350e72543c2df8035007a00ee5e1803b157500f61a5851b007a12040f4809905521b1c238939b0d3e032c0828aa8807b00f45d89543177500f629a80290077520c99e90248053227c0148ab2806b2d0c54f8b57168a54947d7402f957a2d645e290250f3e1e4c1f8883117b604c430d8b92803b4f645e38abf16b6312428e94830f221e6c3b091a10f7e223c5ad93d918920d2c380817b157e311c1a78739034a2de41b580cd23ca063c15481e918561a7438b86070cee18dc00e8bf1087200d45ee82030bda2e5200ed50f1729005e002800d000e00ec0d380171742306c5588c1f169a007460e8efd0f2206944488b8716d64e7c026401d8076069c55880c50039005e002800d000e00ec0d380c50e72005c5d58b41175e2a9428e802f175a520c3c8879b1122223c0d287e916be2e649f185bf173500be552801d8e720d44291803d0f91005e002800d000e00ec0d380c506fe005c00e8051005e20d40d294eb16ed00be0d3803b018a007439c802f1caa1e448d08ecf019614e4325842f0cf219dc2068148805f0dcc5ac834927f6220ca6b8178803b1ce41a88523005e06943e4869305d600745ba8b3d1caa1e543ae8040803b010c72a87912342007476740438e720d443e48523153e00f6325931f0cf24aa4aa54017800a0034003803b034e02cc39c8c47157e2d6c1a388cd0f2a1d740218c49007a1864a3d834d0c961a743e486770cf230ac181807d002d010e39c83510a4600bc3e4869305d60106325931f0cf212d4428403d988e31245d78b5b17ba186405b9346807700ec5d08bb9034e096c558403b834e00ec01e8041034a2d7a020c03d0082096c1724041834a2d8201ec03d00822e5c5d58b9b297a2a92020c03d06de14d40208bc303162ecc3c886c92342224476784c50e61010612d836f0a6a2aec54f8aab1caa1b24033403d8a6a1ce401e8b9716822a94812879f0f260fc42df8b98807b00f4028825b038100f639c83512a1e2df412d8aa28077069c5d78bc704b62afa018cbab0d8e2e92013cbc30d8e2ef2012cb570d8e2d4200ccc450d8e30ca00bcd7d09ed001600680070032005c0028025278e2d9a012cc032aa601749cd801d81964a3a002c005183e4f6460e801d278e2daa00ecc1b0a6a145caa98be2800b029400280a50c964f1c00e8b7516f20094aa88b64804b0d8c55082f107b22cf200ec64b04124f64018851b004e00945c8833f00760c64194801d05e900ee6d682530fbe220c06585752735009619f9553004a14a417a4025aaa614d410485ed2386181c0548ccd0049009e9ec864b0062146c62382b317ba2e5419f82092aa217b45f88607004e20a2018cc49188a00c4aa98bee80631b24a76939a804b2d5c28b8b46802f00340038019002e2fd45dc803b169a2fd49ec8c1d1836307c155835f0592147c19f8925161e012c014804f2656061c60983df1829005e00680070032005c018802516ce05fc5ff8aad27b2300428d8bb518060db441a80b1290633343c8879b0c0e224444789b127ae1fa49bd88250b5e2f2c5fb86930a42133c22993350522103c650812b19f900c615d8025976a4f646008b4918062ffc29a836d02f6146c3808917004a14e40148bf70a4201043c9803d1af21354208844d0061010644a879f27ae38eca7c8bf90d7e05441fc403d8696146c3c991a30ae20c546bc81870e261fd420c81310d26156424640318696017a014c34b27e64ea409c88832342224476780cf007900961a5851b0e2a3334441888d016a02b48d088910ec200f40c34017801a001c00c80172b1e01041b193d9005200c45e28bc3154e2d0c05882c907b233345d88025008500c6018825f067e0d8c55d8aa1153e0b24554835303960c5444a87e127ae20a40db85af15560bac3a6827b104e01ba014c53500522f145e1851b0566145c5d88bb306a6072c13d82ff056a0adc098869301e22d0a014c0290a360cfc12f8b0f15761fa46fd87150e262aa455986070d2616e2020c04116fa010412f8aa280834f640248bc517862a9c28d833f168602c49898ccd0f261e6c30387e1111e20a43f48bb30ed22ec2018d3d90053097c55e4017801a001c00c93d9002e2e5401481a316b900a65c98b91167e2df429a8517067e146c587804b0e260d64349813100520bac1e384f3170100a60258d790152146c159836300a6241c1a982c902f60cfc380911905ce00a415083810c0e1a5405a87e1045a1e4c0ec820306b20b043a7811f04f21d5409f4017802e00c402093d900620b0c19f851b06c6020416480870152018466682a10f36181c175888f0e261a4c3ee806a810f4f6401882c306c60204164806b264601bc30382eb05cd01be0e591c30f7213341e8406b83462d8a018c3630e064f640be80310a360cfc0358bc316ae2c3c02587130e2a35e41ac860701524c8c5ec8285113a0a3c3ef940d0faa46841218ece80d7146c035806f015201843c887930f3622443f0888f0aea38ea037c5350a2e146c159806f17662ec417f827b06a6072c1d787b880df146c159833f161e012c38987151bf60d64349860702624c8c4838bd1009e33245e9406b8a6a145c159833f16862d145a38b0f05fe09ec90f871280632f14622895316b200c45ed83530396014c17582f117de09ec15a81310096) (ReplayFast.packedGroup 6 0x4684815879303263c944ad8b5b1892055c0aa82e08093026441c883b205601f200ecb7516ee01bc5bc40038a86000c39d85be80070bf413d834d0926000c35894f7056e169c149801d0c5e0fdc2bc86d8803b0bf413d83710091000e249800306d614ac610801d10720f2c70d8b4e803f152c56092ff1cb2306a00ed1a1032605443d440138046021c013800b002601d41b582970a22007422f801f28be05640f58c4680eb2dd45b28b7716f20d9403a40138026124c36e81750a86204439a84d9184242a48c4849d22b1004e00180130a26027425e8bed28be311a04ec36b0a56152c613883902b222445f593ef17e1000e5b98b7516f22cf425e8002803f243c5f68bef168e12f4288804e803b124c61080991bce309c41d801d02b2468c00f8bee8137328c04d8ac107c1026e29593bf0a9a14446224099879614ac2498c210a961444614409597fe300c5fa80918a1e011a009cb5b16aa004c5a3408997c6517c60f40878002002c0138023010e33cc0448b6f06d630546198b51186230d406091a11122064c71d93e302a21afc0ad8be6811730540458ba4811f00045a8408b8ef230ca044c5430e6a20443398c310d1216fc5f394391869021e0138001182a30bc0388c34810b2e9412e8c2e810350c472a405d81561e4c8d1805d1caa3a0c57b407da34631246158b5b26f6311a02fcb5f16ee2db402f8b788007144c001404f869614bca318c270a9647b4027406384b22e92027c06305b2061a01fc04b0231009e0058bc31686144c5e3802f008e00045de4023a5ea002e011800b004e06845da4027804e002c0008bb9177a2a9c5e38bc30a1e00fc29584bd0a8e20e441d88910f264f5c0de8b42804f009c0d0807c804f002c03e8bb100022ee45538bc7087a2d0c0ef8bc50e6a2f1c2968543285e2e5c7ee804f09b2009c2df86dd2311017e1a4805e80fb002c0118bb48017002c5ec8bdd168a0db42898001008e2f4a03ac511008d01be25e86c7029501b612e8bfc80d7074cada4067826e3062030cc0117ee2e740618bfe80a312f45ff4047897a0142005c0230016011c0d08b4880bf14b42bd404780162d6c2968a9f00022d345a8850f087a2d5ca2c804703e501765648acb04e62b0a00fcbed26f62f92008c3b31721002e0088023003e000428981a117fe002c5fc401f8342300a008c0230002144c00f805f00ba004455a8aad10222acc25b899f0d8e2aea008c52d0002004403c8c15174a10f4a17401180be0db400085130a86004425e8c1b087a02c427e80d3107e1e0c08780750846210c610401180be0db429685130a86216c4cf854b0da21b1c41f8783183610f4058810f00ea108c00885bf17d9017602f852d00020aa402e8ab1157a030444894591575017603084bd00ba077c60d40618ca60db4000851310b6267c31e863f0d9a006429685130a9620ec3c994332906019a02fc36d0002144c0308c19157230bc21e805f1ac50186118821d084a2ac200fc0010a26150c55f8c1f180630d421e852b285e15345d7883b0f26520c62480610e6a007c5ca40678a5a144c2a5883b2346216c381817b069602e438987510135018655f82631885017e3638c3e80bb12f4622402380462ec40118b4500ba008c289800117a62f74005c4bd001501760118bd880b710bc24a93e88047008c02d8b43000201745de8e1b107222441908bc680bb12f45de405b80462f0a027cbbb096e2ef2011c4830046013a023c4bd16a1009672a8ba480470dfc2a1805b00461d044218001184205c464e899f04c21b1c617402380b60d5401286271fba000464e8c21004601745ad40239fba00046108c9d0c4e0d541af805d186a14ac01182f1172a011c5f8405d8002267ca1c86c700822f9a012c05f16b6017c02d802501d20172012c00118423274012899e80bf0004030805f0305018600082591961017e289899f04b200c202ed3b31085016e02d8ca3000201740b8405b86fe150c39f835f00b6328c000805f169a2d645ad8b5127ae14b425e889511362cfc8d1880b04da151c30384350cf617a45a5405f8002017461a8c49172a071c560405d825e30cc00c84bd133d016e6518221025e0ba460f405396aa099c5a0404f8906014c9988055188e3f74027862706aa00046188c21133e1b440208bec80a7014c623405981b60464a29819e80a7013402a8483188a03a419e852d06a60d7c09e863700b611d2028c6c71fb5013e289850d194d01366518b57025e2d62025c089010a00aa024c3570d6253dc15b860700b2087a023c6270bda0c947ee862726460bfc05e875b0192084a021c0eb03c20942020c37901d201040b4816300f608ac1168119008e01b2016c78f01d600b2020c0e9263100f610593f68077102431c860b040e17e201ac1b903761f52017c36f089100a634f834508e1007659e8159168d005e3688bec801b0d141a58b44800f001c0eb8bfc800f09840e74005800e003400280170baa00749ec8bb9034a2dac0d38ab1183e3ebc3d1889b183e0dac60e8c1b27c64f5c5f18167169900760d393d90e7214e400e802906fe06945b0883515422ddc5ba836d29061e443cd8891111e4f5c9bd82a903d22db2014c34f27b21ce429a802f006a00f401d85350052520c3c891a111223ebc98a8bb280532a9c555802928be07a4154403d9686))) (q (ReplayFast.packedGroup 6 0x14bc289843b1cb21bec41d80cb0f2600c408c405186be0142035c36d0e060812034c00117f1015e02b800480cf000460a406582fe0fb2030cca30009000e1448002807b02ec01e405f887600e202ed3b7021500b6297802d0a950166297850f0101014629584bd072d00ae21e802a806b06442e8841907e612741df85db0df1004e8d0817d0e060dbc01a8012809f1e44026d1a111220f54a7c403181521702015c5550a9900961248608804738bc3cc86c2803b0dbc0234013a9f201dc767400980260a2400180090a86007405081ac80430564a2f848b08d1007601180130512000c0218353041200241b98021003a000401286dd002a0e2c7e981b5078a0932012c00116de30cc5a891d318690076010837304121c24084401980020afa009c001002632c400c801d097a306c622877916ad00760158019803a00644088022802700040048cf30032117c144804d004a328c2a58839107622443c991a300ba00c4009802b189a013a026c009009900660008c210512000c1198009003a194c00c802580020024679801d049601342a5883b0f26009402480e100a20d84009804705aa307a027cca31892300c4ad8b5b06c2013a018cca305fa09ec1448003069a14bc2a58839107654a46248e3316b500666f3805919e605f42a5805f10761c0c1b791a310b63f6c2dd801900620d2405c87130ea2183c2c783ac80bf311c6248baf0c3e30aa02cc05f16e901460048b6717f202541b78c02806700040448c148047002497a401d80a2328c0048059003e20ec019852b2346017441c88910f26019c011816f189a007202ec12116d501660008b6f182a30bc5d280971865007e2958001003d014600492f50512000c1b9835500020024028827b05fa33cc021824b00b2152c61080eb29ee0954225806b0c5d01660008cf3107220ec3c98067009254a460f8b5b0a2a2eba026c24b000233cc026854a80a300040048cf3049601342a592ff1cb230540448b6a809b20e441d91a111221e4c0248025002a02247898e3b047900960008c15004a2d42024cb6b167a39545af404380124bb2019c7932346019c21d8022805b544441d401d803a2eba015c00101162d42011cba1183a20cc5a6401d983e18d4624401796b601345a44015a4fa005c623401382de306a004c0090512511c0014011967e2e1c72a8b7a80130a2400180f70512000c0048e22801f01cc5fa4009805a0024421828900060dec00984930022150c00e81b300564e747b5800f006600547d282af018e008a00ac52b092612f40288ca90029008e2b4905f230e382c10d80228067004c249828900060044015837b1ed6003c2a184dd011a493c23f40098512000c00880090057381c0b482ff02c6083c037802a801300b400984930a8613646108fa50512000c008801d0a560dec9ce82af00120cdc1aa8de70a9620ec422879323461d8c00a806700c2099c0ee4009805a004c2498c210a8613640078fa50512000c1bd939d055e3dac008801d0a563274063854b20be20ec70591a3001215a4030918704ce008e0198ba08013066c6d280088023012414480030a8625a414480031c460a24001837b00220c741264015988a30fc04f8c1a8023066c02e8049005a0a24001802304f605a40b1801100f6024a008c049002a00b402e819b004609ec008828900060dec2b4955b00b24e1c128824d041e07940a1806510da0af40ed804280cb1acc35581e080b305fc1bd827b2676016419a820f03ca53fc0c0856280b309fc7e1821916f5004600980991076468c00840238026124c144800306f60c249ce8023249e004c2498f6b001e0a24001837b2b7601a402c402386f64e740bf854309b230840118fa5236d0176024959e802b0124016801309260a24001837b031a08cc2a1870906aa210c26c8c210366420407d8e2301ae1dfc3dd8015273a0abc01140159c4642041aa870906f605fc11982c104f605a40ae81632ab64cec107802b002a4e1c8c490fb00ca07b2011c30900450126144800301ee00b41448003034216fc0098049013620eca8a8493018a388c9ff80fd00ba2ac2024c02d0512000c0d085bf0026124c2a1884309b23084711951527fe09f4080807520bd00b62a187410512000c07b8289000600b40d080570026124c0244057884a1bdc55840498a860c0c0d08021069a0dec7118057273a0124062854309b2308403e402d8512000c07b85430e820e2c2a1873b0e820a240018021005a09541959512805b0a2400181a1005901f634b905300eb02cc558406f83a253f41e8404980d60dec0bf873b0dba1c243588335057221b40a08745033a05dc02487fd1f81015e181834d04f6224c7038251041e4ae424d40498bc207fa016ce2300260a240018021092630842a184d9069a0dec011827b29d2540c09494fb084d008e007939d2a05004e00981a10a8601e40008ab50552139406280af10861a240f8401d869a0592009c2890006567c0738013000230542878bf9186230d40978c33003a10d4604864b005a015c0468b8a803b143c07380832371004e14480032b3e039c0008c150cc22fe4617843b04ce2e941db82f917ce18dc2228c348007008c043852b004e002c009837104f60bf400185bf0e6a0074651836b0092117c0378ac1188a311c5ab8c1b20560302037c8391076) (q (ReplayFast.packedGroup 6 0x660478017800e003c24984bd08f22d5c009c55b18350046001959e801f000c007959f00260d0c289800b002e004429680b90a96181c41d8793234617043f480a91576478ca198baa8023004403c8abf188e54645d740178a263124296854b10761e4c2e08abd01623072009c0130a222d6c296854b1076468c3f48b5680272d64007c0070a5a004c00785130a9620e444880452866156c03f80791c5e2f8a007c24b001d004e003852d2b3e005c28983430a9620ec3c985c114ae00dc09980130ab614b4a1985130a9620e45d0800b06ee08246d690bd0039004e296854b1072002c1198013154201d485e800a802f567c1a880170e6a543c59f4017953e001c0058b5716aa111c2a788391122005c5a884e925d9005e223800b01f2210459e863729a9003e5a3943916ad002e007801f0016005a007c003154e002e00c801f06da003c00580010042156c0338513008e306a010cb5116ae092c0234019803e0db4001800100322ad200fc00f0016001e00f800300022d6c60f8abf000e00aa00fc5130a1e329200ecb6b0ab62d8a00ccabb01222ac200bc0271772156c5a1400f80064bb2006c0431551001e29586b48007001c0068003000230d4000800917a630cc4998b5100ba30c2006c00900060184003801d002e00341b98003000e0024030852f0032003c008820906de011c6d68c4501822d5a006c00900060184003800d003b2f741b7804717b1003600180070012018429780010082003c1b58011008e31144a58b57001a03048d08891009a3b3ca068e3b017200b406880cf0c7e18f436686170ac9004662480ff188d003e0308bcf183e30740148c1a8007000c00880070a5e00040078067186a30bc72c80bf1071003e0088007001e571c019850f0042008a007c007003203bc001c01100060004007400380060044003801d0a1e0084012801f17e200bc5f6401d800e092c00e401f8022001c297850f004a007c1b58839107620fc41e91a111221e4c400875f0eba064c0ca80391886311c01d8019097a0044621843b00062f744ad8007019e055c0a8836b0a1e00f402a952114ae17042eb8c2b026200d4608803127ba012a01cd45900e230fa017c50f28b200e444b843b0f9e2f5c1f18bea804b143c5e38bc300be2f0200cc24b003a00946238b57175600640b7401d983e007460d4025897a2b0441c8891189a2d6c02c8bae8023005c000801100ce30d4287802517ce1cd42a18c3128721a2412384ba804b004400080170e6a0d442c340118022005c39a8007000200cc287818d02ea571c00a86dd215a0564011cbf1008e2fb2008c0170e6a0d44003800106e2543c1c6824b05d6008c5c8824b158220ec3c980108047002439a852f1092189c42f8c210cee19ec349854b0c6e173c41c883b107a22443c9875d281a1bfc3a44019809e016200bd2f9000f008c5bc802316d600045b7852b000e2dcc72c883b0f2620e444880251c5e2d940778048800f008c0048b6300022dbc00b8023167a001c012800116de006c02487931076006470d402580462dac287800116de2de4017804716e9008e0d08006802f2ddc07f8b74801f009461a40078a8606b40048017000e0dec073800f17962f5c133924f1731003e073837b001e2fd40348bfd169214ac2c8851518022e749ce8064801f00040f385f503ce014c011800f1831008e1258001003e20ec3c98e5500a1001e00b807d0046001c5ce806d1769001e0118001010a00fc011852b000e2ee45e08515172d00fe0938b428047016c012802317ea2ed40388bfc804b00045de8c2f00e2019a011c05b06c60ce402a824b00460d5c01f83630a5a15348dc802500de18ec620405b81062f1a011c52b007a03a4011805b02d600f4074843b086a2fac03d8c0a80b70d8c381833902f600042a688391076211444887930ec606240c3860901520a2c0df87db00d6080c045822706f207342ae4055969a2d0c5ad807116a9005e052801680a32e945d787eb1755005e03e801704960004044805100d2300c1b6804717fd0146125800100c60ce4028805480832ef45e280ff1785005e0208241000203a42a0808d002e016c5fc8b511866019c2d68c350ae214b4039405b8a8203a4120824b0a5601dc5fa8b49180630042b880c102f61c0c1b68895107611d4396854b0c6e016a03bc24b06be01440408c47007f05ec295854101d21c0c011803f113a01bc1dd8b150a9618dc24a842f080e510c3ec87e100ee0e0201fc03d01d230745f7843506f200fc607407380e64e82040c03d01d22d6c0408023168e01ee1bc803fa63205a40b1807b007d005e1258001002e2fe45a88c330b5a30d403794be802f03a42a0808d0496005c3ff8c02802f092c295854d04820d7c028801700de3112046c24b00022ee45de8bb516862f1c5e280250a560d8c0bd83bb0e062274060854b0c6e016c58a4041801200041ab8627008202241828529011a2fe45a88c351862118c5f3408d80020d5c31380410dba03a400a906d0476437a045cbbd176a2f1c0118bb2804b21143b1883b04822ed45a18bc7004a2f12044cbbd176a2f1c3f58bc2810b02145de4087897a2d5a041c171180502065a68435169501f6001800b16c501ce19e817b00e601ac03bc79111064f842a8407385160a34078406f868620ec7a188448063) (ReplayFast.packedGroup 3 0x140048003001e001c296800b0002004c5cc942f087a2f3a005c001001e001c005800d03be2f3a005c0012b3e0044005801b17b5004e000800c8023003c28980070a5a00040058bd7001a111c219826b17322f2c30190bd16c5003e0008b44800f2f74000c0030022003c00c800700020aa423c84bd00250046001801106a2002c0078543002e005439a8001035651bc0b084ba802b006428980070a5a005403c801c802b124c25e801508f24bfc5f684471ae50066043808e802f00441a8800f002e1cd400080072a1e11e459f855b170d005e003852d002e01e400c801d8002015c55a942f1749)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38393 : (runProg 6 (evenMask 217) (s38393,get4 s38393 0) p38393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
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
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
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
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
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
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h64 h76 h78 h80 h83 h88 h99 h102 h103 h104 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38393 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R Z6838 u64 64),(R u1 Z3 1)⟩,⟨(R Z1041 u88 88),(R Z4368 u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5010 u12 12) u76 76),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u113 Z2719 113),Z5960,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3868,(R Z7157 u64 64),(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1292 93),(R Z4690 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,(R Z5102 u78 78),Z2178,Z2178⟩,⟨(R u49 Z2901 49),Z6132,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4066 u12 12) u76 76),(R Z7689 u104 104),(R u24 Z359 24)⟩,⟨Z1444,(R Z4817 u102 102),Z1444,Z1444⟩,⟨(R u109 Z2323 109),(R (R Z5318 u20 20) u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6414 u83 83) u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4179 u78 78) u124 124),(R (R Z7816 u64 64) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z4940 u12 12) u20 20) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z5506 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3390,(R Z6604 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R Z6858 u104 104),(R u65 Z28 65)⟩,⟨Z1131,(R Z4458 u124 124),Z1131,Z1131⟩,⟨Z1948,(R (R Z5036 u12 12) u76 76),Z1948,Z1948⟩,⟨Z2769,(R Z6000 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3974 u12 12) u76 76),Z7318,(R u65 Z227 65)⟩,⟨Z1341,(R (R Z4734 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2212,(R (R (R Z5162 u78 78) u102 102) u124 124),Z2212,Z2212⟩,⟨Z2961,Z6192,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4083 u12 12) u76 76),(R (R Z7733 u99 99) u104 104),(R u1 Z415 1)⟩,⟨(R u93 Z1488 93),(R Z4867 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R (R Z5349 u20 20) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3206,Z6494,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z811 80),Z4215,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1729,(R (R (R Z4957 u12 12) u76 76) u102 102),Z1729,Z1729⟩,⟨(R u113 Z2552 113),(R Z5614 u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,Z6644,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z6992 u99 99),(R u1 Z45 1)⟩,⟨Z1161,(R Z4556 u102 102),Z1161,Z1161⟩,⟨Z2047,(R (R Z5052 u12 12) u76 76),Z2047,Z2047⟩,⟨(R Z2810 u39 39),Z6034,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4011,(R Z7532 u99 99),(R (R Z295 u78 78) u102 102)⟩,⟨Z1360,(R (R Z4752 u20 20) u78 78),Z1360,Z1360⟩,⟨Z2253,(R (R Z5205 u20 20) u124 124),Z2253,Z2253⟩,⟨Z3000,(R Z6258 u99 99),Z3000,Z3000⟩⟩,⟨⟨Z495,(R (R Z4104 u12 12) u76 76),(R Z7753 u64 64),Z495⟩,⟨(R u29 Z1505 29),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5384 u20 20) u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6540 u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4258 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1786 u39 39),(R (R Z4975 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),(R Z5676 u102 102),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3545,Z6684,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,Z7029,(R u1 Z92 1)⟩,⟨(R u24 Z1210 24),(R Z4608 u102 102),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2146,(R (R Z5076 u20 20) u78 78),Z2146,Z2146⟩,⟨Z2852,Z6074,Z2852,Z2852⟩⟩,⟨⟨Z331,(R Z4047 u127 127),(R (R Z7587 u64 64) u83 83),Z331⟩,⟨(R Z1408 u83 83),(R Z4789 u20 20),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u45 Z2297 45),Z5233,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6368 u99 99),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4120 u12 12) u76 76) u127 127),(R (R Z7786 u64 64) u99 99),(R Z537 u12 12)⟩,⟨(R u29 Z1556 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u104 104),(R (R (R Z5416 u20 20) u124 124) u127 127),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3337,(R (R Z6572 u99 99) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z933,Z4318,Z933,Z933⟩,⟨Z1830,(R (R Z4992 u12 12) u76 76),Z1830,Z1830⟩,⟨Z2664,(R (R Z5787 u124 124) u127 127),Z2664,Z2664⟩,⟨Z3615,(R Z6722 u99 99),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3675,Z6842,(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),(R Z4388 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),(R (R Z5015 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2736,Z5968,Z2736,Z2736⟩⟩,⟨⟨Z180,Z3876,(R Z7207 u104 104),Z180⟩,⟨Z1307,(R Z4712 u124 124),Z1307,Z1307⟩,⟨Z2184,(R (R Z5112 u78 78) u124 124),Z2184,Z2184⟩,⟨(R u113 Z2928 113),(R Z6140 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z366,(R (R Z4070 u12 12) u76 76),(R Z7699 u99 99),Z366⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z4825 u127 127),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2328 109),(R (R Z5326 u20 20) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6424 u83 83),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4184 u78 78),(R Z7832 u64 64),(R Z695 u16 16)⟩,⟨(R u80 Z1648 80),(R (R (R Z4945 u12 12) u20 20) u76 76),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2524 49),Z5525,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R Z6612 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R Z6873 u64 64),(R u65 Z32 65)⟩,⟨(R Z1143 u88 88),Z4490,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z5040 u12 12) u76 76),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2778,Z6008,Z2778,Z2778⟩⟩,⟨⟨Z247,(R Z3980 u78 78),(R Z7382 u64 64),Z247⟩,⟨Z1346,(R (R Z4738 u12 12) u76 76),Z1346,Z1346⟩,⟨(R Z2236 u99 99),(R Z5181 u78 78),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2979,(R Z6204 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4087 u12 12) u76 76) u102 102),(R Z7737 u99 99),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),(R (R Z4875 u102 102) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R (R Z5360 u20 20) u124 124),Z2382,Z2382⟩,⟨(R Z3232 u64 64),(R Z6502 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4227,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨Z1735,(R (R Z4962 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R Z5642 u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3489,Z6656,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R Z7000 u64 64),(R u65 Z65 65)⟩,⟨Z1190,(R Z4578 u124 124),Z1190,Z1190⟩,⟨(R Z2053 u39 39),(R (R (R Z5056 u12 12) u76 76) u127 127),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2820,Z6046,Z2820,Z2820⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4028,(R Z7540 u104 104),(R (R Z299 u78 78) u102 102)⟩,⟨Z1370,(R Z4764 u78 78),Z1370,Z1370⟩,⟨(R Z2265 u12 12),Z5210,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3006,Z6272,Z3006,Z3006⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4108 u12 12) u76 76),(R Z7765 u64 64),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1509 29),(R (R (R Z4910 u12 12) u76 76) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2457 u16 16),(R (R (R Z5389 u20 20) u102 102) u127 127),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,Z6548,Z3319,Z3319⟩⟩,⟨⟨(R Z907 u20 20),(R Z4276 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,(R (R Z4979 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R Z5716 u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3566,Z6696,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,(R (R Z7099 u83 83) u104 104),(R u1 Z102 1)⟩,⟨(R u24 Z1217 24),(R (R Z4620 u102 102) u127 127),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2156,(R (R (R Z5085 u20 20) u78 78) u124 124),Z2156,Z2156⟩,⟨(R Z2861 u64 64),Z6084,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u103 Z335 103),(R (R (R Z4052 u12 12) u76 76) u78 78),(R (R Z7596 u64 64) u83 83),(R u103 Z335 103)⟩,⟨(R Z1412 u83 83),(R (R Z4796 u20 20) u124 124),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2305 45),(R Z5257 u127 127),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3056,Z6382,Z3056,Z3056⟩⟩,⟨⟨Z555,(R (R Z4128 u20 20) u78 78),(R Z7799 u104 104),Z555⟩,⟨(R u29 Z1566 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z5441,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,(R Z6580 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R Z959 u20 20),(R Z4334 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1834,(R (R Z4997 u12 12) u76 76),Z1834,Z1834⟩,⟨Z2673,(R (R Z5804 u102 102) u124 124),Z2673,Z2673⟩,⟨Z3620,Z6729,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R Z6849 u99 99),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z4414,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1934,(R (R (R Z5020 u12 12) u76 76) u127 127),Z1934,Z1934⟩,⟨Z2748,(R Z5980 u83 83),Z2748,Z2748⟩⟩,⟨⟨(R Z189 u76 76),Z3880,(R (R Z7257 u99 99) u104 104),(R Z189 u76 76)⟩,⟨Z1321,(R Z4722 u124 124),Z1321,Z1321⟩,⟨Z2188,(R Z5136 u78 78),Z2188,Z2188⟩,⟨Z2942,Z6156,Z2942,Z2942⟩⟩,⟨⟨Z380,(R (R Z4074 u12 12) u76 76),(R Z7707 u104 104),Z380⟩,⟨(R u29 Z1471 29),(R Z4837 u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),(R Z5330 u20 20),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3179 u64 64),(R Z6432 u83 83),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4195,Z7846,(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z4949 u12 12) u20 20) u76 76) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z5530,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3451,(R Z6624 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,Z6912,(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),(R Z4504 u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R (R Z5044 u12 12) u76 76) u124 124),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R Z2784 u102 102),Z6016,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z262,Z3990,(R Z7497 u83 83),Z262⟩,⟨Z1352,(R (R (R Z4742 u12 12) u76 76) u102 102),Z1352,Z1352⟩,⟨(R Z2240 u99 99),(R Z5193 u20 20),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2991,Z6220,Z2991,Z2991⟩⟩,⟨⟨Z459,(R (R Z4096 u12 12) u76 76),(R Z7743 u104 104),Z459⟩,⟨(R u93 Z1496 93),Z4890,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),(R Z5375 u20 20),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,Z6516,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R Z4244 u124 124),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1753,(R (R Z4966 u12 12) u76 76),Z1753,Z1753⟩,⟨Z2575,(R Z5652 u127 127),Z2575,Z2575⟩,⟨Z3496,Z6664,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R (R Z7008 u64 64) u99 99),(R u65 Z69 65)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z4586 u127 127),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2107,(R Z5060 u78 78),Z2107,Z2107⟩,⟨(R Z2835 u127 127),Z6058,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z317,Z4035,(R Z7544 u104 104),Z317⟩,⟨Z1382,Z4771,Z1382,Z1382⟩,⟨Z2270,(R Z5219 u124 124),Z2270,Z2270⟩,⟨Z3018,Z6288,Z3018,Z3018⟩⟩,⟨⟨Z512,(R (R (R Z4112 u12 12) u76 76) u124 124),(R (R Z7771 u99 99) u104 104),Z512⟩,⟨(R u93 Z1530 93),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5404 u20 20),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3324,Z6558,Z3324,Z3324⟩⟩,⟨⟨Z923,(R Z4300 u20 20),Z923,Z923⟩,⟨Z1822,(R (R Z4984 u12 12) u76 76),Z1822,Z1822⟩,⟨Z2645,(R Z5757 u102 102),Z2645,Z2645⟩,⟨Z3581,(R Z6708 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7128 u99 99),(R u65 Z116 65)⟩,⟨(R u24 Z1225 24),(R Z4662 u124 124),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2166,(R Z5089 u78 78),Z2166,Z2166⟩,⟨Z2877,Z6092,Z2877,Z2877⟩⟩,⟨⟨Z343,(R (R (R Z4058 u12 12) u20 20) u76 76),(R (R (R Z7604 u64 64) u83 83) u99 99),Z343⟩,⟨Z1420,Z4803,Z1420,Z1420⟩,⟨(R u109 Z2315 109),(R Z5297 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3066,Z6390,Z3066,Z3066⟩⟩,⟨⟨(R Z559 u76 76),(R Z4136 u78 78),(R Z7803 u104 104),(R Z559 u76 76)⟩,⟨(R u93 Z1580 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),(R Z5464 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,(R Z6588 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z1030,Z4354,Z1030,Z1030⟩,⟨Z1838,(R (R (R Z5001 u12 12) u76 76) u127 127),Z1838,Z1838⟩,⟨(R Z2679 u124 124),(R Z5842 u127 127),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3639,Z6741,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R Z6854 u99 99),(R u65 Z24 65)⟩,⟨(R u24 Z1108 24),Z4446,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,(R (R (R Z5025 u12 12) u76 76) u102 102),Z1943,Z1943⟩,⟨Z2754,Z5992,Z2754,Z2754⟩⟩,⟨⟨(R Z193 u76 76),Z3884,Z7275,(R Z193 u76 76)⟩,⟨Z1329,(R Z4730 u127 127),Z1329,Z1329⟩,⟨Z2198,(R Z5150 u78 78),Z2198,Z2198⟩,⟨Z2950,Z6178,Z2950,Z2950⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4078 u12 12) u76 76),Z7714,(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1484 93),(R Z4859 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),(R Z5338 u20 20),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3195,(R Z6440 u83 83),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z755 80),Z4203,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4953 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z5588,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,Z6632,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R (R Z6963 u83 83) u104 104),(R u1 Z41 1)⟩,⟨(R u24 Z1152 24),(R Z4520 u102 102),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2043,(R (R (R Z5048 u12 12) u76 76) u124 124),Z2043,Z2043⟩,⟨Z2791,Z6024,Z2791,Z2791⟩⟩,⟨⟨Z270,Z3996,(R Z7522 u99 99),Z270⟩,⟨Z1356,(R (R Z4747 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2245,(R Z5197 u20 20),Z2245,Z2245⟩,⟨(R Z2995 u124 124),(R Z6242 u83 83),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z477,(R (R Z4100 u12 12) u76 76),(R (R Z7747 u64 64) u104 104),Z477⟩,⟨(R u29 Z1501 29),(R Z4901 u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5379 u20 20) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3310,(R Z6532 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4250 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1761 u102 102),(R (R (R Z4970 u12 12) u76 76) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2579 49),(R Z5669 u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3503,Z6676,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R Z7012 u104 104),Z88⟩,⟨(R u24 Z1203 24),(R Z4596 u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2121 109),(R (R Z5070 u78 78) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2844 24),(R Z6066 u99 99),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z325 u39 39),Z4042,(R Z7560 u64 64),(R Z325 u39 39)⟩,⟨Z1393,(R Z4783 u127 127),Z1393,Z1393⟩,⟨(R (R Z2291 u76 76) u124 124),Z5223,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6360,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z531,(R (R Z4116 u12 12) u76 76),(R (R Z7781 u64 64) u99 99),Z531⟩,⟨(R Z1552 u78 78),(R (R (R Z4919 u12 12) u76 76) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2473,(R (R Z5409 u20 20) u124 124),Z2473,Z2473⟩,⟨Z3328,(R Z6566 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z927,(R Z4308 u20 20),Z927,Z927⟩,⟨Z1826,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1826,Z1826⟩,⟨(R Z2653 u20 20),Z5772,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3595,Z6715,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3858,(R (R Z7144 u64 64) u99 99),(R Z163 u12 12)⟩,⟨Z1278,Z4680,Z1278,Z1278⟩,⟨Z2174,(R Z5098 u78 78),Z2174,Z2174⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6100 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z347,(R (R Z4062 u12 12) u76 76),(R (R (R Z7611 u64 64) u83 83) u104 104),Z347⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z4812 u127 127),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2319 109),(R Z5312 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3073 u64 64),(R Z6400 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4156 u78 78) u102 102),(R Z7808 u104 104),(R Z563 u76 76)⟩,⟨(R u93 Z1591 93),(R (R (R Z4936 u12 12) u76 76) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R Z5477 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3378,(R Z6596 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R (R Z1037 u83 83) u88 88),(R Z4360 u124 124),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z1860,(R (R Z5006 u12 12) u76 76),Z1860,Z1860⟩,⟨Z2705,(R Z5871 u127 127),Z2705,Z2705⟩,⟨Z3645,(R Z6797 u99 99),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R Z6839 u99 99),(R u1 Z4 1)⟩,⟨Z1042,Z4374,Z1042,Z1042⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R (R Z5011 u12 12) u76 76) u127 127),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u113 Z2720 113),Z5962,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z173,Z3873,Z7165,Z173⟩,⟨(R u93 Z1293 93),(R Z4692 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,(R Z5103 u78 78),Z2180,Z2180⟩,⟨Z2916,(R Z6134 u99 99),Z2916,Z2916⟩⟩,⟨⟨Z360,(R (R Z4067 u12 12) u76 76),Z7690,Z360⟩,⟨Z1450,Z4822,Z1450,Z1450⟩,⟨(R u109 Z2324 109),(R Z5320 u20 20),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6416 u83 83) u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4180 u78 78) u124 124),(R (R Z7817 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1638 80),(R (R (R Z4941 u12 12) u20 20) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2521 113),(R Z5508 u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3395,(R Z6606 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R (R Z6862 u64 64) u104 104),(R u65 Z29 65)⟩,⟨Z1139,(R Z4459 u124 124),Z1139,Z1139⟩,⟨Z1950,(R (R Z5037 u12 12) u76 76),Z1950,Z1950⟩,⟨Z2771,Z6002,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3975 u12 12) u76 76),(R (R Z7323 u83 83) u99 99),(R u65 Z232 65)⟩,⟨Z1342,(R (R (R Z4735 u12 12) u20 20) u76 76),Z1342,Z1342⟩,⟨Z2219,(R (R Z5163 u78 78) u102 102),Z2219,Z2219⟩,⟨Z2962,Z6194,Z2962,Z2962⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4084 u12 12) u76 76),(R Z7734 u99 99),(R u1 Z420 1)⟩,⟨(R u93 Z1489 93),(R Z4872 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),(R Z5353 u20 20),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3207,Z6496,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z812 80),Z4216,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1730,(R (R Z4959 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u113 Z2553 113),(R Z5620 u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,Z6648,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z6993 u104 104),(R u65 Z62 65)⟩,⟨Z1164,Z4568,Z1164,Z1164⟩,⟨Z2048,(R (R (R Z5053 u12 12) u76 76) u127 127),Z2048,Z2048⟩,⟨(R u103 Z2816 103),Z6036,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z296 u102 102),Z4012,(R Z7533 u99 99),(R Z296 u102 102)⟩,⟨Z1364,(R Z4753 u78 78),Z1364,Z1364⟩,⟨Z2254,(R Z5206 u20 20),Z2254,Z2254⟩,⟨Z3002,(R Z6260 u99 99),Z3002,Z3002⟩⟩,⟨⟨Z505,(R (R Z4105 u12 12) u76 76),(R Z7758 u64 64),Z505⟩,⟨(R u29 Z1506 29),(R (R (R Z4907 u12 12) u76 76) u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,(R (R Z5386 u20 20) u102 102),Z2435,Z2435⟩,⟨(R Z3316 u124 124),Z6542,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z883,(R Z4266 u20 20),Z883,Z883⟩,⟨(R Z1788 u39 39),(R (R (R Z4976 u12 12) u76 76) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),Z5694,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3547,(R Z6688 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R Z7033 u64 64),(R u1 Z99 1)⟩,⟨(R u24 Z1211 24),(R (R Z4612 u102 102) u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2150,(R (R Z5078 u20 20) u78 78),Z2150,Z2150⟩,⟨(R u24 Z2853 24),Z6078,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z332,(R Z4048 u127 127),(R (R Z7588 u83 83) u99 99),Z332⟩,⟨Z1409,(R (R Z4790 u20 20) u102 102),Z1409,Z1409⟩,⟨(R u45 Z2298 45),(R Z5234 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3051 u127 127),Z6376,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z550,(R Z4122 u78 78),(R Z7789 u99 99),Z550⟩,⟨(R u29 Z1557 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R (R Z5417 u20 20) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R Z6574 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z934,Z4322,Z934,Z934⟩,⟨Z1831,(R (R (R Z4993 u12 12) u76 76) u102 102),Z1831,Z1831⟩,⟨Z2666,(R Z5788 u127 127),Z2666,Z2666⟩,⟨Z3616,(R Z6723 u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,Z6843,(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),Z4406,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1880 45),(R (R Z5017 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2737,Z5974,Z2737,Z2737⟩⟩,⟨⟨Z183,Z3877,(R (R Z7219 u83 83) u104 104),Z183⟩,⟨Z1310,Z4716,Z1310,Z1310⟩,⟨Z2185,(R Z5113 u78 78),Z2185,Z2185⟩,⟨(R u113 Z2933 113),Z6148,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4071 u12 12) u76 76),(R (R Z7704 u64 64) u99 99),(R u24 Z369 24)⟩,⟨(R (R Z1465 u76 76) u124 124),Z4831,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2329,(R Z5327 u20 20),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6426 u83 83),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z696,(R (R Z4186 u78 78) u127 127),Z7835,Z696⟩,⟨(R u80 Z1651 80),(R (R (R Z4946 u12 12) u20 20) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2525 49),Z5526,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3422,(R Z6616 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z6876,(R u65 Z34 65)⟩,⟨(R Z1144 u88 88),Z4492,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R (R Z5041 u12 12) u76 76) u127 127),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R Z2781 u102 102),Z6010,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z255,Z3983,Z7390,Z255⟩,⟨Z1347,(R (R Z4739 u12 12) u76 76),Z1347,Z1347⟩,⟨(R Z2237 u99 99),(R (R Z5190 u78 78) u124 124),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2982,Z6210,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4088 u12 12) u76 76) u102 102),(R (R Z7740 u64 64) u99 99),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),(R Z4886 u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R Z5361 u20 20),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3233 u64 64),(R Z6504 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4232,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨Z1736,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z5643,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3491,Z6658,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,(R (R Z7001 u99 99) u104 104),(R u65 Z66 65)⟩,⟨Z1194,(R Z4580 u124 124),Z1194,Z1194⟩,⟨(R Z2055 u39 39),(R (R Z5057 u20 20) u78 78),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2823 103),Z6048,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z300,Z4032,(R Z7541 u104 104),Z300⟩,⟨Z1374,(R Z4766 u78 78),Z1374,Z1374⟩,⟨(R Z2266 u12 12),Z5212,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3009,Z6278,Z3009,Z3009⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4109 u12 12) u76 76) u124 124),(R Z7767 u64 64),(R Z509 u76 76)⟩,⟨(R u29 Z1510 29),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5399 u20 20),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3320,Z6550,Z3320,Z3320⟩⟩,⟨⟨Z920,(R (R Z4277 u20 20) u102 102),Z920,Z920⟩,⟨Z1819,(R (R Z4980 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2612 113),(R Z5723 u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3572,(R Z6700 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R (R Z7106 u64 64) u83 83),(R u1 Z103 1)⟩,⟨(R u24 Z1221 24),Z4652,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2157,(R (R Z5086 u20 20) u78 78),Z2157,Z2157⟩,⟨Z2867,Z6086,Z2867,Z2867⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4054 u12 12) u76 76),(R (R (R Z7597 u83 83) u99 99) u104 104),(R u103 Z336 103)⟩,⟨Z1413,(R (R Z4798 u20 20) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z5270,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3060,Z6384,Z3060,Z3060⟩⟩,⟨⟨Z556,(R Z4130 u78 78),(R Z7800 u104 104),Z556⟩,⟨(R u29 Z1567 29),(R (R (R Z4928 u12 12) u76 76) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z5444,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3353,(R Z6582 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R Z960 u20 20),(R Z4336 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1835,(R (R Z4998 u12 12) u76 76),Z1835,Z1835⟩,⟨(R Z2675 u124 124),(R (R Z5806 u102 102) u127 127),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3632,(R Z6730 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z6850 u99 99),(R u65 Z21 65)⟩,⟨Z1091,Z4416,Z1091,Z1091⟩,⟨Z1936,(R (R (R Z5022 u12 12) u76 76) u102 102),Z1936,Z1936⟩,⟨Z2749,Z5986,Z2749,Z2749⟩⟩,⟨⟨Z190,Z3881,(R Z7262 u99 99),Z190⟩,⟨Z1322,(R Z4724 u124 124),Z1322,Z1322⟩,⟨Z2189,(R (R Z5137 u78 78) u127 127),Z2189,Z2189⟩,⟨Z2946,Z6164,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4075 u12 12) u76 76),(R Z7710 u104 104),(R u80 Z381 80)⟩,⟨(R u29 Z1472 29),Z4839,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),(R (R Z5331 u20 20) u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3181 u64 64),(R Z6434 u83 83),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4196,(R Z7847 u64 64),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4950 u12 12) u20 20) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z5531 u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3452,(R (R Z6626 u64 64) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R Z6951 u104 104),(R u1 Z38 1)⟩,⟨Z1148,Z4506,Z1148,Z1148⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5045 u12 12) u76 76),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R Z2785 u102 102),Z6018,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z263,Z3991,(R (R Z7500 u64 64) u83 83),Z263⟩,⟨Z1353,(R (R Z4744 u12 12) u76 76),Z1353,Z1353⟩,⟨(R Z2241 u99 99),(R Z5194 u20 20),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2992,Z6224,Z2992,Z2992⟩⟩,⟨⟨Z465,(R (R Z4097 u12 12) u76 76),(R Z7744 u104 104),Z465⟩,⟨(R u93 Z1497 93),(R Z4898 u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z5376 u20 20),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3304,Z6520,Z3304,Z3304⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z4246,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1754,(R (R Z4967 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R Z5663 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3498,Z6666,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R Z7009 u104 104),(R u65 Z70 65)⟩,⟨(R Z1198 u88 88),(R Z4587 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5061 u78 78),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z6060,Z2840,Z2840⟩⟩,⟨⟨Z321,Z4036,(R (R Z7545 u64 64) u104 104),Z321⟩,⟨Z1383,Z4772,Z1383,Z1383⟩,⟨Z2273,Z5220,Z2273,Z2273⟩,⟨Z3023,(R Z6292 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z524,(R (R Z4113 u12 12) u76 76),(R (R Z7772 u99 99) u104 104),Z524⟩,⟨(R u93 Z1531 93),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,(R (R Z5405 u20 20) u124 124),Z2467,Z2467⟩,⟨Z3325,Z6560,Z3325,Z3325⟩⟩,⟨⟨Z924,(R (R Z4302 u20 20) u124 124),Z924,Z924⟩,⟨Z1823,(R (R Z4985 u12 12) u76 76),Z1823,Z1823⟩,⟨(R Z2650 u20 20),(R (R Z5758 u102 102) u124 124),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3585,(R Z6710 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R Z7136 u64 64),(R u65 Z125 65)⟩,⟨(R u24 (R Z1226 u20 20) 24),(R Z4663 u124 124),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2170,(R Z5090 u78 78),Z2170,Z2170⟩,⟨(R Z2887 u104 104),Z6094,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4059 u12 12) u20 20) u76 76),(R (R Z7605 u83 83) u104 104),(R u103 Z344 103)⟩,⟨Z1426,(R Z4804 u102 102),Z1426,Z1426⟩,⟨(R u109 Z2316 109),(R Z5302 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,Z6392,Z3067,Z3067⟩⟩,⟨⟨(R Z560 u76 76),(R Z4151 u78 78),(R Z7804 u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1581 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R Z5474 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,(R Z6590 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z1031,Z4356,Z1031,Z1031⟩,⟨Z1839,(R (R Z5002 u12 12) u76 76),Z1839,Z1839⟩,⟨(R Z2680 u124 124),(R (R Z5851 u124 124) u127 127),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3641,(R Z6747 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R (R Z6855 u64 64) u99 99),(R u65 Z25 65)⟩,⟨(R u24 Z1111 24),Z4452,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1945,(R (R (R (R Z5026 u12 12) u76 76) u102 102) u124 124),Z1945,Z1945⟩,⟨Z2757,(R Z5994 u99 99),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z195 1),Z3885,Z7285,(R u1 Z195 1)⟩,⟨Z1330,(R Z4731 u127 127),Z1330,Z1330⟩,⟨Z2199,(R (R Z5154 u78 78) u124 124),Z2199,Z2199⟩,⟨Z2952,Z6180,Z2952,Z2952⟩⟩,⟨⟨Z406,(R (R Z4079 u12 12) u76 76),Z7725,Z406⟩,⟨(R u93 Z1485 93),Z4861,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R (R Z5339 u20 20) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3196,(R Z6444 u83 83),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z757 80),Z4206,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4954 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z5592,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,Z6634,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,Z6985,(R u1 Z42 1)⟩,⟨(R u24 Z1154 24),Z4538,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2044,(R (R Z5049 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2796,(R Z6026 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z276,Z3998,(R Z7523 u104 104),Z276⟩,⟨Z1357,(R (R (R Z4748 u12 12) u76 76) u124 124),Z1357,Z1357⟩,⟨Z2247,(R Z5198 u20 20),Z2247,Z2247⟩,⟨(R Z2996 u124 124),(R Z6244 u83 83),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z478,(R (R Z4101 u12 12) u76 76),Z7748,Z478⟩,⟨(R u29 Z1502 29),(R Z4903 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R Z5380 u20 20),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6534 u99 99),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4252 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1762,(R (R Z4972 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u49 Z2586 49),Z5670,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3505,Z6678,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R (R Z7015 u64 64) u104 104),(R u1 Z89 1)⟩,⟨(R u24 Z1204 24),(R Z4598 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2122 109),(R (R Z5072 u78 78) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,(R Z6068 u99 99),Z2846,Z2846⟩⟩,⟨⟨Z328,Z4043,(R Z7565 u64 64),Z328⟩,⟨Z1396,(R Z4784 u20 20),Z1396,Z1396⟩,⟨(R (R Z2292 u76 76) u124 124),Z5225,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6362,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4117 u12 12) u76 76) u127 127),(R Z7782 u99 99),(R Z533 u12 12)⟩,⟨Z1553,(R (R (R (R Z4920 u12 12) u76 76) u78 78) u127 127),Z1553,Z1553⟩,⟨(R u80 Z2474 80),(R (R Z5412 u20 20) u124 124),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3331,(R Z6568 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z929,(R (R Z4310 u20 20) u127 127),Z929,Z929⟩,⟨Z1827,(R (R Z4989 u12 12) u76 76),Z1827,Z1827⟩,⟨(R Z2654 u20 20),(R Z5776 u124 124),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3596,(R Z6718 u83 83),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R Z7145 u104 104),(R Z164 u20 20)⟩,⟨(R u93 Z1281 93),(R Z4682 u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2175,(R (R Z5099 u78 78) u124 124),Z2175,Z2175⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6118 u83 83),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z353,(R (R Z4063 u12 12) u76 76),(R (R Z7617 u64 64) u83 83),Z353⟩,⟨(R (R Z1439 u12 12) u20 20),Z4813,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2320 109),(R Z5314 u20 20),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3074 u64 64),(R Z6408 u83 83),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4163 u78 78),(R Z7810 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R (R (R Z4937 u12 12) u20 20) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),(R Z5479 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3384,(R (R Z6598 u64 64) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),Z4362,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1864,(R (R Z5007 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z5954,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3647,(R Z6798 u104 104),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R Z6840 u104 104),(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),Z4378,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u104 104),(R (R (R Z5012 u12 12) u76 76) u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2731,Z5964,Z2731,Z2731⟩⟩,⟨⟨Z174,Z3874,(R Z7169 u64 64),Z174⟩,⟨(R u93 Z1299 93),(R Z4700 u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,(R Z5110 u78 78),Z2182,Z2182⟩,⟨(R u113 Z2921 113),(R Z6136 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4068 u12 12) u76 76),(R Z7696 u64 64),(R u24 Z363 24)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4823 u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z5324 u20 20) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6418 u83 83) u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4182 u78 78),Z7825,(R Z693 u16 16)⟩,⟨(R u80 Z1642 80),(R (R (R Z4942 u12 12) u20 20) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2522,Z5509,Z2522,Z2522⟩,⟨Z3413,(R Z6608 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,Z6863,(R u65 Z30 65)⟩,⟨Z1140,(R Z4466 u127 127),Z1140,Z1140⟩,⟨(R u103 Z2019 103),(R (R Z5038 u12 12) u76 76),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2773,Z6004,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3976 u12 12) u76 76),(R Z7370 u104 104),(R u65 Z233 65)⟩,⟨Z1343,(R (R Z4736 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2222,(R (R (R Z5164 u78 78) u102 102) u127 127),Z2222,Z2222⟩,⟨Z2965,(R Z6198 u99 99),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4085 u12 12) u76 76) u102 102),(R Z7735 u99 99),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),(R (R Z4873 u102 102) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R Z5357 u20 20),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3208,(R Z6498 u99 99),Z3208,Z3208⟩⟩,⟨⟨(R u80 Z813 80),(R Z4218 u102 102),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1733,(R (R Z4960 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u113 Z2554 113),(R Z5635 u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3467,(R Z6652 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,Z6994,(R u65 Z63 65)⟩,⟨Z1167,Z4575,Z1167,Z1167⟩,⟨Z2049,(R (R (R Z5054 u12 12) u76 76) u124 124),Z2049,Z2049⟩,⟨Z2817,Z6038,Z2817,Z2817⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4016 u102 102),(R (R Z7538 u64 64) u99 99),(R (R Z297 u78 78) u102 102)⟩,⟨Z1368,(R Z4754 u78 78),Z1368,Z1368⟩,⟨Z2256,(R (R Z5207 u20 20) u127 127),Z2256,Z2256⟩,⟨Z3003,(R Z6264 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4106 u12 12) u76 76),Z7761,(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1507 29),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2440,(R (R (R Z5387 u20 20) u102 102) u124 124),Z2440,Z2440⟩,⟨Z3317,Z6544,Z3317,Z3317⟩⟩,⟨⟨(R Z904 u20 20),(R Z4273 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1789,(R (R Z4977 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z5697 u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3560,Z6692,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R Z7082 u83 83),(R u1 Z100 1)⟩,⟨(R u24 Z1215 24),(R Z4616 u102 102),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2151,(R (R (R Z5079 u20 20) u78 78) u102 102),Z2151,Z2151⟩,⟨(R u24 Z2856 24),Z6080,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u103 Z333 103),(R (R (R Z4050 u12 12) u76 76) u78 78),(R (R Z7589 u83 83) u104 104),(R u103 Z333 103)⟩,⟨(R Z1410 u83 83),(R Z4793 u20 20),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2299 45),Z5237,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3054,Z6378,Z3054,Z3054⟩⟩,⟨⟨Z551,(R Z4124 u78 78),(R Z7797 u104 104),Z551⟩,⟨(R u29 Z1564 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z5427,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3341,(R Z6576 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z957 u20 20),Z4326,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1832,(R (R Z4995 u12 12) u76 76),Z1832,Z1832⟩,⟨Z2667,(R Z5796 u102 102),Z2667,Z2667⟩,⟨Z3618,Z6724,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3679,(R Z6847 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),(R Z4410 u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2742,Z5976,Z2742,Z2742⟩⟩,⟨⟨Z186,Z3878,(R Z7224 u83 83),Z186⟩,⟨Z1311,(R Z4719 u127 127),Z1311,Z1311⟩,⟨Z2186,(R Z5128 u78 78),Z2186,Z2186⟩,⟨(R u113 Z2934 113),Z6150,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4072 u12 12) u76 76),(R Z7705 u104 104),(R u24 Z372 24)⟩,⟨(R u29 Z1468 29),(R Z4835 u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),(R Z5328 u20 20),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6428 u83 83),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,(R (R Z4188 u78 78) u127 127),(R Z7839 u64 64),Z724⟩,⟨(R Z1654 u88 88),(R (R (R Z4947 u12 12) u20 20) u76 76),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2526 49),Z5528,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3424,(R Z6618 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z6893 u104 104),Z35⟩,⟨(R Z1145 u88 88),(R Z4502 u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R Z5042 u12 12) u76 76),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2782,Z6012,Z2782,Z2782⟩⟩,⟨⟨Z256,Z3984,(R Z7397 u64 64),Z256⟩,⟨Z1348,(R (R Z4740 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2238,(R (R (R Z5191 u78 78) u124 124) u127 127),Z2238,Z2238⟩,⟨Z2989,Z6212,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4094 u12 12) u76 76),(R Z7741 u104 104),(R u65 Z452 65)⟩,⟨(R u93 Z1494 93),Z4887,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R (R Z5362 u20 20) u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3234 u64 64),Z6508,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4239,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1737,(R (R Z4964 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z5645,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3493,Z6660,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R Z7002 u99 99),(R u65 Z67 65)⟩,⟨(R (R Z1195 u83 83) u88 88),Z4583,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2083,(R Z5058 u78 78),Z2083,Z2083⟩,⟨(R u103 Z2829 103),(R Z6050 u83 83),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z308,Z4033,(R Z7542 u104 104),Z308⟩,⟨Z1376,(R (R Z4767 u78 78) u127 127),Z1376,Z1376⟩,⟨(R Z2268 u12 12),(R Z5213 u102 102),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3011,Z6280,Z3011,Z3011⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4110 u12 12) u76 76) u124 124),(R (R Z7769 u99 99) u104 104),(R Z510 u78 78)⟩,⟨(R u93 Z1527 93),(R (R (R (R Z4912 u12 12) u76 76) u78 78) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5400 u20 20) u124 124),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3321,Z6552,Z3321,Z3321⟩⟩,⟨⟨Z921,(R (R Z4280 u20 20) u102 102),Z921,Z921⟩,⟨Z1820,(R (R Z4981 u12 12) u76 76),Z1820,Z1820⟩,⟨(R (R Z2626 u83 83) u99 99),(R Z5740 u124 124),(R (R Z2626 u83 83) u99 99),(R (R Z2626 u83 83) u99 99)⟩,⟨Z3574,Z6704,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,Z7126,(R u1 Z104 1)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4656,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2159,(R (R (R Z5087 u20 20) u78 78) u127 127),Z2159,Z2159⟩,⟨Z2868,Z6088,Z2868,Z2868⟩⟩,⟨⟨Z340,(R (R Z4055 u12 12) u76 76),(R (R Z7598 u83 83) u99 99),Z340⟩,⟨Z1414,Z4799,Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z5275,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3061,Z6386,Z3061,Z3061⟩⟩,⟨⟨Z557,(R Z4132 u78 78),(R Z7801 u104 104),Z557⟩,⟨(R u29 Z1568 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),Z5452,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3355,(R Z6584 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z962,Z4346,Z962,Z962⟩,⟨Z1836,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1836,Z1836⟩,⟨(R Z2676 u124 124),(R (R Z5811 u102 102) u124 124),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3633,(R Z6739 u99 99),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,(R Z6851 u99 99),(R u65 Z22 65)⟩,⟨Z1095,Z4442,Z1095,Z1095⟩,⟨Z1937,(R (R (R Z5023 u12 12) u76 76) u102 102),Z1937,Z1937⟩,⟨Z2750,Z5988,Z2750,Z2750⟩⟩,⟨⟨(R Z191 u76 76),Z3882,(R Z7265 u104 104),(R Z191 u76 76)⟩,⟨Z1323,(R (R Z4726 u124 124) u127 127),Z1323,Z1323⟩,⟨Z2192,(R Z5146 u78 78),Z2192,Z2192⟩,⟨Z2947,(R Z6168 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4076 u12 12) u76 76),(R (R Z7711 u64 64) u104 104),(R u80 Z384 80)⟩,⟨(R u29 Z1477 29),(R Z4840 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R Z5335 u20 20),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3182 u64 64),(R Z6436 u83 83),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4199,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z4951 u12 12) u20 20) u76 76) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5555 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,(R (R Z6628 u64 64) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,Z6954,(R u1 Z39 1)⟩,⟨(R u24 Z1149 24),(R Z4510 u127 127),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2041,(R (R (R Z5046 u12 12) u76 76) u127 127),Z2041,Z2041⟩,⟨(R Z2786 u102 102),Z6020,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z265,Z3992,(R Z7514 u104 104),Z265⟩,⟨Z1354,(R (R Z4745 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2242,(R Z5195 u20 20),Z2242,Z2242⟩,⟨(R Z2993 u124 124),Z6228,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z466,(R (R Z4098 u12 12) u76 76),(R Z7745 u104 104),Z466⟩,⟨(R u93 Z1499 93),Z4899,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),(R Z5377 u20 20),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3305,Z6524,Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4247,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1759 u102 102),(R (R Z4968 u12 12) u76 76),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2577 49),Z5665,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3500,Z6668,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R Z7010 u104 104),(R u65 Z71 65)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z4588 u127 127),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u109 Z2115 109),(R Z5063 u78 78),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z6062,Z2841,Z2841⟩⟩,⟨⟨(R Z323 u39 39),(R Z4038 u124 124),Z7552,(R Z323 u39 39)⟩,⟨Z1390,(R Z4781 u124 124),Z1390,Z1390⟩,⟨Z2279,(R Z5221 u127 127),Z2279,Z2279⟩,⟨Z3041,(R Z6350 u83 83),Z3041,Z3041⟩⟩,⟨⟨Z525,(R (R Z4114 u12 12) u76 76),(R (R (R Z7775 u64 64) u99 99) u104 104),Z525⟩,⟨(R u93 Z1533 93),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2468 80),(R Z5406 u20 20),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3326,Z6562,Z3326,Z3326⟩⟩,⟨⟨Z925,(R (R Z4304 u20 20) u124 124),Z925,Z925⟩,⟨Z1824,(R (R Z4986 u12 12) u76 76),Z1824,Z1824⟩,⟨(R Z2651 u20 20),(R (R Z5760 u102 102) u127 127),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3589,(R Z6712 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z7138 u99 99),Z141⟩,⟨Z1254,(R Z4672 u127 127),Z1254,Z1254⟩,⟨Z2171,(R (R Z5093 u78 78) u102 102),Z2171,Z2171⟩,⟨(R (R Z2889 u88 88) u104 104),Z6096,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4060 u12 12) u20 20) u76 76),(R (R Z7607 u83 83) u104 104),(R u103 Z345 103)⟩,⟨(R (R Z1434 u12 12) u20 20),Z4809,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2317 109),(R Z5309 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3068,Z6396,Z3068,Z3068⟩⟩,⟨⟨(R Z561 u76 76),(R Z4152 u78 78),(R Z7806 u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1582 93),(R (R (R Z4934 u12 12) u76 76) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R Z5475 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,(R Z6592 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z1035,(R Z4358 u124 124),Z1035,Z1035⟩,⟨Z1858,(R (R (R Z5003 u12 12) u76 76) u102 102),Z1858,Z1858⟩,⟨Z2681,(R Z5859 u127 127),Z2681,Z2681⟩,⟨Z3642,(R Z6766 u83 83),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R Z6856 u104 104),(R u65 Z26 65)⟩,⟨Z1114,Z4455,Z1114,Z1114⟩,⟨Z1946,(R (R (R Z5027 u12 12) u76 76) u102 102),Z1946,Z1946⟩,⟨Z2762,(R Z5996 u99 99),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R Z7291 u64 64),(R u65 Z221 65)⟩,⟨Z1335,(R Z4732 u127 127),Z1335,Z1335⟩,⟨Z2209,(R (R Z5158 u78 78) u102 102),Z2209,Z2209⟩,⟨Z2958,(R Z6182 u83 83),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4080 u12 12) u76 76),(R Z7726 u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z4864,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R Z5342 u20 20),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3197,(R (R Z6446 u64 64) u83 83),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z758 80),Z4207,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1712,(R (R Z4955 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R Z5595 u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,Z6636,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,Z6987,(R u1 Z43 1)⟩,⟨(R u24 Z1155 24),(R Z4553 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2045,(R (R (R Z5050 u12 12) u76 76) u127 127),Z2045,Z2045⟩,⟨Z2802,(R Z6028 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z285,Z4006,Z7524,Z285⟩,⟨Z1358,(R (R Z4749 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2248,(R Z5201 u20 20),Z2248,Z2248⟩,⟨(R Z2998 u124 124),Z6252,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4102 u12 12) u76 76),Z7749,(R Z481 u12 12)⟩,⟨(R u29 Z1503 29),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5381 u20 20) u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6536 u99 99),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4254 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1763 u102 102),(R (R Z4973 u12 12) u76 76),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2587 49),(R Z5671 u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3506,Z6680,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3801,Z7017,(R u1 Z90 1)⟩,⟨(R u24 Z1205 24),(R Z4602 u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2128 109),(R (R Z5073 u20 20) u78 78),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u24 Z2847 24),(R Z6070 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z329,Z4044,(R Z7581 u83 83),Z329⟩,⟨Z1402,(R Z4787 u20 20),Z1402,Z1402⟩,⟨(R (R Z2293 u76 76) u124 124),Z5231,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6364,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4118 u12 12) u76 76) u127 127),(R Z7783 u99 99),(R Z534 u12 12)⟩,⟨(R u29 Z1554 29),(R (R (R Z4921 u12 12) u20 20) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2477 80),(R (R Z5414 u20 20) u127 127),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3333,(R (R Z6570 u99 99) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z931,(R (R Z4312 u20 20) u127 127),Z931,Z931⟩,⟨Z1828,(R (R (R Z4990 u12 12) u76 76) u127 127),Z1828,Z1828⟩,⟨Z2660,(R Z5785 u127 127),Z2660,Z2660⟩,⟨Z3613,Z6720,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3861,(R Z7148 u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1286 93),(R Z4684 u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,(R Z5100 u78 78),Z2176,Z2176⟩,⟨Z2893,(R Z6120 u83 83),Z2893,Z2893⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4064 u12 12) u76 76),(R Z7625 u83 83),(R u24 Z356 24)⟩,⟨Z1440,Z4814,Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R Z5316 u20 20),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3075 u64 64),(R Z6410 u83 83),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4176 u78 78),(R (R Z7811 u64 64) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1604 u127 127),(R (R (R Z4938 u12 12) u20 20) u76 76),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2517 113),(R (R Z5480 u102 102) u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3385,(R (R Z6600 u64 64) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R Z1039 u83 83),Z4364,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5008 u12 12) u76 76),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u113 Z2713 113),Z5956,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3649,(R (R Z6809 u83 83) u99 99),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,Z6841,(R u1 Z7 1)⟩,⟨(R u29 Z1057 29),Z4384,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,(R (R Z5014 u12 12) u76 76),Z1871,Z1871⟩,⟨Z2734,Z5966,Z2734,Z2734⟩⟩,⟨⟨Z177,Z3875,(R Z7180 u104 104),Z177⟩,⟨Z1304,(R Z4711 u124 124),Z1304,Z1304⟩,⟨Z2183,(R Z5111 u78 78),Z2183,Z2183⟩,⟨(R u113 Z2927 113),(R Z6138 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4069 u12 12) u76 76),(R (R Z7697 u99 99) u104 104),(R u24 Z365 24)⟩,⟨(R (R Z1463 u76 76) u124 124),Z4824,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2326 109),(R Z5325 u20 20),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6420 u83 83) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4183 u78 78),(R Z7826 u64 64),(R Z694 u16 16)⟩,⟨(R u80 Z1644 80),(R (R (R (R Z4943 u12 12) u20 20) u76 76) u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2523 49),(R Z5523 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3417,(R Z6610 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R Z6868 u64 64),(R u65 Z31 65)⟩,⟨(R Z1142 u88 88),Z4476,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2023 103),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2775,Z6006,Z2775,Z2775⟩⟩,⟨⟨Z244,(R Z3979 u78 78),(R (R Z7376 u64 64) u104 104),Z244⟩,⟨Z1344,(R (R Z4737 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2225,(R (R Z5175 u78 78) u124 124),Z2225,Z2225⟩,⟨Z2978,(R Z6200 u99 99),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4086 u12 12) u76 76) u102 102),(R Z7736 u99 99),(R u65 Z440 65)⟩,⟨(R u93 Z1491 93),(R Z4874 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z5358 u20 20),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3209,(R Z6500 u99 99),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z823 80),(R Z4220 u102 102),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1734,(R (R Z4961 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u113 Z2555 113),(R Z5640 u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3488,Z6654,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,Z6996,(R u65 Z64 65)⟩,⟨Z1174,Z4576,Z1174,Z1174⟩,⟨Z2050,(R (R (R (R Z5055 u12 12) u76 76) u124 124) u127 127),Z2050,Z2050⟩,⟨(R u103 Z2819 103),Z6040,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4026,(R Z7539 u104 104),(R (R Z298 u78 78) u102 102)⟩,⟨Z1369,(R Z4758 u78 78),Z1369,Z1369⟩,⟨Z2259,Z5208,Z2259,Z2259⟩,⟨Z3005,Z6268,Z3005,Z3005⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4107 u12 12) u76 76),(R Z7762 u64 64),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1508 29),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),(R (R Z5388 u20 20) u102 102),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3318,Z6546,Z3318,Z3318⟩⟩,⟨⟨(R Z906 u20 20),(R Z4274 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1791 u39 39),(R (R (R Z4978 u12 12) u76 76) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),(R Z5701 u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3564,Z6694,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,(R Z7087 u104 104),(R u1 Z101 1)⟩,⟨(R u24 Z1216 24),(R (R Z4618 u102 102) u127 127),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2152,(R (R Z5082 u20 20) u78 78),Z2152,Z2152⟩,⟨(R u24 Z2859 24),Z6082,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z334,(R (R (R Z4051 u12 12) u76 76) u78 78),(R Z7590 u83 83),Z334⟩,⟨(R Z1411 u83 83),(R Z4795 u20 20),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2303 45),(R Z5246 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3055,Z6380,Z3055,Z3055⟩⟩,⟨⟨Z554,(R (R Z4126 u20 20) u78 78),(R Z7798 u104 104),Z554⟩,⟨(R u29 Z1565 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z5429,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R Z6578 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R Z958 u20 20),Z4332,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1833,(R (R Z4996 u12 12) u76 76),Z1833,Z1833⟩,⟨Z2670,(R Z5800 u102 102),Z2670,Z2670⟩,⟨Z3619,Z6725,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R (R Z6848 u99 99) u104 104),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R Z4411 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5019 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2743,(R Z5978 u83 83),Z2743,Z2743⟩⟩,⟨⟨(R Z188 u76 76),Z3879,(R Z7240 u104 104),(R Z188 u76 76)⟩,⟨Z1317,(R Z4720 u127 127),Z1317,Z1317⟩,⟨Z2187,(R (R Z5129 u78 78) u102 102),Z2187,Z2187⟩,⟨(R u113 Z2939 113),Z6154,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4073 u12 12) u76 76),(R Z7706 u104 104),(R Z375 u16 16)⟩,⟨(R u29 Z1469 29),Z4836,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),(R Z5329 u20 20),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,(R Z6430 u83 83),Z3158,Z3158⟩⟩,⟨⟨(R Z745 u16 16),(R Z4191 u20 20),Z7844,(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4948 u12 12) u20 20) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R Z5529 u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3427,(R Z6620 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R Z6900 u64 64),(R u1 Z36 1)⟩,⟨Z1146,(R Z4503 u124 124),Z1146,Z1146⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5043 u12 12) u76 76),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2783 u102 102),Z6014,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z261,(R Z3988 u20 20),(R (R Z7493 u83 83) u104 104),Z261⟩,⟨Z1349,(R (R Z4741 u12 12) u76 76),Z1349,Z1349⟩,⟨(R Z2239 u99 99),(R (R Z5192 u78 78) u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2990,Z6216,Z2990,Z2990⟩⟩,⟨⟨Z455,(R (R Z4095 u12 12) u76 76),(R Z7742 u104 104),Z455⟩,⟨(R u93 Z1495 93),(R Z4888 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R (R Z5373 u20 20) u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3235 u64 64),Z6512,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4240,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1752,(R (R (R Z4965 u12 12) u76 76) u127 127),Z1752,Z1752⟩,⟨Z2574,(R (R Z5651 u124 124) u127 127),Z2574,Z2574⟩,⟨Z3495,Z6662,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R Z7003 u99 99),(R u65 Z68 65)⟩,⟨(R (R Z1196 u83 83) u88 88),Z4584,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u45 Z2084 45),(R Z5059 u78 78),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2832 103),(R Z6052 u83 83),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z314,Z4034,(R Z7543 u104 104),Z314⟩,⟨Z1380,Z4770,Z1380,Z1380⟩,⟨Z2269,Z5218,Z2269,Z2269⟩,⟨Z3012,Z6286,Z3012,Z3012⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z4111 u12 12) u76 76) u124 124),(R (R Z7770 u99 99) u104 104),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1528 93),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5401 u20 20),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3323,Z6556,Z3323,Z3323⟩⟩,⟨⟨Z922,(R Z4288 u20 20),Z922,Z922⟩,⟨Z1821,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1821,Z1821⟩,⟨Z2628,(R Z5752 u127 127),Z2628,Z2628⟩,⟨Z3575,(R Z6706 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7127 u64 64),(R u65 Z115 65)⟩,⟨(R u24 (R Z1224 u20 20) 24),Z4660,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2165,(R Z5088 u78 78),Z2165,Z2165⟩,⟨Z2871,Z6090,Z2871,Z2871⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4056 u12 12) u76 76),(R (R Z7599 u83 83) u99 99),(R u103 Z341 103)⟩,⟨Z1417,Z4801,Z1417,Z1417⟩,⟨(R u109 Z2314 109),(R Z5283 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3062,Z6388,Z3062,Z3062⟩⟩,⟨⟨Z558,(R Z4134 u78 78),(R (R Z7802 u64 64) u104 104),Z558⟩,⟨(R u29 Z1569 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2510 113),(R Z5453 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,(R Z6586 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z1029,Z4350,Z1029,Z1029⟩,⟨Z1837,(R (R Z5000 u12 12) u76 76),Z1837,Z1837⟩,⟨(R Z2678 u124 124),(R (R Z5813 u102 102) u127 127),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3635,(R Z6740 u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z6852 u99 99),(R u65 Z23 65)⟩,⟨(R u24 Z1107 24),Z4444,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1940,(R (R (R Z5024 u12 12) u76 76) u102 102),Z1940,Z1940⟩,⟨Z2751,Z5990,Z2751,Z2751⟩⟩,⟨⟨(R Z192 u76 76),Z3883,(R (R Z7271 u64 64) u104 104),(R Z192 u76 76)⟩,⟨Z1327,(R (R Z4728 u124 124) u127 127),Z1327,Z1327⟩,⟨Z2197,(R (R Z5148 u78 78) u102 102),Z2197,Z2197⟩,⟨Z2949,Z6172,Z2949,Z2949⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4077 u12 12) u76 76),Z7712,(R u80 Z390 80)⟩,⟨(R u29 Z1483 29),Z4845,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),(R (R Z5337 u20 20) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3183,(R Z6438 u83 83),Z3183,Z3183⟩⟩,⟨⟨Z750,Z4200,Z750,Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4952 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R Z5576 u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,Z6630,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z6958 u64 64),(R u1 Z40 1)⟩,⟨(R u24 Z1151 24),(R Z4512 u127 127),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2042,(R (R Z5047 u12 12) u76 76),Z2042,Z2042⟩,⟨Z2787,Z6022,Z2787,Z2787⟩⟩,⟨⟨Z267,Z3994,(R Z7521 u64 64),Z267⟩,⟨Z1355,(R (R Z4746 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2243,(R Z5196 u20 20),Z2243,Z2243⟩,⟨(R Z2994 u124 124),(R Z6232 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z476,(R (R Z4099 u12 12) u76 76),(R Z7746 u104 104),Z476⟩,⟨Z1500,(R Z4900 u127 127),Z1500,Z1500⟩,⟨(R u109 Z2409 109),(R Z5378 u20 20),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3306,Z6528,Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4248,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1760 u102 102),(R (R Z4969 u12 12) u76 76),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2578 49),Z5666,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3501,(R Z6672 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3797,(R Z7011 u104 104),Z87⟩,⟨(R Z1200 u83 83),(R Z4594 u102 102),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u109 Z2116 109),(R Z5069 u78 78),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,Z6064,Z2843,Z2843⟩⟩,⟨⟨(R Z324 u39 39),(R Z4040 u124 124),Z7559,(R Z324 u39 39)⟩,⟨Z1392,Z4782,Z1392,Z1392⟩,⟨(R Z2289 u124 124),Z5222,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3045,(R Z6352 u83 83),Z3045,Z3045⟩⟩,⟨⟨Z530,(R (R Z4115 u12 12) u76 76),(R Z7776 u99 99),Z530⟩,⟨(R u93 Z1535 93),(R (R (R (R Z4918 u12 12) u76 76) u78 78) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2471 80),(R (R Z5407 u20 20) u127 127),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3327,Z6564,Z3327,Z3327⟩⟩,⟨⟨Z926,(R Z4306 u20 20),Z926,Z926⟩,⟨Z1825,(R (R Z4987 u12 12) u76 76),Z1825,Z1825⟩,⟨(R Z2652 u20 20),(R Z5771 u124 124),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3591,Z6713,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3857,(R Z7139 u99 99),(R (R Z162 u12 12) u20 20)⟩,⟨(R u29 Z1255 29),Z4679,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2173,(R Z5096 u78 78),Z2173,Z2173⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6098 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4061 u12 12) u76 76),(R (R Z7608 u83 83) u104 104),(R u103 Z346 103)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4811,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2318 109),(R (R Z5311 u124 124) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3072,(R Z6398 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4154 u78 78) u102 102),(R (R Z7807 u64 64) u104 104),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R Z5476 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,(R Z6594 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),(R Z4359 u124 124),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1859,(R (R Z5005 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R (R Z5861 u124 124) u127 127),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3644,(R Z6770 u99 99),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R Z6857 u104 104),(R u65 Z27 65)⟩,⟨Z1128,Z4456,Z1128,Z1128⟩,⟨Z1947,(R (R (R (R Z5028 u12 12) u76 76) u102 102) u127 127),Z1947,Z1947⟩,⟨Z2764,(R Z5998 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3973 u12 12) u76 76),(R Z7312 u104 104),(R u65 Z226 65)⟩,⟨Z1337,(R (R (R Z4733 u12 12) u76 76) u78 78),Z1337,Z1337⟩,⟨Z2210,(R (R Z5159 u78 78) u102 102),Z2210,Z2210⟩,⟨Z2959,(R Z6184 u83 83),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4082 u12 12) u76 76),(R Z7731 u64 64),(R u1 Z414 1)⟩,⟨(R u93 Z1487 93),(R Z4865 u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R (R Z5343 u20 20) u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3198,(R (R Z6448 u64 64) u83 83),Z3198,Z3198⟩⟩,⟨⟨Z776,Z4208,Z776,Z776⟩,⟨Z1723,(R (R Z4956 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R Z5608 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,Z6640,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R Z6991 u64 64),(R u1 Z44 1)⟩,⟨(R u24 Z1158 24),(R Z4554 u102 102),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2046,(R (R (R Z5051 u12 12) u76 76) u124 124),Z2046,Z2046⟩,⟨Z2805,Z6030,Z2805,Z2805⟩⟩,⟨⟨(R Z294 u78 78),Z4010,(R (R Z7531 u99 99) u104 104),(R Z294 u78 78)⟩,⟨Z1359,(R (R (R Z4750 u12 12) u76 76) u127 127),Z1359,Z1359⟩,⟨Z2250,(R Z5204 u20 20),Z2250,Z2250⟩,⟨Z2999,Z6256,Z2999,Z2999⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4103 u12 12) u76 76),Z7750,(R Z483 u12 12)⟩,⟨(R u29 Z1504 29),(R (R (R (R Z4905 u12 12) u20 20) u76 76) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),(R (R Z5383 u20 20) u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6538 u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4256 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1773,(R (R Z4974 u12 12) u76 76),Z1773,Z1773⟩,⟨(R u49 Z2588 49),(R Z5674 u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3536,Z6682,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3803,(R Z7021 u64 64),(R u1 Z91 1)⟩,⟨(R u24 Z1209 24),(R Z4604 u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2136,(R (R Z5074 u20 20) u78 78),Z2136,Z2136⟩,⟨(R u24 Z2850 24),(R Z6072 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4046 u127 127),(R Z7586 u83 83),(R u103 Z330 103)⟩,⟨(R Z1407 u83 83),(R Z4788 u20 20),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5232 u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),(R Z6366 u99 99),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4119 u12 12) u76 76) u127 127),(R Z7785 u99 99),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2480 80),(R (R Z5415 u20 20) u124 124),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3335,(R (R Z6571 u99 99) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z932,Z4316,Z932,Z932⟩,⟨Z1829,(R (R Z4991 u12 12) u76 76),Z1829,Z1829⟩,⟨Z2661,(R Z5786 u124 124),Z2661,Z2661⟩,⟨Z3614,Z6721,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3866,(R (R Z7151 u64 64) u104 104),(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1287 93),Z4686,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,(R (R Z5101 u78 78) u127 127),Z2177,Z2177⟩,⟨(R u49 Z2895 49),Z6128,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z357,(R (R Z4065 u12 12) u76 76),(R (R Z7629 u64 64) u83 83),Z357⟩,⟨Z1441,Z4816,Z1441,Z1441⟩,⟨(R u109 Z2322 109),(R Z5317 u20 20),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),(R Z6412 u83 83),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4178 u78 78) u124 124),(R (R Z7814 u64 64) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,(R (R (R Z4939 u12 12) u20 20) u76 76),Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R Z5505 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3388,(R Z6602 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R Z4366 u127 127),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R (R Z5009 u12 12) u76 76) u124 124),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u113 Z2714 113),Z5958,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3651,(R Z6830 u99 99),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38393 ok38393)
