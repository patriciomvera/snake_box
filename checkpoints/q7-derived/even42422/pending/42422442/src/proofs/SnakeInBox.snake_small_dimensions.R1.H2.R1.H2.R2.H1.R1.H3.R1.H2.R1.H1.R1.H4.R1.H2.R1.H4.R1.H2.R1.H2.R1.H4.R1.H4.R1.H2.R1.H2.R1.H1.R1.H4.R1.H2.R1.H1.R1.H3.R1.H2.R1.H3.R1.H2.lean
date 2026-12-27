import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s14973 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 891803996086911014) (lf 1106053) (lf 1106053)) (lf 101717107957927) (lf 8929278100447367282850) (lf 123156980432992)) (node (node (lf 86321394720907) (lf 8560027918612425900046) (lf 86321394720907) (lf 86321394720907)) (lf 106115624304824) (lf 1675403390463148084) (lf 7896017197248293535772)) (node (node (lf 118209782145171) (lf 15570108504) (lf 118209782145171) (lf 118209782145171)) (lf 1044949476249731208) (lf 2105537) (lf 7896026217641687826484)) (node (lf 860199) (lf 9076798001593970114710) (lf 3416479) (lf 140747891343368))) (node (node (node (lf 4630683653) (lf 1062957274601717828) (lf 4630683653) (lf 4630683653)) (lf 31339772813337) (lf 7449927751) (lf 117657408553036)) (node (node (lf 114908697059465) (lf 101165136543766) (lf 114908697059465) (lf 114908697059465)) (lf 97926681115941660810297348) (lf 16577880247) (lf 7896161312436369653788)) (node (node (lf 48932092846089) (lf 8560118002699601379364) (lf 48932092846089) (lf 48932092846089)) (lf 1504262754050588686) (lf 3359007) (lf 1008911881861857334)) (node (lf 103915460010125) (lf 1810587) (lf 107214061928476) (lf 747682759824424974))) (node (node (node (lf 11208302727) (lf 1071984265065775208) (lf 11208302727) (lf 11208302727)) (lf 1548467) (lf 16040960235) (lf 810743600639279128)) (node (node (lf 86321931657363) (lf 101166210285606) (lf 86321931657363) (lf 86321931657363)) (lf 8486466154191170060422) (lf 17248886969) (lf 117660630483030)) (node (node (lf 1279072875734867980) (lf 8707908145663846449220) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 14430150867) (lf 3260743) (lf 139650862661708)) (node (lf 1071961176664260750) (lf 1843421) (lf 1144021519816441908) (lf 1071941933398343700))) (node (node (node (lf 110511187435657) (lf 1153030365385375752) (lf 110511187435657) (lf 110511187435657)) (lf 12685058205) (lf 139654017630382) (lf 1008911879848591384)) (node (node (lf 7822122132367603810436) (lf 130855037943876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 57729259970569) (lf 1720444884832075838) (lf 1008906383766847542)) (node (node (lf 125905692565637) (lf 140753461166168) (lf 125905692565637) (lf 125905692565637)) (lf 1098995421161226388) (lf 3539291) (lf 698136016694919176)) (node (lf 134702322573461) (lf 140752589668572) (lf 900803498022076440) (lf 15570526312)))) (node (node (node (node (lf 1138823) (lf 1062940781927301158) (lf 1138823) (lf 1138823)) (lf 101717107859607) (lf 15906709733) (lf 105565331259446)) (node (node (lf 95117487743109) (lf 101165002326036) (lf 95117487743109) (lf 95117487743109)) (lf 140750441922744) (lf 2007269) (lf 900825489059938332)) (node (node (lf 963870386017198226) (lf 2097240) (lf 963870386017198226) (lf 963870386017198226)) (lf 59928820162629) (lf 3482023) (lf 963875885453852724)) (node (lf 860197) (lf 48934106505241) (lf 3441023) (lf 738675560435449868))) (node (node (node (lf 13221568645) (lf 108862053744710) (lf 13221568645) (lf 13221568645)) (lf 101717107974297) (lf 16577798375) (lf 1144031962760986710)) (node (node (lf 114358941221000) (lf 135249997512726) (lf 114358941221000) (lf 114358941221000)) (lf 1026930679425286276) (lf 16577781975) (lf 116559910895700)) (node (node (lf 101715094462601) (lf 8781532975879558823974) (lf 101715094462601) (lf 101715094462601)) (lf 663629) (lf 3391797) (lf 954863182198439990)) (node (lf 1062952877763674276) (lf 1728715) (lf 1144021518205829148) (lf 936833944174329870))) (node (node (node (lf 13355835527) (lf 107761266884616) (lf 13355835527) (lf 13355835527)) (lf 1564843) (lf 15772246187) (lf 954858788715397144)) (node (node (lf 117108525670547) (lf 107764488110136) (lf 117108525670547) (lf 117108525670547)) (lf 48933166964805) (lf 140753864818872) (lf 116559775957068)) (node (node (lf 990895282651873428) (lf 1062958370959065158) (lf 990895282651873428) (lf 990895282651873428)) (lf 8929188018558074372242) (lf 3457359) (lf 1008923977160851542)) (node (lf 12282405043) (lf 1810589) (lf 13087801420) (lf 828747553654112278))) (node (node (node (lf 900803498022609030) (lf 8707908112678497615880) (lf 900803498022609030) (lf 900803498022609030)) (lf 1548445) (lf 909417) (lf 954846689524023320)) (node (node (lf 7822230220957885309060) (lf 114362497499206) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 128106595147973) (lf 1153061708850118878) (lf 116561118871636)) (node (lf 1026919682161262724) (lf 48934106587207) (lf 3440993) (lf 738675560167014408)) (node (lf 134702591025301) (lf 942181) (lf 105563586428956) (lf 16510050422)))) (node (node (node (node (lf 1204363) (lf 891813891691561016) (lf 1204363) (lf 1204363)) (lf 135802505322663) (lf 16443613413) (lf 116561118625876)) (node (node (lf 774698310208405636) (lf 135249863294996) (lf 774698310208405636) (lf 774698310208405636)) (lf 1614019) (lf 16443547829) (lf 1144019868938387484)) (node (node (lf 13745439023113) (lf 17181769832) (lf 13745439023113) (lf 13745439023113)) (lf 100344827939109294114947140) (lf 3195149) (lf 7822320306140008218676)) (node (lf 11745468587) (lf 12691760790363645214744) (lf 109964250185800) (lf 936833944040112140))) (node (node (node (lf 11074183301) (lf 114359611883600) (lf 11074183301) (lf 11074183301)) (lf 12416639129) (lf 16040911047) (lf 7895909108658213191704)) (node (node (lf 14161191059) (lf 91270471270436) (lf 14161191059) (lf 14161191059)) (lf 5839069255) (lf 9372058511608756486326) (lf 954862088592457780)) (node (node (lf 101165338640520) (lf 8707755023276515573828) (lf 101165338640520) (lf 101165338640520)) (lf 6510223437) (lf 3350935) (lf 109964048302152)) (node (lf 1062952877763625100) (lf 1810525) (lf 11544059980) (lf 1107970730014720014))) (node (node (node (lf 1122313) (lf 130851011411976) (lf 1122313) (lf 1122313)) (lf 1400987) (lf 130307833233580) (lf 7379508360984463310872)) (node (node (lf 99516071190661) (lf 130854232637496) (lf 99516071190661) (lf 99516071190661)) (lf 44535120453641) (lf 140753864851676) (lf 1144037462198173792)) (node (node (lf 19193643030) (lf 8781695123058330501190) (lf 19193643030) (lf 19193643030)) (lf 64327403610133) (lf 3490135) (lf 7896161336625625464904)) (node (lf 16308953267) (lf 1843297) (lf 139651064529022) (lf 1071941933532561430))) (node (node (node (lf 11476770955) (lf 1153035863212032012) (lf 11476770955) (lf 11476770955)) (lf 1040447) (lf 860241) (lf 9371900836136794882072)) (node (node (lf 47832447000599) (lf 130855172161606) (lf 47832447000599) (lf 47832447000599)) (lf 128107132035269) (lf 1148553160883421374) (lf 1144024268192858184)) (node (lf 1035927981531652258) (lf 65426781003847) (lf 3482023) (lf 891797947497889800)) (node (lf 9002857885867424759956) (lf 1876163) (lf 12886311056) (lf 90170356072484)))) (node (node (node (node (lf 872488965) (lf 891820488761327684) (lf 872488965) (lf 872488965)) (lf 9076653869361651826838) (lf 16443547813) (lf 109960827076680)) (node (node (lf 96216999387271) (lf 8560172037099036901396) (lf 96216999387271) (lf 96216999387271)) (lf 1613893) (lf 69826975031351) (lf 8265042150715703230492)) (node (node (lf 48932092846103) (lf 135256305746036) (lf 48932092846103) (lf 48932092846103)) (lf 5436399631) (lf 3375389) (lf 9371909858729212428340)) (node (lf 15772016811) (lf 1558312547454173258) (lf 954870333587488792) (lf 1098963530625744908))) (node (node (node (lf 4764917767) (lf 1107999867945271376) (lf 4764917767) (lf 4764917767)) (lf 516157) (lf 1908841) (lf 105564660236312)) (node (node (lf 29139004497941) (lf 127554355527716) (lf 29139004497941) (lf 29139004497941)) (lf 127007083520135) (lf 17249001657) (lf 1144014372453990454)) (node (node (lf 1269899) (lf 1062957271447437380) (lf 1269899) (lf 1269899)) (lf 15034097808) (lf 3227973) (lf 1144024269400817736)) (node (lf 131403384938639) (lf 6241820749) (lf 109962841055304) (lf 891797948303196180))) (node (node (node (lf 110511187370119) (lf 8781532959386884407304) (lf 110511187370119) (lf 110511187370119)) (lf 12953559213) (lf 140203773452463) (lf 900825488791502872)) (node (node (lf 117108525670533) (lf 114362363281476) (lf 117108525670533) (lf 117108525670533)) (lf 48933703852101) (lf 134156258083004) (lf 105565331505206)) (node (node (lf 1400995) (lf 140751447720016) (lf 1400995) (lf 1400995)) (lf 134704470204565) (lf 3342681) (lf 963886874261880908)) (node (lf 64324987297813) (lf 193520556802128) (lf 123158389325900) (lf 13154607172))) (node (node (node (lf 7453250302387237781643) (lf 114358739402766) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12819292335) (lf 16443662515) (lf 105564794486812)) (node (node (lf 118207768879251) (lf 127557308317776) (lf 118207768879251) (lf 118207768879251)) (lf 936859236700815496) (lf 17249067233) (lf 1008922876441264212)) (node (lf 2617548809) (lf 999917328870719638) (lf 3309943) (lf 1062934733338279944)) (node (lf 1499191) (lf 1892515) (lf 100067236249654) (lf 1107975678689460260))))) (node (node (node (node (node (lf 1138821) (lf 936839992360697894) (lf 1138821) (lf 1138821)) (lf 135802102669491) (lf 7047258181) (lf 139649654849662)) (node (node (lf 95117487743115) (lf 8781388847497343172622) (lf 95117487743115) (lf 95117487743115)) (lf 1153027620231151800) (lf 1675403389523623988) (lf 864791194482688028)) (node (node (lf 118209782145159) (lf 15838576728) (lf 118209782145159) (lf 118209782145159)) (lf 630859) (lf 17248821441) (lf 9371765743541136310324)) (node (lf 3825524745) (lf 53332287348821) (lf 3359103) (lf 698136016963354636))) (node (node (node (lf 9463472261) (lf 1071964473856475204) (lf 9463472261) (lf 9463472261)) (lf 3825655833) (lf 7986798663) (lf 139647641436236)) (node (node (lf 114908697043081) (lf 108861718052886) (lf 114908697043081) (lf 114908697043081)) (lf 125908377182341) (lf 17114783975) (lf 9371909845535072895004)) (node (node (lf 10330428896601853558792) (lf 882795692824231972) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1712209) (lf 3408159) (lf 1144019870683217974)) (node (lf 130304812884133) (lf 1827027) (lf 107212853313564) (lf 828747553117241358))) (node (node (node (lf 13355786375) (lf 81372987424776) (lf 13355786375) (lf 13355786375)) (lf 1548459) (lf 15906726091) (lf 819750799894036504)) (node (node (lf 99516071190675) (lf 127554489745446) (lf 99516071190675) (lf 99516071190675)) (lf 1035945575395639430) (lf 1153056760913526968) (lf 123158188621920)) (node (node (lf 10478164998020038557708) (lf 1153049061109858372) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 14295916691) (lf 3342663) (lf 963886881375436884)) (node (lf 1071961176664227982) (lf 15101304989) (lf 107215270101046) (lf 10403102742))) (node (node (node (lf 684626317392527492) (lf 1062924286098604040) (lf 684626317392527492) (lf 684626317392527492)) (lf 1548469) (lf 7449976937) (lf 1144019868669952024)) (node (node (lf 7822230220957885309074) (lf 134153572876356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 57730333810761) (lf 14093884496544902529086) (lf 1144014372588208182)) (node (node (lf 810742502000967812) (lf 1153051262549065832) (lf 810742502000967812) (lf 810742502000967812)) (lf 9003002017000365523092) (lf 3318163) (lf 698139315229851656)) (node (lf 103916265447589) (lf 140752589668560) (lf 954846693550620696) (lf 15838961772)))) (node (node (node (node (lf 1204359) (lf 1071947981182058534) (lf 1204359) (lf 1204359)) (lf 135802102669479) (lf 16443580645) (lf 1144014370574942262)) (node (node (lf 95118293082253) (lf 107762072190996) (lf 95118293082253) (lf 95118293082253)) (lf 140750441906360) (lf 2007253) (lf 105563585871900)) (node (node (lf 963870386017198214) (lf 129757942218856) (lf 963870386017198214) (lf 963870386017198214)) (lf 44535388872717) (lf 3178761) (lf 1008911881727639604)) (node (lf 466953) (lf 53332287332425) (lf 3473791) (lf 747682759690207244))) (node (node (node (lf 10000375941) (lf 1044943975603830854) (lf 10000375941) (lf 10000375941)) (lf 12416639157) (lf 15638257863) (lf 783712107270209560)) (node (node (lf 1543675923) (lf 17181098006) (lf 1543675923) (lf 1543675923)) (lf 8412670170696942895236) (lf 16577781943) (lf 123156980662368)) (node (node (lf 101715094446217) (lf 1062940778773020710) (lf 101715094446217) (lf 101715094446217)) (lf 794705) (lf 3424565) (lf 963870381587398710)) (node (lf 1062944631225090188) (lf 1728667) (lf 11678351523) (lf 85221681332238))) (node (node (node (lf 11208417415) (lf 108860778528776) (lf 11208417415) (lf 11208417415)) (lf 1564827) (lf 1941613) (lf 963865987970154520)) (node (node (lf 86321931657349) (lf 108863999754296) (lf 86321931657349) (lf 86321931657349)) (lf 57729259987013) (lf 1040507) (lf 123156845822028)) (node (node (lf 990895282651873420) (lf 1071965570348023878) (lf 990895282651873420) (lf 990895282651873420)) (lf 1744981) (lf 3391829) (lf 1144031965982212182)) (node (lf 12148170899) (lf 15101321431) (lf 116561320345684) (lf 891797948437413910))) (node (node (node (lf 900803498022609028) (lf 8781695088973470040072) (lf 900803498022609028) (lf 900803498022609028)) (lf 1564735) (lf 909393) (lf 963853888912982040)) (node (node (lf 1237015) (lf 13288276038) (lf 1237015) (lf 1237015)) (lf 128107132035271) (lf 1153061708850118846) (lf 117660630499414)) (node (lf 100617059360903) (lf 65426915254343) (lf 3514795) (lf 747682759421771784)) (node (lf 134702322458773) (lf 1892581) (lf 85771571265564) (lf 747687708499165220)))) (node (node (node (node (lf 1597579) (lf 936849887965347896) (lf 1597579) (lf 1597579)) (lf 7010591510958326464662) (lf 15906676933) (lf 117660630253654)) (node (node (lf 774704907278172292) (lf 17181081620) (lf 774704907278172292) (lf 774704907278172292)) (lf 1630403) (lf 16443416757) (lf 900805692481929244)) (node (node (lf 31337759301653) (lf 135255768875116) (lf 31337759301653) (lf 31337759301653)) (lf 100344237589254090412032012) (lf 3244301) (lf 9371846808334429126708)) (node (lf 11611234443) (lf 12691792317210304249880) (lf 123158389719136) (lf 1044920335097200652))) (node (node (node (lf 13221666949) (lf 1044949473161969744) (lf 13221666949) (lf 13221666949)) (lf 12953526453) (lf 16040911015) (lf 9371648634557661675544)) (node (node (lf 14161207443) (lf 101166076067876) (lf 14161207443) (lf 14161207443)) (lf 98531217821732469624815622) (lf 16577896681) (lf 1008905284121002036)) (node (node (lf 101165338624136) (lf 8781541999571487998020) (lf 101165338624136) (lf 101165338624136)) (lf 6510223433) (lf 3547567) (lf 954873085050912840)) (node (lf 131403384971431) (lf 6510321749) (lf 13087637580) (lf 10403086356))) (node (node (node (lf 9740205143286557491204) (lf 135249057988616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 855787295240175770) (lf 1957999) (lf 7896017195049270280216)) (node (node (lf 117108257235077) (lf 135252279214136) (lf 117108257235077) (lf 117108257235077)) (lf 57730333745223) (lf 140753864851644) (lf 105565197287476)) (node (node (lf 19193643022) (lf 1153049061244076102) (lf 19193643022) (lf 19193643022)) (lf 64327135043605) (lf 3211609) (lf 9371900862525073948744)) (node (lf 8929043885775664726162) (lf 1585320401323098192) (lf 109964249628744) (lf 11007123492))) (node (node (node (lf 13624254603) (lf 90169483231246) (lf 13624254603) (lf 13624254603)) (lf 12953575607) (lf 1657385143260479568) (lf 105564660269084)) (node (node (lf 5838921751) (lf 135253218738246) (lf 5838921751) (lf 5838921751)) (lf 114912455598217) (lf 2105599) (lf 116559910174796)) (node (lf 1035923583015338118) (lf 65426780905495) (lf 3277173) (lf 936833943771676680)) (node (lf 9002839869819446395028) (lf 1876131) (lf 11543904332) (lf 1044925283906158628)))) (node (node (node (node (lf 2483101701) (lf 936856485035114564) (lf 2483101701) (lf 2483101701)) (lf 9076653868811560468630) (lf 15369543845) (lf 954873081829687368)) (node (node (lf 79174434898054) (lf 891794095985967124) (lf 79174434898054) (lf 79174434898054)) (lf 46734412161093) (lf 13798700558169410289718) (lf 9371846795140289593372)) (node (node (lf 31337759285257) (lf 17181884534) (lf 31337759285257) (lf 31337759285257)) (lf 7449747471) (lf 3391773) (lf 900825490804768822)) (node (lf 8633859947400709554314) (lf 1827037) (lf 1008913529116033048) (lf 140747891376140))) (node (node (node (lf 4765048839) (lf 127553751547992) (lf 4765048839) (lf 4765048839)) (lf 1007677) (lf 15638257865) (lf 963864888458526744)) (node (node (lf 46731190542357) (lf 130852890460196) (lf 46731190542357) (lf 46731190542357)) (lf 1035945575462789314) (lf 16577798329) (lf 109964049088584)) (node (node (lf 1286173) (lf 1071964470836396100) (lf 1286173) (lf 1286173)) (lf 123159329702032) (lf 3260741) (lf 116561118134348)) (node (lf 855780147877691534) (lf 6241820701) (lf 123158389964896) (lf 936833944576983060))) (node (node (node (lf 84122371432581) (lf 1153029265873731592) (lf 84122371432581) (lf 84122371432581)) (lf 12953559197) (lf 139654017663206) (lf 105563317436440)) (node (node (lf 117110136348821) (lf 13154058308) (lf 117110136348821) (lf 117110136348821)) (lf 57729796874309) (lf 2089087) (lf 900819992709759030)) (node (node (lf 1466531) (lf 1153051260938453072) (lf 1466531) (lf 1466531)) (lf 1098999269653364932) (lf 3359067) (lf 1144030862041055308)) (node (lf 93089501971846011145191444) (lf 141302345490641) (lf 1144037463741677664) (lf 13288824902))) (node (node (node (lf 1155085) (lf 9530179598) (lf 1155085) (lf 1155085)) (lf 17114325175) (lf 16577880243) (lf 95667981221916)) (node (node (lf 100615582834823) (lf 130855843250256) (lf 100615582834823) (lf 100615582834823)) (lf 8560226109437932765320) (lf 17249067201) (lf 1144030865262624852)) (node (lf 7046750245) (lf 1108007568553951382) (lf 3449251) (lf 1071941932593037320)) (node (lf 65424633159703) (lf 1925315) (lf 12886327440) (lf 140748495478820))))) (node (node (node (node (node (lf 1204357) (lf 91269867700262) (lf 1204357) (lf 1204357)) (lf 105015777091751) (lf 7315693637) (lf 105565197041716)) (node (node (lf 95118293049483) (lf 1153049057485979662) (lf 95118293049483) (lf 95118293049483)) (lf 1153027620231151800) (lf 2007283) (lf 7896026204447548293148)) (node (node (lf 819738705199775878) (lf 15972810840) (lf 819738705199775878) (lf 819738705199775878)) (lf 128656485138570) (lf 17248821441) (lf 900825490670551092)) (node (lf 466981) (lf 48934106603545) (lf 3383707) (lf 698139315498287116))) (node (node (node (lf 10000343173) (lf 140750642962500) (lf 10000343173) (lf 10000343173)) (lf 3825639449) (lf 6912794663) (lf 1144030863249358932)) (node (node (lf 79724123619464) (lf 10067050518) (lf 79724123619464) (lf 79724123619464)) (lf 1026937276696404162) (lf 17114783959) (lf 100067236479030)) (node (node (lf 10330573028832560988180) (lf 8781532974780047196196) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 5436448841) (lf 3440927) (lf 7896107283534492270646)) (node (lf 130303739076749) (lf 1827019) (lf 954870333855924252) (lf 882790748645785614))) (node (node (node (lf 10134610055) (lf 82472499068936) (lf 10134610055) (lf 10134610055)) (lf 1548443) (lf 15906726059) (lf 105564794454040)) (node (node (lf 117108257235091) (lf 135251071254566) (lf 117108257235091) (lf 117108257235091)) (lf 1646665) (lf 140753999134904) (lf 139650863038590)) (node (node (lf 846763051944411276) (lf 8781713136357328388164) (lf 846763051944411276) (lf 846763051944411276)) (lf 16309215443) (lf 3391821) (lf 1008922877649223764)) (node (lf 8781505959233624260750) (lf 1810645) (lf 1008913531129298998) (lf 738675561106538518))) (node (node (node (lf 900799099506311300) (lf 1071931485487562760) (lf 900799099506311300) (lf 900799099506311300)) (lf 12684992669) (lf 909421) (lf 7822320290746845429784)) (node (node (lf 7822230218758660702340) (lf 135253084520516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 48933703852041) (lf 141304358953199) (lf 109964049104968)) (node (node (lf 1026919682631049378) (lf 1153052362060709992) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1098999269653250196) (lf 3375457) (lf 698140414741495816)) (node (lf 101716973625493) (lf 140752589652176) (lf 1143997877900525592) (lf 15973179502)))) (node (node (node (node (lf 1335431) (lf 140748629696550) (lf 1335431) (lf 1335431)) (lf 135802102669463) (lf 15638241477) (lf 109964048859208)) (node (node (lf 95118293049477) (lf 9932832788) (lf 95118293049477) (lf 95118293049477)) (lf 565315) (lf 2007221) (lf 963875883843239964)) (node (node (lf 963870385950048390) (lf 130857453863016) (lf 963870385950048390) (lf 963870385950048390)) (lf 59928820162573) (lf 3211529) (lf 1144019870549000244)) (node (lf 860217) (lf 53332287332377) (lf 3506559) (lf 882790748511567884))) (node (node (node (lf 11074117765) (lf 1071965573368102982) (lf 11074117765) (lf 11074117765)) (lf 106115288719513) (lf 15638257831) (lf 7379400274593406222360)) (node (node (lf 10134659219) (lf 1071939182068957206) (lf 10134659219) (lf 10134659219)) (lf 1026937276495052932) (lf 16577650871) (lf 139649655079038)) (node (node (lf 84122707067016) (lf 882806687940509752) (lf 84122707067016) (lf 84122707067016)) (lf 53331750395977) (lf 3424567) (lf 1144014369366573110)) (node (lf 1062952877763674252) (lf 1663131) (lf 13087654060) (lf 1044920335231418382))) (node (node (node (lf 13355901063) (lf 9127526408) (lf 13355901063) (lf 13355901063)) (lf 1466539) (lf 15906726061) (lf 1008901984243941400)) (node (node (lf 99516339658901) (lf 12348751928) (lf 99516339658901) (lf 99516339658901)) (lf 40136939708425) (lf 17248985325) (lf 1008922876307046484)) (node (node (lf 8117414155484147122316) (lf 140750776631366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 64327403610181) (lf 3424597) (lf 1144037463540351072)) (node (lf 16308936883) (lf 17114603743) (lf 117660831973462) (lf 936833944711200790))) (node (node (node (lf 1006739467) (lf 1153049057083326472) (lf 1006739467) (lf 1006739467)) (lf 516151) (lf 7315726417) (lf 1143997876692156440)) (node (node (lf 3691192343) (lf 127556637229126) (lf 3691192343) (lf 3691192343)) (lf 114912455614601) (lf 1153061708849987774) (lf 123158188638304)) (node (lf 127005875364007) (lf 48934106488855) (lf 3285391) (lf 828747552714588168)) (node (lf 6936804533563976614036) (lf 1925349) (lf 1144000076923781148) (lf 828752501791981604)))) (node (node (node (node (lf 1597587) (lf 1044936279022436408) (lf 1597587) (lf 1597587)) (lf 9076653869361651925142) (lf 15906676901) (lf 123158188392544)) (node (node (lf 1171471) (lf 7305793440084505690132) (lf 1171471) (lf 1171471)) (lf 1663171) (lf 16443416757) (lf 7822320292945868685340)) (node (node (lf 48929945346069) (lf 135255903092846) (lf 48929945346069) (lf 48929945346069)) (lf 100344827939109294114947084) (lf 3326231) (lf 963869282075770932)) (node (lf 15772000427) (lf 761931) (lf 107213927677976) (lf 1062934733606715404))) (node (node (node (lf 13221798021) (lf 1062963871671484496) (lf 13221798021) (lf 13221798021)) (lf 12416622745) (lf 16577781927) (lf 95669055586328)) (node (node (lf 7748434236364146507923) (lf 108862657576996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 127008023060679) (lf 16577896633) (lf 105565331488822)) (node (node (lf 1286299) (lf 1153030369411907652) (lf 1286299) (lf 1286299)) (lf 123709085524113) (lf 3178821) (lf 963880284305670216)) (node (lf 105015105872015) (lf 6510321741) (lf 116561320181844) (lf 747682760227078164))) (node (node (node (lf 84122371432583) (lf 17180983304) (lf 84122371432583) (lf 84122371432583)) (lf 4094074909) (lf 1040495) (lf 9371756720948718764056)) (node (node (lf 117110136316053) (lf 17181376568) (lf 117110136316053) (lf 117110136316053)) (lf 48933166964745) (lf 140753864720572) (lf 900818893198131252)) (node (node (lf 1351843) (lf 8781713137456840015942) (lf 1351843) (lf 1351843)) (lf 102762089264516544363790356) (lf 3277145) (lf 9371909869724328706120)) (node (lf 1482805) (lf 1585320401323098192) (lf 1144024269602144328) (lf 11141341222))) (node (node (node (lf 13624270987) (lf 107761669537806) (lf 13624270987) (lf 13624270987)) (lf 12953575599) (lf 7986913395) (lf 94568469594140)) (node (node (lf 84023517546404981246148614) (lf 17181491270) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 128106595131529) (lf 17249067233) (lf 139649654702156)) (node (lf 1035927981061849222) (lf 12618104419557713788950) (lf 3252619) (lf 85221278679048)) (node (lf 9002857884217955877012) (lf 1925351) (lf 117659288076374) (lf 1062939682415673380)))) (node (node (node (node (lf 4630585349) (lf 107762542116932) (lf 4630585349) (lf 4630585349)) (lf 1515577) (lf 7449944167) (lf 1008916277358231624)) (node (node (lf 95667109314694) (lf 8560181044298291658772) (lf 95667109314694) (lf 95667109314694)) (lf 97926090784102505085681668) (lf 17114783987) (lf 954848888547278876)) (node (node (lf 48929945329673) (lf 6789149506826970382372) (lf 48929945329673) (lf 48929945329673)) (lf 7449665551) (lf 3440925) (lf 105565330702390)) (node (lf 130303739125925) (lf 1810643) (lf 1144021517937393688) (lf 698139315632504846))) (node (node (node (lf 9597689991) (lf 130852286480472) (lf 9597689991) (lf 9597689991)) (lf 1007679) (lf 15638241481) (lf 1008900884732313624)) (node (node (lf 46732801155093) (lf 135250937036836) (lf 46732801155093) (lf 46732801155093)) (lf 963880284776317062) (lf 17248985321) (lf 12886310988)) (node (node (lf 1279072873654419468) (lf 1098986069003272260) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1728595) (lf 3162439) (lf 117660629778508)) (node (lf 1071961176664260774) (lf 6241755165) (lf 139651064381566) (lf 85222083985428))) (node (node (node (lf 110510650499205) (lf 8707754990291166740488) (lf 110510650499205) (lf 110510650499205)) (lf 1581245) (lf 131407344877742) (lf 954868684320047128)) (node (node (lf 117110136283269) (lf 127556503011396) (lf 117110136283269) (lf 117110136283269)) (lf 57730333745221) (lf 1720444884832141422) (lf 954863188238303286)) (node (node (lf 1351717) (lf 1062977062656868440) (lf 1351717) (lf 1351717)) (lf 990909030104334484) (lf 3391835) (lf 1144031961552699468)) (node (lf 93091568025198314593337364) (lf 141302345474257) (lf 95667713343512) (lf 13959913552))) (node (node (node (lf 1207006482449645572) (lf 135249460641806) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 17114325167) (lf 1108019665060905138) (lf 1008901984512376860)) (node (node (lf 118207768879239) (lf 135253889826896) (lf 118207768879239) (lf 118207768879239)) (lf 1044945627757707400) (lf 141304358772929) (lf 1144031964774252630)) (node (lf 466983) (lf 1108003719927611542) (lf 3187075) (lf 1098963530357309448)) (node (lf 93694038668630720082395158) (lf 1925283) (lf 116559910666324) (lf 828753601303609382))))) (node (node (node (node (node (lf 1597573) (lf 1044926383417786406) (lf 1597573) (lf 1597573)) (lf 135802505339063) (lf 7852564549) (lf 1144013271063314484)) (node (node (lf 86321394720901) (lf 82473304375316) (lf 86321394720901) (lf 86321394720901)) (lf 140750441922748) (lf 16443662517) (lf 9371765730346996776988)) (node (node (lf 963853893275631750) (lf 16509747288) (lf 963853893275631750) (lf 963853893275631750)) (lf 42336231399437) (lf 3285391) (lf 105565196484660)) (node (lf 303113) (lf 53332287348761) (lf 3408255) (lf 10403020812))) (node (node (node (lf 11074084997) (lf 936857584546742342) (lf 11074084997) (lf 11074084997)) (lf 106115288719541) (lf 16040927463) (lf 1008923973939626070)) (node (node (lf 114358941237388) (lf 130851950936086) (lf 114358941237388) (lf 114358941237388)) (lf 954873085387358340) (lf 17114783927) (lf 12886327468)) (node (node (lf 84122774184073) (lf 1062939679261392932) (lf 84122774184073) (lf 84122774184073)) (lf 6510223437) (lf 3490079) (lf 8265042165009354391606)) (node (lf 846771849111306380) (lf 1826971) (lf 1008913529384468508) (lf 891797947900542990))) (node (node (node (lf 11208351879) (lf 101164197019656) (lf 11208351879) (lf 11208351879)) (lf 1564851) (lf 16040943819) (lf 95667712786456)) (node (node (lf 99516339626131) (lf 17181229094) (lf 99516339626131) (lf 99516339626131)) (lf 44535120453701) (lf 135256306679992) (lf 109962706124872)) (node (node (lf 990878240020267148) (lf 1153052359644790852) (lf 990878240020267148) (lf 990878240020267148)) (lf 14430134419) (lf 3359055) (lf 1144030866470584404)) (node (lf 3691421747) (lf 14832803997) (lf 1144021519950659638) (lf 747682760361295894))) (node (node (node (lf 900803497552822404) (lf 140746615881736) (lf 900803497552822404) (lf 900803497552822404)) (lf 1548461) (lf 7449944145) (lf 9371846792941266337816)) (node (node (lf 7822230220957683957892) (lf 17181474884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 57730333745161) (lf 141304358887615) (lf 12886327372)) (node (node (lf 1026915284114751620) (lf 1153052362329145452) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1761367) (lf 3408225) (lf 10402988040)) (node (lf 134702591025317) (lf 843877) (lf 95667981778972) (lf 16375832692)))) (node (node (node (node (lf 1597575) (lf 882806692436803640) (lf 1597575) (lf 1597575)) (lf 135801968418983) (lf 15638241445) (lf 12886081612)) (node (node (lf 702640716170477700) (lf 134150351650836) (lf 702640716170477700) (lf 702640716170477700)) (lf 581699) (lf 16443547861) (lf 1008911880117026844)) (node (node (lf 1253401) (lf 135255500439656) (lf 1253401) (lf 1253401)) (lf 59928551661581) (lf 3326217) (lf 900818886621462580)) (node (lf 860169) (lf 53332287234073) (lf 13087637648) (lf 891797947766325260))) (node (node (node (lf 13221601413) (lf 1107994370387132486) (lf 13221601413) (lf 13221601413)) (lf 12953526455) (lf 16577847527) (lf 702645109854011416)) (node (node (lf 12013707411) (lf 140747555405846) (lf 12013707411) (lf 12013707411)) (lf 1630279) (lf 140204310192311) (lf 105565197271092)) (node (node (lf 101165338640532) (lf 8781532985775163473976) (lf 101165338640532) (lf 101165338640532)) (lf 5436448841) (lf 3506487) (lf 9371909859828724056118)) (node (lf 8707709974640019669132) (lf 999920077649821850) (lf 107214464712756) (lf 1071941932995690510))) (node (node (node (lf 13356032135) (lf 127552476479496) (lf 13356032135) (lf 13356032135)) (lf 1466523) (lf 15906676909) (lf 1144009973065302040)) (node (node (lf 117108525703317) (lf 127555697705016) (lf 117108525703317) (lf 117108525703317)) (lf 48933703852103) (lf 17248919773) (lf 1008923975818674262)) (node (node (lf 19193315342) (lf 8707908146763358076998) (lf 19193315342) (lf 19193315342)) (lf 48933972254741) (lf 3539285) (lf 954873077803089992)) (node (lf 12282388627) (lf 17114587351) (lf 123158390112352) (lf 1044920335768289302))) (node (node (node (lf 9597722763) (lf 135249326424076) (lf 9597722763) (lf 9597722763)) (lf 8523341879) (lf 893033) (lf 7896161310237346398232)) (node (node (lf 5838675991) (lf 129755660517446) (lf 5838675991) (lf 5838675991)) (lf 128106595147913) (lf 1153061708313116862) (lf 139650863054974)) (node (lf 819750800901554310) (lf 65426915254295) (lf 3457393) (lf 882790748243132424)) (node (lf 9002857885867424759972) (lf 1990885) (lf 11678351504) (lf 891802896575283236)))) (node (node (node (node (lf 7158066364012550996100) (lf 1071957876786708536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 9076626847213796245654) (lf 16443547845) (lf 139650862809214)) (node (node (lf 96216999387275) (lf 882786896731209748) (lf 96216999387275) (lf 96216999387275)) (lf 1728707) (lf 2023543) (lf 7896107269240841109532)) (node (node (lf 48929945346057) (lf 17181818990) (lf 48929945346057) (lf 48929945346057)) (lf 7449747527) (lf 3424537) (lf 7896161325630509187124)) (node (lf 11745452171) (lf 680011) (lf 107215269855256) (lf 1071941932861472780))) (node (node (node (lf 4764803079) (lf 1071971070926241872) (lf 4764803079) (lf 4764803079)) (lf 12953526425) (lf 15503777959) (lf 819749700382408728)) (node (node (lf 1220629) (lf 114360215797796) (lf 1220629) (lf 1220629)) (lf 118210990497927) (lf 17249001705) (lf 1008906383632629814)) (node (node (lf 1269907) (lf 1153035866970128452) (lf 1269907) (lf 1269907)) (lf 14027391120) (lf 3195205) (lf 1008916280579457096)) (node (lf 131404458746023) (lf 6510321693) (lf 123158389948512) (lf 828747553519894548))) (node (node (node (lf 110510650499207) (lf 8707745983091911983112) (lf 110510650499207) (lf 110510650499207)) (lf 12953559221) (lf 140203773485231) (lf 864791194214252568)) (node (node (lf 99516339626117) (lf 108864805060676) (lf 99516339626117) (lf 99516339626117)) (lf 57729259986953) (lf 140753327849660) (lf 1008905284255219764)) (node (node (lf 1368227) (lf 1153052359779008582) (lf 1368227) (lf 1368227)) (lf 102762974726248130400632852) (lf 3293529) (lf 9371954905720602493000)) (node (lf 64325255864357) (lf 193520556802136) (lf 116561319460940) (lf 12349300792))) (node (node (node (lf 13624500363) (lf 108861181181966) (lf 13624500363) (lf 13624500363)) (lf 17114341567) (lf 16577896691) (lf 1008900885000749084)) (node (node (lf 100615582834835) (lf 13959364688) (lf 100615582834835) (lf 100615582834835)) (lf 128107132035209) (lf 17249067201) (lf 963886880167477332)) (node (lf 319525) (lf 1108007568553951430) (lf 3277175) (lf 1044920334828765192)) (node (lf 9002857885867424645268) (lf 1892547) (lf 139649520631934) (lf 1071946881670430756)))) (node (node (node (node (lf 4630618117) (lf 1044942876092203076) (lf 4630618117) (lf 4630618117)) (lf 3825655861) (lf 7986815079) (lf 116557896908876)) (node (node (lf 79724190736521) (lf 1044916484390453268) (lf 79724190736521) (lf 79724190736521)) (lf 97926681079912863791333380) (lf 16577880279) (lf 963856087936237596)) (node (node (lf 48932092846101) (lf 8560036937906308562980) (lf 48932092846101) (lf 48932092846101)) (lf 1504262754050588742) (lf 3522845) (lf 963875885588070454)) (node (lf 130303739125901) (lf 1810635) (lf 107213927710748) (lf 698140415144149006))) (node (node (node (lf 10134560903) (lf 1062977065811017832) (lf 10134560903) (lf 10134560903)) (lf 1564861) (lf 128108541542600) (lf 1144008873553674264)) (node (node (lf 46732801187861) (lf 17181212708) (lf 46732801187861) (lf 46732801187861)) (lf 1035937878814244998) (lf 16443580601) (lf 116561118855252)) (node (node (lf 1279072875734867988) (lf 140750642413636) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 5839167571) (lf 3211591) (lf 123158187999308)) (node (lf 1071952929991475342) (lf 15101305045) (lf 1008913530995081268) (lf 1044920335634071572))) (node (node (node (lf 110511187370117) (lf 8781541966586139164680) (lf 110511187370117) (lf 110511187370117)) (lf 12685058221) (lf 139654017663150) (lf 963875883574804504)) (node (node (lf 6641530511650192507012) (lf 129755526299716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 48933166948361) (lf 1720444884832141374) (lf 963870387493060662)) (node (node (lf 99517413499013) (lf 140753058463832) (lf 99517413499013) (lf 99517413499013)) (lf 1098999269653364884) (lf 3490139) (lf 698134917183275016)) (node (lf 101716973740197) (lf 123709958095056) (lf 105563317993496) (lf 1269848))) (node (node (node (lf 1207006483456303108) (lf 17181032462) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 1144019871287656622) (lf 2007157) (lf 7379508363183486566428)) (node (node (lf 118209782161559) (lf 17181573200) (lf 118209782161559) (lf 118209782161559)) (lf 1044949476249747592) (lf 2105569) (lf 864791196093300788)) (node (lf 319497) (lf 1108007568553853078) (lf 3219847) (lf 1107970729612066824)) (node (lf 93696104730989123407855638) (lf 1990851) (lf 117659422294102) (lf 882796796832153638))))))
set_option maxRecDepth 524288 in
private def p14973 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18a24dc0430a2906e60dc853288eb00e42bc419f88ea0dfc24d85610a7501c60cf844500e110d621a8172833306642004359882213220cdc359055901c6038819a880b1014036801f00fa15d414f487387460d72233c8731416247423382ef1169220613d825288cf119c439458587821342233c585008622dc45d888108ce283444148bb808622dc18d82c3086222ea507c1e906b528065008246941b10c41614a0b863222da504c40705411c9607780ed0e49281e0148921881a0aa248eca0710e5157e2af892103022472503c9f70b0b161445b49f780860af24ecc04305391fbe3f783ae930f09e44c349d3881210fa48fc03f020d161618c88b48b03104c154457f884e10fc27c898a8af7020400b45778a0a01aa2b6c3c3028d15ae1d1835e8abf06340be891e8a6710cc0b942c1886e0b0214ec42b058102ae08a80aa851f00f44d84219851e0862146c28d05390ace14782b289c7132c27144df8996137a123c2dd048d147e299851e8a6315ac2af450f8a62143a295c57b0a5515762c0855c8a8b16042a2455b8b0a156a2b0c56d0aed14462bf8510873315841cc455b8ab60e622afc55f073115762ae839893370a4c4cd49d1852a27424e6c29113a5262613a898893970a444e549bb885a27224b5c13512d502d609b80b4833705640cd417382ae05ca0b8c15702e10c1614a8304828b04d40a24147826a051a0a6c135029905a60aa816882cb05540b2416782aa059a0b7c15702dd0a9e14882a6855b0a4415642c185260b020e9c15b03a50d2614b834882c705540b142a985220aa2152c2910549265602589f6848709ec4ec41b1852226ea0d5c1ab048606c21c9c37f132a0e4a123c021048d25fe0218889886226c22bec413140506de13c897e82eb01040ab857d086606cc0db817504030804129454b879e2732105c1570415100e2c0854a848f0a3420182468af30a3c2bc42a1851a0a82104c157041115e61b682b28413082444445638ace0f4a105c4350415139622084e48aa704ac2a9455988560afe1498043057d155e213843e8aa700940334537881227f207ac28d023e03d228ac29308560bbc15f436582ae22221b0c361073a0d9207ac34f00420e442a985570afe158c29b857905420fa424d40ab81560d3c07a83910a2a14c42ac42ab85220aaa502c3ed08b9280e148802f0551280629b834f0afe154c1c943f987ee0fe400b449d8882116c108c49d0801083e107821104a527fe0ab817493fb1104228420b841605d24fdc44108b9148e28d85228a7b14f429b49f9803a0dfa4fbc42d138d108e147842306d60aca1bfc28d080e0d34150437d86fa0e8c1bf49ab809e26aa4fac34106f5091e1a782a08433108c1b982b2842f085c1238218938b000408342bb85260aea4cdc049057d07de25284a7021107ce0fb824103e525be4b781509113013c4cd411b873609ec276410b8216222408e88cc8217046c090888c8213042c00581089143129c4e241139142223446681131149228645088890232221a450c11f022a2282103c3bf07bd080e103820304a527ce13c821293e302b408349ef815a03924f6c06f012127ae28283e287cb09d44d343e387ca0e6c1f145898b1214b62bd852c829704d40a5408f827204d404744e589ca116a4f4c1590326005a4f3c275050100ee147803b056515ce2b6857293cb055c21984008afb10cc02081728a7b15fc286450b8a7a15f428549e3832206ea2a6c57b0a990a7e146829e93c315f429e48c393c2230c0bb88b893c306240c088b093bf11740c8825293bb125426a49db815a03824ecc3cf095e13b24ebc26d01da05424eac3b307160f4a145c3c509161362074c4d509ae11dc208840081c7038c00280e885130554013841903ce05a2035c28b047e0a22034c06b000201a24e9c033054d2746223830489c30f6427089cf8b06159228bc57b0a2d273613e84f09397103415249c9881e10fa4e3c157041205d24e2c27b09d5270e0e882529383124c263455580660392283c5070aaa0e424dfc29102aa00d400b42e985d226da4dec191034d1ebe3d783ae9377106c01a82a893730bac4dbc42b136126d6057825280f304e403c49b38ada155215ec293057926c614982be935f10dc0de49a382ae268a4d5c2931355268e0ba842d086e0bf2290c9a30a4115c622981c08a9315c42a449ad8882116a4d5c437057d26a6056810492d70f0c4b549a7832207024d2c265019d268e2c28564934303140698016819f0f1c06742c385260b0a2bac5390a2715d4289499f84ba0a1a2a3c5850a8d26762bf8536933710dc0ba49998a36159a284c5090a9115462b585508a5f15442b5852e931f04d44c749978722265629b857f0aa5264e295857b0a39263e1e4898e932304e404d498f84d2052a485c90b08ca24324c6c1910379262e1f583ed08b515be284856e89bb132c22a84dc931309641404987843609340e2498582b2056c1294983832206b228dc5810a3514a62c0852893030a5414b83ae86eb0cfc1ba497f839225f60c8825f04a525ee13080cd12d1118606a813288bf117c1fa846092f3132c27045718ae2162a4bbc0fb026125d61a0835e92e71614290497182a625be2c685278ad6149a2c1c5850b0525b612b828092d709940a5414986560f62067c135019e05224b4c1350291) (q (ReplayFast.packedGroup 6 0x107e25b8780848f01f41288137048a04e4123841f0a6a26fc0d384748a6b0b14444853505ce0b8440e45358ee20b2c3b7441f848e107c17385348c7709441258139013a26bc4cd453588d220f223ac41313f9091e0c78246883f11a43bd4247848e1dd21bfc4ed08b5091e09b8139048e063c3b789bf03121da2159c0370565091e0c78246858704dc09a803101c1091e0c6875f0eda007c0c481810ed21dac161824706fe1d8c0f5877c8587082c3bf841f074e0eac29a89e108d21dec21989c70eca0dec23a82c30ee117ce22089e48a1704dc09a83a10756038450780de84330864088850a8b1f0fd422843f9826e04e41fc43f389160d7a184c30b0be501f603e87e283b308ac4ff407d87e6091412881ad0b1e18ec0ec8785005201f402e86c90f2a0c242f9479585ee2aca364c30f0be501f61d583a1005200941ae81d900fa0c3c36487990f7a1e5444487b88f330d3c3ef407d80521f62036c06d00f91e5616486c68f0b18ec3b347798fb60b2c3f041d98ebe00a4013802508de1e4c0ec84bd0f3507663c287890f1a09141d0824f07561e640fa836303b118ee3c3863b08de1f8231dc1870c750b963bc882705ca20a23bcc2d105aa20c2358c4c10ff518ee31d86b10ef212f43fd4779848a0e8426c46b1848a09440d683a1081e062c358816509b11ac60bf87fc8c77062c2c78427048a09440d68137027206e44ff863b137e28d44dd822b058a1e8c4078405861e101231dc42713fe091412881ad074e0eac3f6899504161f143fc87f106f60dbc08b82310c7507661a981d90d6116b604e87ae8b1f11943f243f3848a09440d685b107e6091412881ad026e092c09c830d0b5a07040de8157002e163c3bc84650f2d1de618788088b1f0a443ca87f510420c2c2c788350142061c3bc4809852211944114791827202722d8c137027216c21f9c809048a09440d68825026e04e41f98ab9061a0c2441f87eb0b63059c0aa83f1002d0c3609b81390b6216cc00b43098f220c34184878c8f231e44187881a9573094412581bb0b590fce1228251035a209409b8139137e0fcc55bcab505ea1fae3f58177030e1daa3f5c7eb02fe1da255acab5031206043f54ab58fe605dc40343f3827204dc148801707e60aa2558c4a506ed20fe05089909013091412881ad104a04dc09c8809107e005c0aa8ab0907f091412881ad104a202441f8ab182ee1fd241fc3f102cd209609b813902ae005c1f888250f2a20fc0b387f4907f0a4441083f1086616cc1858835031220fc0c3843f05ee1de2412c5b3104a2ac41d085b3104a091455a879a904b0a4412283a1061e11bc40f8825156b12f426c4ab388de207a558c46f0f2516b609b81390b5a2abe2d5801693bb03bc0a74507878a098c4ee442386d6141c211416583ce05920acc15902ae06ea556c3b708912aae4c7802b152d2aa60cb81c0862b0ed418a4aa786020be421582c2954b14841eb4aa3878e13fc2458aa08887110c1824aa184d2135254fc33f070a0d5a541c3c915052a5e1e48a96838712941e784ec837f070c12481be819b09840664a9d81fa04c254dc27d09dd25ee1e1897a953313fc1f14a9784d225a254ac23714cb140414244fd89fa09741e08a6509a908b612e850304592a4e12e84d692f309c44bc4a91879a0f82547c27709ee0a12066c0cd028911ee23d8a2a8ae302542b84a8d84660a12545c4a709d92a261df8a46950f160c535c26f14d52a1612e850114952a0e13484d6819f09a4067431586060c52527c4ff149d2a0620889fc94ff08dc2bb4a7d8a0201aa53dc58314f129de0448a7694f309c45354a778106005a53ac48b0b1129ce20982aa88e70ca4239458984ce13fc1e084d489bf12640ff858909bd0c46181831094df0f0c5374a71879a13d41f04a6f92d625a401580850182005a536c52d0a4929a61328a688a9f147c2a74a6b88aa25e2534c3c31479299e20a816894cb09dc1e68285096a13b2531c259149529861a0837894bf022c4c74a5d8782291a520c33707c5029e05380a9034e00f45204a5b84e608bc1404a5984e608bc1424a5784ba292a2a4c549063d295603d815d034d112605c813e864325e42a4832080ef06b403b84490609294e1a0835a94a308cc0354a4f891a1352298c5310b19293624584d4949709d41434a498932137a523c3cb07c1050e05f8142948b0efc1f04a439316155a520c02700cd15462a8858c947f0c141d74a3d8116052a51dc35b147300cc2c0496d84e6089c4b64a3781d6125c10a4a35881e0592519c04d057928c611b806a845b09cc116828493e3049c4f84997823e0d3c0108997054128be2078a2d804e059a4ecc2ef13b128ae05781d294530f342764a2780922222504c353141128961b3810c8373011c0dc4a1d80622872511c47903a5271e02589c683d700c420c81eb02d1288601782a68837106c01a82ac943f10341788a028aeb00d42ba4a1d881e07940b44a1b809e0ba250cc04d136d28562158a14942f072410a4a1585d6266a285c50b00a5058e0f18162942710640b44a11839209e410a4a0d87360dea505c25f1305247607c80b4917700fc09480669107009c02085748af3103c0b341a187460f7a0b1c1a102c515d6216840f0ac327fc0b98169036e059a299c1150a2b11d41b685078a0e1502264c03f0252) (ReplayFast.packedGroup 6 0xe9c125840905ee10fc213842d08520fe42788027034e094412581bd0d5a11543fb81771015014e1a580bb05861eea01bc3191055007601b801d086601f422083a7049614d44ff401d80a6007441b84691065007600c803702ae04dc09c801d004e005c14980f4803b006401b805302ae086403e8251048a069c123801d086e0574146830900ba26c2146c3f31045007600e828d06160c2402e86c7058e0b6c415428d87ce2062123c137027201fc00b419f804e16c2029c251049600dc216801902e6070402980f58fba1f6c18b87e480db1f4c0c287d680a70bbc1474037833e092c12881bb048a00dc0d385ab00a600dc00c821900da0b1455a83ad074e0e841d589b701e9086609b8139052200a400b406d80da09440298245006e069c00c83ad074e0e841d58ab504320bbc07ac0f51001086655a83ad074e0e841d589b705d603d60bb87ee80db00dc3c581770f11014e3ee819f00a6092c128819f037603d41228037034e1f7400c8219048e01b4185830d0d8e01741844247849609440dd8219026e04e40148017156e16e210cc13702720b1c0368029155d067e01b819f156a01f41228251006e069c29b419f84a2092c211415d88e21e4a07ac24504a200dc0d3807d00ff0fc41fd845080db0c643d2405386321e0a01bc7dd00321e1c09c813702aa009c00b89bf0fb20e841d5830b0faa06040be87e10fae28741ae87df0f660d3c2eb401b88b61304276401984a2092c09c80f5033e00644138475106e006c0de809d063a1ea200dc0f500321dcc0cf88270036091c1688037026e04e40c3818b116e204c4df8a1d132a082c40d87bb0f9a20e4166821880330ca400c401d80a61e3a00dc1370272006c4df801c803301f412380f5033e0b4400c807f0ed201b421381550812110422d824f07560cac3c084cd09ca13d423e85d9080101fe122825102ba069c00c807d048e03d40cf82d10a6e01b63b883170ef5006607a819f05ca03d4123819f05a204dc09c801902fe061c3c5841f0f11014e18b87968033061c07a8247033e0b4403e83ad04a209141d383a1075600640d387ef062e0bea00cc0f5048e067c1688019027204dc4df817f0566200200cc0f5027204dc4df8019048e067c1688037053e14fc2a1899d0a22143c036807f00a605fc0c5810f062e0dfc146834b01760b0c174437f90460dfc3d242e985d21ed40dc879c853f03d4123819f05a201f40c5829e86ff06e43ff429f853e11ac1d3824b062e0c642868441084e130425d837e8a1b0eb412883a704960e841d58139037a16b2235c139026e107e4df82b287cf0c5c41142b385f226ea14fc037003205fc3fe846b0a1a014c14f85390a26107a14fc10f027204dc4df880f053e0a341f3834b05660b0c1b387b7020e04443e4446b8a22107e03687a303720c5c40b42fb8a6e1fda174c7f7102e28743e042d18f261ddc419882b065200dc1688019026e04d409c81870fe605544df82fb103e1a4c36385d3002e00c40af87bf0e1e02e405f80530a7a0a320cfc247033e1f82104c48509a9067e0cf807d04121024149844113ca093c1d5836509420a76242847c8413067c07a83a707560ba420f820904160dec553829c883f107c07a846b0316204a235c41f08d61bde0c588168c3f12ec1bd441f81ea1dcc235877a833f107c3b580f50ee61d7c0cf842b00fa0a4c128813704960e841d5813902fa1fac3b68155137e28743b7876306ba1dd4185834f084206f437944218812093c1d58441080212fc25d847c883f067c07a813707420eac09c817f03161fac3c588030ffa26fc50e87ff06ba1ed4402830b069e02a430f43f388d6206a175c8030ffe0c2c363419f848e1ddc0bf880681eb091c07a87e082cb062c40a40f588ea01f41288245081205940d383f30ebe1bdc17587710ef6108409c8137137e1dbc00f825104960c743ba87610f2206f44ff81f901ea107c3bf40f5887e0b141b5819f0efa12fc0f5876d01ea1d8a37bc139026e26fc128824b085a10ac21483f9037a00c43b1877f0ee21dbc1d383a107561dd41bb835d069e0dac37b43f387e611d43ca842d08561e323cac3f304a211d412581c100fa102417581730f1b05fc3c2c80b10020c743d042eb85d610fa1f9c24504a205940d3847504960fcc16289bb084706f43c8401d803200743c643f3827204dc122825102ca069c4df84750fb200741f984230a7e26740c587d7097e28743c287e688471f9450a87db084204dc1598367020e1f0c1b687de87e728543ed8037027204dc4df87d9003a0944125810f00a614344ce809d037a26ec4d187df046227e409981eb0fcd0d4e1a7842282cb09141d083f309aa13041f9807d06a605943cc86a88f0b28244fc87bc87e701f41a9816508ea094412583f30f2206f43ca84bf0d53061c0c587ec87e702941d3807d099a0e841f0833886a710241d083ab05e228e41f982a482cb11d403e876f0812094412583a107561e143ca81bd0f36059450e877d0ec60d8c1a986a88f371e042668799848a093c51a85b1006207c23cac245049e10b451a85b113fe1234018822b03e11e163b48765848a0e840c2876d0d93130425f84d48037006c00c87888a6b116c2798a8a88eb091c3f0842700fa11041d3824b08ea0dfc213807d088213cc22d4475848a0e8425b84b309a9))) (q (ReplayFast.packedGroup 6 0x7e2108c4570421038600080e082cf276c0b3441983e200c40f743fd8012000404843f984e205421f9c263092a0f1426c415384e2054a1f3c453012a06fa0feca6d03f90dd64bc827112e1059e0f6837502cd0eb624c84e286c70d8c0cd43ab891a13cc0cd43998a4a145c09240db89260f1c06d42eb84e20baa1bfc27b15150dd60f6841903e10d9605b8a9681b7036c4ba41238a4a145c091436383d22a5a18dc3bb017604fa0bdc17b1181077e12f81df06350d16156841b005e069a0e6c345093e121c0e6435384e225bc4bc42138392084a18dc19d04a5018e12f80d7011a0512011c02300c50c5613881d901e625ba186c903120a118c480430b808227fa0fac27d03e90c261c28374860f03b40ff41f3895e13c206ac49301aa07ca0fac45908ae07d208dc4f3094e046c26a42fb873a0de2179c36506f90bbe07e82b706f90bae4b9858309ba28dc0a842e992f215c40a942e580f6112c50542d1832a094a032c03d00c90b0e09b81cb12f90b0621e8491098d057e0af80d103e5031e06380d7002d01b619f806c85670fac50241cd839a11f214fc1ef03e200c40b3428f894a152a146c1cb002d07d612f897d130a07342004199930a066412941af835e07d2127c02f0559092e19c88fe848f01040b7421983be094a108c459080108360798150841703541b041af849a06ba0fdc2dd140107e612e8a9483cb0c9c18a41e184aa11220ecc26f149101a61318068838b097454741bd804228220d2c03f13e1068e1328a3c833f0f045384163805a058a027c1e1009d00e620b803883370f24550417185ea281a0b2ca79139e05220aec3b506620f620a6c1b10afa069a07ac14b1556024206cc0d9029903361328a6e8157022c06640a7876e0f5a04fc0ef02a1023e26583d909c21594229897307ca02540a9407f87060dd2036c30307720e62034c48d09a5015e25284c480a7128c108404f815e288a025c4150346059a01cc0330335007617a85588037023c00c400d8fc6003400d80f50096007400c804f001a006c0258415003a0064000803902d2079c07a8047001e063c3d6882b082a09141d0824f07560c7442084410866279423e84e509a9012e0c781870fe5006e00d87668073063c0b2400d881200e40aa801d0032003c0068429093a006c3b3804b0dee006c01c801d0ece012c00c8053009e01a4023831d00ad01a60c5881080af062c3d1404b8976003602b801b007200743b38019009601340228053001a1e3202bc05700361d9c216805309820a3202bc039003a0064000840902d2006c3b3805709820034115828d04a2092c02381c102e1015e2048039003a00640008169001e006c3b3815504a2092c12783ab042a014c023817103821104200848708f9014e0bf807e803b00b400e4039803600e43b4801b0ec900e60c386b10d5100de0938062803b10540d28166803700743ea804100360064053806c803b006c0be87d680370e9c1d5801b021e04ac0948069003a055c105821906f600dc02982c102ba1f0c3ed87df0f661f643f4803906a5014e0ab8219025204ac09b8139058a017c1fc801713fe0a4c0fc87c30fb61ecc01c87d90fbe0db40554037885a08c44ff401d803604a41d383ab003a06f430f89d8803b01a400e8991013e006200ec069003604a40de803700be00741fc83a707560de4128824b049e06ec22e84bb0436014c2608057101900de01b805b07f2274a01bc03700c901a600d8129007a010402181bd074e0eac1bc82510496093c00684bb038a086c029878500af015c417882903f60dbc36f40578fca0c743d587b106da07ec36f40538f3e015c3e5401b8036014c01e8041008600fc3e3879f0f9606040344053803604dc00c802300ce0fe4053819f0f86041c082820d00a5067e55a89c70f8a06243e740a7834a067a034c7cf001a015e18e87d080a70e9c1d582ef06ed006e00d8001006f008c00c401d826e04e41fd83fd002d006e029828f00ae006c01e8041008603ac1d383ab006d006e02b8053051e03ac1d383ab00ce018c00e809f00362ad4177803786f2142c14f817708cd006e1fc80eb04a204dc1d3824b075604e40ab820b02e6005c0e0829307f60e042338189003600da02bc053051e015c033821902ae2ada02bc0eb074e0eac01e804100862ad400684bb0702119c0bb8803048e1e82029c28f082a0a240b4816703ca069400c804100a606f41d083ab05ea0d7c5394053834a006401e80430496094402081bb03ca0a2409a83a107560d8c053800d00d2015c2f385fd0bba076402940a7803201040de406984a209140538068851f0a3c0518019008209141d086c903790a3e02e80eb074e0e841d5806900c60bdc176804106f2142c1ae829f0302207c3df882b051e20ea14fc3ab07420d741d380eb06f2201440087ff0f6a0a3e1b6834f022a19ba04ec00101390a360bf880c83b30764123c31b063220b20ecc3ad074e0e841d587a90f5e0c5c3d340378f5a00dc41941bd8fc206043ea40f582fe063c403407f83161ff2006c00d001e109c210407d860e156a02ec41300520bcc154401980ba00640aa81571569006600c807d01ea062401387d280fb03d409c8137002e06040c683f107f201f4128824500fe069c0b487d703b21f520aec7790fb103d63f0805d803a006403e8251048a) (q (ReplayFast.packedGroup 6 0x15944b98007011e16744eb85210b8e25b42e042818b0629e42de41a387ee026c00d8591020a001c2d4808f0b41026e0078007003616441d883b7076a068c2d14013876e0592007c2810026003c04d801b0b220cac149833910f223ec18e88e880d303b4261400789ea024c00d8591000e16541c685b4800f006c2c8829507f60fc4228859b0126001c19183d50ace146c03485af08b6167a034c50100d1116e29084230b310a561fd83f1079216ea0bdc55f030a05ea148c27709d5024e11b8a7c800f0fdc1fd83f108a21404003829100262a0c4ad8093052a16ca1fbc01b0656164214bc01b0b2104f61c6813c85030fec1fb810508b507e612d8280820b006c2c88015801e07e400a85bf020a0a5c28885970b9a169c1c3832b0b8516fe28881f904f613cc0e185be8b8725cc2b283d5076a17222dfc015001e041c2cb85cd070303bc455429785260a5c1e784a50701169e4eb85c28a2313ec28845a589f629620fcc5a504ee07e22d2c50d0b961b1c2e6838309e624222cdc3b707661692199c3310665164e1c380ef0431134e05f859a892702f4269420b8926082a2a7c4230a9e0d5a2c8c5930b22169c2e783fb07e20f2452f85bb88a217e22dbc29b11b116462c885ce8a47148c211459b86a222322c8c5bb0b22176c27d8a630b6d164628085910b7e01ac10e8237045e166c09185c48b2308cc12b89e70b750c66166884e861f0f141ae4295926e0c3c43841e58ace15140f242058ace1514188413d817604f200dc4ff07c6081400d8a9907821b2437885908037003c003801a840b0cd436483fb07ee0f040cf85d508b6115410289170fca0a52102c6c90baa11541fd83f708b60f7c1d38205063223ea379c27513c51b26379870f05a61bdc14886c911b91c3e14886f70526235a37bc6f305920b7414986c911d91bce14988eb058a0fdc1f8843f0522240416588da8a1b122c14882970a191b1e1e786c6898709b42614375862e2452102c2050baa0fec1fb829308b6115447843198baa0c6418b83748de30fec1fb820508b60cd4149800f00260a5447a8917063a026c43f4295852a0a5c1ed86df87ba0eba364c2c507ee0fc421f46c785260a5c5584205879a2602100c2050401008e05180228b1f110422281c08aa70fac2c7436d8082154a1b5c36b11460dbc479436b86da0dac454435186a2222c1a6888e86a30d441a788e28d630c6443e461b8782186a01bc03f006d1ab608c85148d5311543784391823e0e4230dc25d0c3515ce13183c1149d134e07689d704420e62259c4b309a621821f4c57307d11a7601982a889a724d416f894c896712cc43382cd127d12ce16482d510b500ee212803a83af1a74269840d0812103c25d84b3096e01a40fe851309a20f0435786bf0d861af41c5829b127a24b40eb89228d3b134c21e84b70a261aea30cc51b0ace0522199c3330c311a4e020817287270d341c940e180160382269c4b3081212dc269463b877e294a1adc3bf06b504f609e899907a90d6e1ad83a307c1134e12e84d28c3f03b413682188c37140c26a45fd83c2148c04f428784ba140c14345f98a022a4a2eec48d0bb913d628084f48bcf09f4275442b88560aea09fc255027d1786513863a8a27099c289452184aa2ab2006c251001a112c12281ac811f09c404740d5846a0352004c0090002024a07ac0c301e9130e29083d8871f0e3c26141af835e0a9a1afc3a9073e0d7a2eec26309b102460088005012117661e484d88baf095c4f345d3876e0ed42f544c389861782063c0c712d116e61da83b30de50e3e1c7838b0bc5152e2ef838d0c2103d61a3854a80df0f244c7806f01e916c6205840f03dd16b61db83b507661a720d7c035035d16ae1da83b30bad15c620a8a2c8a97072c48e414f954a053a2a1c5f9041a17fa29ec4130549093e209824e8a4314840a84219954a05420f1c1e3043114e60e48880835f097c0178033035d14de0e580c3016901160228047042514d6375820d0db114ae4b989d6851b2614146825289870e3430d42e98b0625cc0c8827905d111d6211852304191086005800101cd07f61e2847483b7066c5408a8282f310442284123838e02e40ed81fd02f2048a0edc1c704aa02e44eb842103b507f613880ed03fa275a23cc4090822130a1ffc3ff08f105161e3814a8197023406581448a27113c24484d28a2309dc4cf450f84fe094a0a1c2550776050a286c3c506b511ae079846a81b30f1c132808d01b10eb613783ac885309e4214412384de03b409181508a17097452d44f584ba120a278c98f155603d44f68aa889cb02f454f4307838e088418341dd84420772271ca971556039223cc47904210826133820889c3099c12944df894a27d224ec52303c1120627b82770901125652a81da83ff08840ff449193260782247c35d06be123c15443ff87fe00540e9448792e6160c1744483878a2932240c259050d11f6077812483e709ec0f9447589161342235c26f09bd119e0d38463882a10ca22ec16b037511260e782528867009c0b4442992e6160c175824d05d1108e12a83bb017e04fa174c27105d10836136820c884314ac29243638e42087c385428384ea0a0a016c1ad035200b4509417b82f6233a0f6c02d005607b2142c26306c60a1220fc27504c608cc53243e989060fa4240441b84ea) (ReplayFast.packedGroup 6 0x2a0c21884f305261104066403981ee03ec032403384d20f241278147006600e41568413089106e61e583c10a060f820dac2bb057a0fac00082a883470ca4190419781de063e22a8352831b161c53c418b84c6123408d418984d20f242784187878213620c1c0c100c901be134806e8303065c03c4145802e037c07280850289052e132814a82ff09f44c6417994be154c541417582ea05e431680bf0cc905e605c80bd0d2905d633f865101761c420abc1570375017e0ab805e82c7055c1fd415582ae1002074c157086903360ab8178810f055c0d1404582ae0112032c157010d001e0ab800680a7055c108404782ae014a01ec157076100ee0ab8322806b055c066402382ae03a2010c157052d005e0ab8016803f09fc146401d89fe161200dc01b121e0074472801f05ba241a00fc03510a6006c487803b0042244c00f88c50082008c48a801b121e1fa420a80270ae205a42b0804b033a063421b88d311e6077c100831d048e06d443e40238036243c3f4818f030206240c68853118a22f44698027009605d2010c01b121e0074472818f030206240c68853118a22f4469802110de1014232887d03722452010c28912320104010801b121e1fa40b18175122a008c47982ed008d008e00d890f083a0074472831711fa008c483810f02520d3428a88a8804300844298035803600d2010c01b121e008401dc18911790086010801f118a006c487801d004e06344698907051222ec1b6836b06c20d441be87508043019400fc01b0302243a00dc187118a05fc483818310a6126c4798a2f02aa0b140c388c5003a239400d8891143a07ac178891906ce0df4203834d007600fc05680370a7e0c8c4ce801e8037062c0108427122a060c429849b11e60b1400e88e5069e061c46284250a6622a400d88d3007e02dc51783ff04be24640f884070396072451289968037060c429849b11e6009c45d82f7003500860c1885307fe0754162801d11ca008450e8289112224641a881bd07d214ea010c9c9007a060c429849b11e628bc0aa82c5030e231400e88e511a600841b3837d007614fc2a0899d13660dd444881eb015a00dc48c8323080e0d3400fc01f10dd0dd61a783908043234c0c1885305ee23f4162801d11ca0bc44488021023e062c48c832b07250bc64698187118a060c429849b11e61094162801d11ca07ac48c834d0d5a0694454403d8306214c17b88fd093623cc01e86b0858b060c429801d11ca0b1448382c90ab223ca0c1c2f1030e060a178c2f111a5061e0c382f18982246a0c5c4bd1235061e0c5818710a5062e3f48883117a06144694183830623120c3c18b11a505fe0bb88bc80cb26ac462404788da23f200ec047003a0192023c04710a50196487806500ba11c2032c46f1225011e00e8035831e243a00ec03511e600744298a1b00c900d601a88fd05e205c40d88853030e22f201ac6b1006a00f4023806510a500d61ba88bd006a214c3f4857500cb05fc4624035806a0bd4032801d11e60bd420685a10aae24521bac37511fa0bc40c3885300520a021bac177118a061c429801d03720dd4479447188e223f22d0c317063a23f4050887c889309a42ec41bb826e0c8c006415984f2056413c8191037605ac13385a1064604dc22445a184ce09e40c8800d0a1b270c286459f8c32108a2cec3cf094a13cc13e84ec8ad701840984433878a15aa01bc025006d103e02485e087ff103c219426185da25fa0adc15b07fd06be29e81ae800f0984003430784da0c1a2cdc4f30905166613b84fb0385165e1a1835c88d709f412941ff838e11aa0abc15702aa165c0ff815702aa130446141ff82ae05540ff818502fa22c22cbc8c702ee22fa2cac32f0b6d164628d856702b908661c1821888bb0cfc22e43e782a60f9c4bc43f7871a0fda0a3c3c9028d08961df8a70838312640e04123844a048a1b9c36b11d6241c1b988a48af713fc52e456b891625d226fc3cf09bd07fe0ab8155116605dc46041c1838e07fa0d1c2790322070409a826504a6073c0e881a3010a023400b40d5841606c406a435b877e122c27f84d107e228e41ad439786260e5c1aa44eb89f213aa2afc3cb0a9f13fc1f0445b870e0f5a053c387014d027e54f845b013d068e0c881a28a1b06444d381a38376260c0d181a682f30f24541819b086a05e21ccc39902a113ae1e18a9088bb0eec22e44e9866a0f8a22ec0bf0a9d116e2a6852485430f3422f405f80be016400b401f803e0a8221ac2670412144c26b844d052d100621784d7088203a21fdc44108620a5a1fbc3b307ad0fc62b58a44849f00bc12782ad018f105c26c4007800e031a146c00705190846003821083eb001c0fa4199800e0662029c00700a5033600380cc8763001c4d04323800e29da161c00713d103a600380e8852f001c2004017800e005a14ac9b107ea0c12149c3cf094a13a2140c0a100c908a601482a682df10d410a816e83db10b4185413988aa1bf2022c00704f206440e481b7058604e400681ed002e011422e4087800e021c2bd41a3800e10542f94105800a271204dc2291421001e0038296811f0f342744015876a0592003c007002a17440b2850d0b55006e18b88fc801f11544b040078126001c0078a5f03460fdc04d801b0b2204141ec856505020fdc04d801b0b2204141ec85670a36)))) (q (q (ReplayFast.packedGroup 6 0xd940c74195876a05241988069070e092a034c0690e5d063e1c3847c8293096c52d414180d21c7a09ec3d30aca159c2c1854709960c0c22a84dd063e0dc42ae4125876a001c00a8125070e0f5c09e85650dde25cc4ee861f0d8a02540ac8722827b142c1da838707ae159c28d8593032a09fc1238239049605240a04125876a1d2c351815d0aca159c4b9851b13ae0784397896d0e31036e55589ef152d003e1388592800f001c007829d0cb5004e076818e801f003c003829d002604f438e81e30a4a25cc296856507ee1cec06d8707060e125c092413d895a04962ce8741065629e422a81650b160d4c1ca850901d60d3418f4013801e001c14e859d0e82004c34540d78bda04f4312404d84420492003c0d7009a001c00a8662809b0cc400381b70a0201320dbc1b70c7e06dc0ae85670a36003c20f865514be13d431984230ce106de0ae85650b06137424b800f04ea121c126826f036d001e00380d78b3a003a003c32b01ae001c2fb83b507b229ec2b241b78b0625cc1fc83e701d60bca04bc0970132005a06bc15d01ae15944b989d70b060a74007859d055d054613c813504ca0644045850c81af054452f829d01ae00543624151853a05440ae856512e6160c4eb86b501ae29e43624045845601120a8c29d001e06dc0ae84a5001e0a3c22983cf0aca0ed41958150836f05742b2897313ae160c1da81b7055f29e439141b78ace146c2b282e90d2205640f080990e1a055c0db42ad8ace146c1da81d0853b2a14007427f8aca25cc4eb86b884df08bc17542478aca159c4b9851b13ae07843814227844e175a0a4c07b029107762b2897313ae1a920d6c38d0925003e00781dd048e06b212fc4f5062d091e0ee816509ea16e211ec4f50b5906b62cc86f482a3151c4b98303063e0abc1bb837d067a03ac2ad823d02a10656343861f0c65058601d829d035a06ac0ca82c302c20082121c667053619c2007c32704860774123850109ea097412f8a59076a0f642b2897304de0e34007426f93ae1b72007c45f001d097e28084f504ba29641da82470df60e34125425788aa193a123c3b5048d092e30f86e2848f059432742438b320772029c25500a5011e2798046838309bc0e041bd894206f2108c25704fd05264c4819104ea003412c8148838303c40e041f3877e0fc2022c25f0089077619581dc83e30edc1da867a83bb077437380150ddd078e32d89d70e3907763738645076a0f642b2897313ae035c36c41d183c21aba0e6c4b906f906be25c837a82d7179430f860a800f001c081414d836205340d440878de605ac0434193899e113451f414983c6069a09ec3b7027905161a0830e816b093405a82c2827f19b430f872c80f3064c03c4063899a018a085c03f0086298206ec10b1086211c08f884c81b304dc4da40078a02001a04dc1ad082a069a029c1c701720772026c3d10495001e02685fb01b2097c003860f01ba014c30b848d02ba026c2b28a870c11014e06c81cd051e1294029813f058208d42a540dd8c1e184406c83d10c1a0374191409b839212b413c822b0136285c0f8841913b504fe1e88339065623da081c3d1042103761528417035d01361e880d9039a141c1f980cd078a10cc14e804d01ba12a415a89c106720df426482fe81b3001c2e986050bd2167c0a485670a3604fc05b84330c21035e1e784f306fd03361a083c504ce122c2198a3b051503263a3870d08461a42048c7330d12108c382408d811a02441658318812323b4170884a811b235c46e82d710910196133848901990136133843b097a0a7426c4037832211aa003c00700ca0d42003c351009a00dc1a883cf094a001c0464063835a06ac01882c2806f0d4454b83d10672023401b80d700c626a415b803f05f20bfc21e82ac806f02b41e78265026a155412380e5006e26a40488025056a07cc121810303a2139c16889de811b0e3c1e8833b066623da026c4df094a0f3c1a08377009a0f1c06d80d904ca02340648144811b09944b440638456018a01bc03705f1001e1bd80070119040e180843d01fa058c0ca81ac8203111c03ac0750609018e13d84af04ca04d40318539142e064c0818101002d0d4630b814b802a183a003c37d069e0adc003814a869f0e7450640ff858601e207ec43b087a008204dc0ff013503e607e80f881230214048431787660c5a0e7c1cf09c10d36157837c811b09941ce8347029625a404680e486470cec2ca4321896a066a18bc3b50eb50c4e00b82ef09720b1207cc0f9002d0bc61938622858b005c02f8a9c80cb032c54b898f0182021400b80fd094a01941be4007810a001a123c00b00020392027c3c9009d074e21d82468333099c24140478a26011a048c08d002d013e15c827d04d204d41d584f303362a0c24284890aa6014c0cc88a1009e074c048814685770f2415cc4f30a2603a410480530946179a10ac0bd06ad083e13c822b0392085410789f2853b113c2268020852f0a6c18940cb84ca032a149c0b5002d0a3605c80bb0e2d09fe13b84fb1519093e34281e10e0108061008612848f0ae417e4201840213f427b862704230cac12542018bfe18a42fa861304ea08041438626840309d40c884870c4215940ae41eb8a06298a0efc50514b1072e05b813e837b074414e41bb8952127c01040cd889e1362032c4f30526) (q (ReplayFast.packedGroup 6 0x432026c88d110e045c421402d80060272009c01301062944280801381361bb4026802d00261c82026c0470099008621780208137020c026804512da1bb2041c083150a01340418a5f005a1b5c28586e109ea19f437c852313ad020e016804d0dda1c2c39f80830d1e0ef4023874d01360564390868f093a275a04dc68f012a12740a94077875e064c03b402d814e024c016408394be013203ec1c1093203c403e404d809a024c087802c809b0134361825d0106140411982830d55020e368863d0d861acc35585010a16046c35b81230ced004e009874c809b0134361863d017213dc13b86770a0e1b3405d818b0d6e020c0e186ce810703b4136838504460e62026c0a70d861b2c35980bd09ee19dc1de81e10a3225cc4eb804d0d6d00ee12981b3043500b639f8141014e1b0c376845504e204f40c88a5f0d1e0ef413389790b0e162c2b780d50e9200ec05f8745078a10cc01680cd018a034c53381a701060c4c0cc403b8322099c246823501ea057c01d89830136112c22681bb098e10e4239403b810600ec07c8055026102fe294851b0e421c2c1b18255038e050c05f849481ab1c840a3874501aa1c84385836303fd051e18184cb067e14c41d6413d827a056201cc231007104f604a813c807300e409841418d861d3402386ec827f13cc09f40d780aa005a06ac0d5046a0184230404784fa13cc023409984fa064413381590132055c06b89c302c205b422c817e81a30df41a7816309ad030e06180d1002d011e15c839b153613b422b8046827f0dfc25388a104620e8c1cd845908ae06f4010848908f2134209ec30308aa068a092c3b906060c9414b40b989ee0502034c0690419029e05380b904ba1404525864c81731984053c0b9024a07ac28184fd014d049631a80fd8a06295a05cc6390cb613fc05c402d84ce13641f9802c81730f0405c820904ce135c226812501fa099c241857314d20f0454b8aab148e242448889ef040211a4455891706de055400d412594d2099c2418033066e196419789370536197206bc19104f2073a05cc19f014e099c241857301c60f0410484d7089a1354208819f032202e407e83451126239c48881fb121102e652081910782291c13384830ae6135c26a8411068a13a4071889311ce05d414d8243065e19bc1818a7908aa0ac42a440a788be095c48b404d824a035a01bc087006e003c02680070212029c39e4087809e0844007404f806e001c084800f009a13cc1c0872b0e2a06b439e84f50eb100de01b80870756003a01bc007009a003c04380370e7a0f2437382b9027900de043800f017a00dc00784f5009e16e201bc087001e0cac27b8007006e035a043c00f0316013400380870d3e1a2c11e80ef070e053c33d80950bd6056433a4087809a001c1db850b0e7a116c2b3851b03c21c1a007c04d001e1d04003804d001e1d74285838704be04fa007c197001e0134003873c801f0134003850b010e013400783b3062a13d439440878e56275c4b984f50aca0fdc3ac4037828208041c383d50aca25cc4ee80951506066c2088269006e142c05c4037826a021c01b83e503ea056a0a0c277050a02f208dc25b1495035e12e837f023622841cd848913fa2a4a05cc38707aa15944b9854280fb14bc18440698a4e16341d6404d817201f40268069076a001c360838707ae15944b9820d03161ad203ec069009a01f406b813d800e13cc0cd8a830912114422088a102120e1c07788ae81af001c026807d0d8201a400383d101ae08041c384f706720cac4ac40d780d202f612d8277026a13dc5418a97131e295c0e2817913f601c41488253040611ea05cc51100d101f602683b5000e01f405c838707ae159c28d81d10ce502e634682ad02b901f60268069000e01f427b825d076a0e1c1eb80b91496077205cc25d0b49022e1468681017a1a8203ec50b01ad013603e804d011601a40038109027a029e07784f31155022e1088068809b01f403483b5000e029c05c813d070e013430f8608809b0aec04583b5070e0f5c2b485170da6051c05b86d901e2013209ec3b5064e050205cc3b501720e1c1eb85670a36187c37f85210d05035e1da815d0aca159c4b9851b13ae093a053c48100d101f603e818b00d101f603483b5014e04f403e838707ae15944b9804f01ae054203ec00700f904f605383b5000e05ac05c838707ae159c28d8149076a0e1c1eb856512e6056406bc09513b902e61da859101ad029e05380b9027a297c2fd413d843a01a413d81f881730ed405c816b070e0f5c2b3851b0da6148433c40b980d2001c09e40a7800e02e40b586eb0bf6022c1da838707ae15a428b80a7028d05ae0928068817301a400380b8829317a40f0860481730ed409e8125070e0f5c2b48517031e1b4c05c8678827b05741da85670a36035c092c2590b49035e34681e10e1101f652f820080d301a403e81250c2d029e05b818e80fb01a409283b5000e01f4100838707ae159c20180a7027a181a053c387076a140427a819b0c4a11fc19f821480fb0ed400385ed0402029c1c385650ace146c20182f109ea189406b833f01760c6c1aa823b00f904f61c3816b044e180a092c069066204941c383b502790496003820080d3049400a806914be1b12034c25b076a001c0a4833100d206544f3821d076a0e1c1e985690a2e) (ReplayFast.packedGroup 6 0x1a42b980530122108c52b805680a7132c28f8a310e6201b439a400f837203dc27a822d0ea2003c027404780d215cc02387330e221d3c30d83bd00a5011e034804700ae1b941dd861b00a711fc029850b009d015e2b986d4808f15cc27f804714ae1c12023c069077613fc1e084230a3214744b9854d01f21624032826700ae08240f5804708fe1ce402984e502a60fe40278735012a03ac255816d01a2261a07cc0fd0d7501c603880fb00d22a8c07d806901f2199c3aa8753070a01c42b9871309261ce405c804e81f703e4333875500e215cc38980fb0ea60e1422e847f0c361ce207dc35b00e103e639c80f794fe01c200ec2a50a7a0072079c04d000d01ee1d283e080d301ec1e0855f0d2e29c434d845500d2013c2858688810f29a4019404f8e36021c07e86da803b122400e4045809e0112029c49100a503a607480068137015404d40f1821205d4392888681d3038c06e40e78782004a072c10500cd035e06b8895113a0b7444d40d781ae227c164889881af0b4c06b40c7854a14f406340d78596225a04fc3b9013d03564868851093623c2069c8a7120a046446840cf873a0682026c04d019e044408e88a4819f213408a8844819b26dc50c800b000204c4096823501cd032e20b81868193115437740c59532004a00fc0f7003d030602a805b0146028407f80be817b13fc24140b984b6077a055c95508de2542053c57315460392027ca85009d026e094809a81330bd401482aa800f001c0534087800e1c9a042c0070e6d01fe00386c280f7001c34c4071800e1d5a037c0070c39017e4af893f0596253202bc3c100ad016613e8a288027001c009404994660af44fb8421025900d605184668067017c03d80330092263c54181db00de0ff42a980d4806701ec0388a41006a269402c83c300ae00cc0e9405f80e201ec1188a4100be012413c81db0311017e01a896b01960214005805e80f713fc038c04508360126049804f09d60f0c4bd85ef04ca25ac03d896904ca0f0c09a84ff04122a0c038804880f708c41e1803501f604c402082170956015e27f80e8809f001c30040499456143a022c0070c29003e10f81fe800f011400780070092013c02285e509ea021c2f1404f8bbe012604980490126052a024c617008b001c2798102806f27dc15e801580920292003c015008a001c01b825d00f602e4066859b009e02ac32986310cde05744cc8422809f011400a807b0172030412e8037009e011c2d280cf00fe0f62027c07b002a09742cd80450172015c01b804e80ff15944b9820d0c6d013e324804f0c5611d4321407b802a2a1400a8037008a01ec27a80570c9e190c03f864880af142c00ac037008a005432d805702ba15944b980d30c8a026431c4015808a00dc3318045006e005432d407b800e00dc3254045812603cc06b83b706560f642b3851b022e01ec05e813b008e03c40648045046a046c06284c281e701ec05e804701ae0edc19583d90ace151428d811700f602f409d80f10e721d1c07c874101920b9407940f181ae0edc19583d90aca160c03d80f10179045e06b83b706560f642b385450a3602f403d8267008e0a2c245844b022e1d04188829904160d840e5870c822f01ec05e804701ae0edc1ec85650b0603c6174813c817b02f419580d7076e0f642b3851b01e102f603d80bd04ce166c37740bd81ae0edc26d80bc81f31d04092874681e70cb44ea829b0409035e049807b14be045c03d80470cf102ae00380aa819f0cac05340c1806e035a007c10f001d00de087803680bf017c4bb801681772404237890280f7024c2f880bb0d7a033c54b8aab131e1afc05b80c100f602040c181230d7603e405d8a97131e060c03d80cf076a03cc279832b15060f6422581e481e7015405d83b500720cac1ec85650b0603cc09eca6b023503ce079874a81f303e41624123876a0cb414d838b0ac61514201839681f32a5c0608aab05de0c4c19040f1809e108c37440ad826202b407340bb8d4e03e41db80bb076e03c205dc59d027e02ea08dc1650e4503e607c81178d22005434540f98d1605742b289730b3a04fc341820d0d1903ce391826d062a03cc10c874681771ad435e80bb0d8103c60b286c481ab27fc0df40cd819a07540278045019a075402780f1006e011c06a40f183aa107c02740cd83aa013c20f80cd075603e4246844904c6072411581ef082a046a066c1d5009e107c02b848d04c6045c0e4822b053e0754027841f00ae045c0e4848d04c608ac0f78419031609e420a85b10bba0fcc0b383a1041e084c0d9830d01e20e0c066411b845607242468263053d045e01b8007021203e427988ab01e6195a07cc03701ab001c06a865e81e300dc2b284290c7d03b618581be81af0edc1da862e80af001c02b40d58cae0c5433140d3841a195a066c03702ba19a2062c0eb0ad502fe02d80d6815700dc3354057806e197a027c04f00ae024c369407f83b21264079807e80af013c049804f0bf61a9c05581f10dce05742b28973017a123411a84f30316015c29a40bb866202ea05ec1650ddd021e1d98164809f021c0278640810f02f404380070c8e192c119815d0aca25cc106864304e6072417582110c9d02f601b8644817703cc261409d8a120da418f407f8aa201fa015c02b004a029204dc05b02560a4a041c0050002))) (q (q (ReplayFast.packedGroup 6 0x13c4648921119d02ce282804680370bf400d4043886200564d880430029023e01f800f128501f603e886681170284076407f8116028c17b8427139206ac0598261011e07b4285807e8167022c17b80b1884e10fc521857f03ae0162047c0af011d022e130808100270cd40094027857e0fac4fb8043004e28b40b4806709fe03d403d80c0810302c4040808b00de24c2058c93912ba015c4a440af91be013c477408f924e05dc4954045808a213446d805f11d50116022800f00e2235a02cc08f00b20aca056c01b0b02027a054c93b126601c442c409f813e02a4037807710c502a642e803f1291029e215809c803b0d6c00e409f90d22574038894e813b2154473805f11e9026e04d886310ae021c434409b813624e401f894081370224007895c812b025442e8863009e215a04ac095127201c44984095801e017c4a4408d937212dc1bb408b8102250201ec229007a0252039c84f00e6213201dca21045202a2010c09f07ba00ec0104081810e013c4a7407d90da021c42d4073810e2122022c84b009e2122019c073060900c627c8058804323740538900801b183c00686110062011418183cd0c2e132c1e5820108aa0ca453c80210b0e162c04e855c806301141de8aa30bd100861e684ff12c2262c53a89fd03f900361a580210bbe00cc2f480310a36108c0068604806301141e6818d0c2d00863088045079a185c13883cb0402003430280210bd20eec2fe40218c2201141e58201079a185c006860500fa182422a84ff070a03bc0878a830336104413483a701b6138c54b88ad015e110401080310541008623b8020806b08dc023812b0102022c25f8035098207ca045c08d010204ac023808b019e0252045c08d066e02340408029008e04ac02a80a304520aa40d8809107d60ea41a180bf011605cc46140818136005c04081290256276425f8361046a12ec1b987430d1a134c384409b802e02344fb8085813623b4480804f11b900ee01d8085010e23da01dc8db00762362053c01111f1027e48488e7010e244204dc09b00de021c46b409b91d6015c46d409990f621dc0278874811b018404680990402087430b8231046a18240ff86048133067c023408d808e04a404c83cb011a06bc17680ce81330f2c1f183e105da0bea046c3cb0119025601482a701230efc247408d86f20e740e68a4680f70e7c03d408b812e0602040c047006604ac1e18969048215b40518081019e026a007c2df001d0226170800e810f0b74007408585b6003a03bc2d7001d01c616a800e80df0b4c0074063859e003a02fc2cd001d015e165800e809f0b240074049858e003a01fc2e7001d00ee171800e806b103404c403184f200ea012c3f507d6002c22840178af6011a008c2d9001d00362b980468017004c06283350062002c2bd89f68017004c13380bd002200c400681a5002603140cf8267066a013c05080a30016003c0738057074a0f6c03c84d7002e015409580c1018602bc01a8249032203240b782a10dce1ba414d892f02fa24a200bc013002229a42b980e2801b00c40088025018a02840518013066a29a41e5800d002e03840334017804a0154093801706f1003600980c50062039c1e583e104ce0cd402780a3021618ec00680628023004c2bd804900260314018819f04ce0cd4027800b001e039c03284d709aa0f841d1803f002204a402f8191033a0a8406486e70dd20a6c49781851249017e01880c50026039c032826709ae15cc01a401180aa016c09780b5002100fe01f8013018a001c01880e700ca099c26a8049066a013c0078a69022612fc2b9805e807f004c0628031066a00fa02fc0d701160e2402f403f807e0392024c013018a00c41338335009e028c073804906c20d742cb8145099a0ea406081ab000e247c1448112809f00a4027404989ae0f8402e88728063099c00980bd0092004c534826700da00c42b980ad01d101b609980dd000d012600980490b11014e05880b3005901260098267017a0122018c03100a600aa024c0e70026031419a8267018e29a402b83cb001e15cc25f808d057a28cc024806981c203ca032c4ff0025015e00980e70a9d00b609680f28017004c062833514d2039c133861b00ae0a1c124814d002200b40448093050e09cc30d8503001e001c1f083cb021201340f480df00160af4259402d84ce0314009861b00ae0a1c124801101fa069c05281e7005a284a008c0a30512069a006c00d01ce099c008834300ed015e2bb801280a702244de802c809f160406582a8808f004c022401787520d1c03c801680732354484811f0242224c0d2885480370234007c039010a003c0cf8738801f00e4042800f009e006c0238658803700e404283c109fe006a027c03906b6021201cc0390126003c029804f0a0609741e084f501c6296452380f0809f014c04986510126003c034804f084613d4332404f8a16013c04980070a561462029c5730071003e0078039802601ba007c4ff148213ac5418a6903361044228844508fe2a5c05b8aab04d20f0c551855f00e2003c00380a70072036439887330e6a09ac04f403984b6292c05c845f0d52042439288a68037291c007c4db09fe29fc0078a830336021c2a98485131e0f8c52080a30072013c258801b09321cd2007c4db0ae60d6c0298733001e1c42029c4ff06b6) (ReplayFast.packedGroup 5 0x5401fc03f12a6028418e888480ab11a4011898b016a00c402183eb0026259c29e80150093251c02b8956808711bc23289648063102405a840b018d008e1f683eb016e00c404c805909de08fc0108022806300bc02182b3002600c40eb8084808702dc0048013139608a44e682a7000600044e880191112010c0658059003a07dc016404380260a9c00283ef002e0d22019c0c3131500be00480130085009e1a1802e802b00240098014801f02ec05c8341005d002600980a30012009c05d803b014e003a013c033009202e401380090146004c02a809d136e2864066806880ab012400480a3002601f4047895f011224fa01fc03f12a624d4044886080a702542328052801f004c0518009001d014e02980a9009e015201fc03f00ae01dc42d405b816a018a019c06500c500be06580628013287c0098009005e028c056846f0146004c50f8009109e240403888ec8013280c1f6803307d615f40d88a21136206d405d80bf0682032c09a824504a206a4004401d8026007201fc86d00be250a007c073001e00fc04488da801f240400788dc80ab017c4324053929602a4007885e809702ac2348465129d00f60438469128900d6041810d054e014c048401f813e0c34237846512a201c4435401d8022007400d4011818a004401d8035003e00f420581d7098900f603080110076016c00f8047006a01ac140843f085a06fc00586a6803f00d4008803b00d6028c02d80610502015405b83a7074a0e8c01e8025135a0204045869302f628b4231804b033a030403c801f0a6d022e012808b04f2163c4d38450810300d41ac403d806a004401d806b0146016c030828100aa02ec15e80b7074a0e8c04082a9007a262c0c0830d0192243403780aa81030204237895312be013c4a140478162011a065c6df008d016602c8046818f1614023403d807a011a00ec01d008d02460488046806300c4023407b80f6011a061c225008d02fe5448046817b27ac02340bb8796011a05cc3bf008d02de1e68046816b13fc023409989f2011a031c3e1008d01261ee804680770f6c02340278786011a010c3c1008d004601a806100b6008400888cb016a2332008c0470042018402d801111d6009c10388f70076012446d40278502009c02e81710175009e023887b11d60214058831d12090046010806100b600440138063010a002c2bc81851169018e02e817111de11bc476402780b60184140806f009e009c0b881b1030a22e2013c047010a0264058831d11c10046023820700760044474804f11b10046031801111ad008624d804700c2009c10383df00760082013c0471356009c46140b580de)) (q (ReplayFast.packedGroup 4 0x1bc48540058006004c0008029055200cc00540038026021401e8013000a011c001400580020044050800b0026010425e806700560d82001c00b000200f400184c10022001c05081bf018612dc25e8361034a034c1b98138800700ec1a0810b011900060048013014a0004022800b0012004c00a8037081e0fd403a800e8003006c009800107d610342098015003d000600d800b00261a7415480030002001414a844300f60d7c25e801e800b002400982a90002006434e800b001e01b40168005046200d2002c0130d3a002c00482a900020064002800f020e00b200dc009014a002c009802f0202011c00e80070036008c34e82a90002006400781050099008e080800b01720a8c4c582b3012e02dc09b8026803700bc00980470035002e009800b008e004c0188023054a02d40128015007b004c47a8909009e239a018c00b0062002c21c801300460a940298051007a035423288ee807b00f423288e1009e241201ec0af120500c6004849b142a0292005c03d001600c4017890a807b004c01182a50109002e01280150026008c152800b016a00c401f89648063004c01182a5006202d4012800b002a11a4024400b801627f2018c013006211bc03f809a806311bc009803d0619008e011898b016a00c402183eb002601544b289630a7a) (ReplayFast.packedGroup 2 0x802100b50006000800301760802001c00b0076001c04980bb00120424001822f00090026003800301de0022005c0bd000d002605988aa800f00040064005817600e2001c093000d000606280090026000400b803680030004001817100ba004c002830d0096)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14973 : (runProg 6 (evenMask 217) (s14973,get4 s14973 0) p14973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h24 h39 h56 h64 h79 h80 h102 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u20 Z1208 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1214 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1219 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1220 20) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s14973 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z6414,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1388,(R u113 Z2521 113),(R (R Z4821 u8 8) u23 23)⟩,⟨⟨Z275,Z7089,Z275,Z275⟩,(R (R Z1653 u80 80) u88 88),(R (R Z2969 u60 60) u62 62),Z5121⟩,⟨⟨Z554,(R (R (R Z7468 u16 16) u80 80) u108 108),Z554,Z554⟩,(R Z1870 u108 108),(R u126 (R u124 Z3303 124) 126),Z5592⟩,⟨(R u24 (R u20 Z996 20) 24),Z2241,Z3875,(R Z6026 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6550,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1416,(R u49 Z2587 49),(R (R Z4870 u8 8) u102 102)⟩,⟨⟨Z386,(R (R Z7296 u16 16) u80 80),Z386,Z386⟩,Z1736,(R u124 Z3029 124),Z5172⟩,⟨⟨Z585,Z7516,Z585,Z585⟩,(R (R u39 Z2001 39) u47 47),Z3460,(R Z5658 u32 32)⟩,⟨Z1138,(R u109 Z2317 109),(R Z4136 u23 23),Z6118⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6658,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1485 93),(R u113 Z2708 113),(R Z4966 u23 23)⟩,⟨⟨Z486,(R (R Z7412 u16 16) u80 80),Z486,Z486⟩,Z1815,(R u124 Z3096 124),(R (R Z5458 u22 22) u32 32)⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z7754,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u109 Z2110 109),Z3647,(R (R Z5724 u32 32) u102 102)⟩,⟨(R Z1198 u88 88),(R u126 (R u109 Z2358 109) 126),Z4468,Z6218⟩⟩,⟨⟨⟨Z185,(R Z6855 u64 64),Z185,Z185⟩,(R u93 Z1532 93),(R (R Z2838 u103 103) u120 120),(R Z5007 u32 32)⟩,⟨⟨Z507,(R (R Z7449 u16 16) u80 80),Z507,Z507⟩,Z1834,(R (R Z3235 u47 47) u64 64),(R Z5527 u23 23)⟩,⟨⟨Z928,(R (R Z7829 u64 64) u108 108),Z928,Z928⟩,(R Z2186 u108 108),Z3741,Z5958⟩,⟨Z1343,(R (R Z2484 u80 80) u108 108),(R Z4741 u8 8),(R (R Z6326 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6430,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1394,(R u113 Z2549 113),(R (R Z4838 u8 8) u32 32)⟩,⟨⟨Z285,(R (R Z7191 u16 16) u80 80),Z285,Z285⟩,(R (R Z1657 u80 80) u88 88),(R u126 (R u124 Z2983 124) 126),(R Z5138 u32 32)⟩,⟨⟨(R Z561 u79 79),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z561 u79 79),(R Z561 u79 79)⟩,Z1936,Z3335,(R Z5602 u32 32)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z2251,Z3883,Z6046⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6574 u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1442,(R u113 Z2603 113),(R Z4893 u8 8)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z7305 u16 16) u80 80),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R Z1761 u102 102),(R u124 Z3033 124),(R (R Z5424 u22 22) u23 23)⟩,⟨⟨Z599,Z7593,Z599,Z599⟩,(R u56 (R u39 Z2033 39) 56),Z3564,(R Z5673 u102 102)⟩,⟨(R Z1143 u88 88),(R u109 Z2322 109),Z4188,Z6138⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6783 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1490 93),(R u113 Z2726 113),(R Z4972 u23 23)⟩,⟨⟨Z492,(R (R Z7434 u16 16) u80 80),Z492,Z492⟩,Z1820,(R u124 (R Z3104 u108 108) 124),(R (R Z5474 u22 22) u102 102)⟩,⟨⟨(R Z720 u80 80),(R Z7777 u108 108),(R Z720 u80 80),(R Z720 u80 80)⟩,Z2133,Z3684,(R Z5738 u32 32)⟩,⟨(R u93 Z1281 93),(R u126 (R u109 Z2365 109) 126),(R (R Z4520 u32 32) u102 102),Z6250⟩⟩,⟨⟨⟨(R Z192 u84 84),Z6869,(R Z192 u84 84),(R Z192 u84 84)⟩,(R u126 (R u93 Z1536 93) 126),(R u56 (R u24 Z2847 24) 56),(R Z5022 u102 102)⟩,⟨⟨Z511,(R (R Z7453 u16 16) u80 80),Z511,Z511⟩,Z1847,(R Z3258 u125 125),(R (R Z5535 u23 23) u32 32)⟩,⟨(R Z933 u84 84),Z2191,Z3760,Z5974⟩,⟨Z1349,(R u49 Z2492 49),(R (R Z4757 u8 8) u32 32),(R (R Z6342 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6498,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1404,(R u113 Z2553 113),(R (R Z4852 u8 8) u32 32)⟩,⟨⟨(R Z296 u102 102),(R (R Z7200 u16 16) u80 80),(R Z296 u102 102),(R Z296 u102 102)⟩,(R u113 (R u65 Z1695 65) 113),(R u124 Z2987 124),(R Z5147 u32 32)⟩,⟨⟨Z567,(R (R (R Z7478 u16 16) u64 64) u80 80),Z567,Z567⟩,Z1945,Z3373,Z5610⟩,⟨(R u93 Z1070 93),(R Z2266 u60 60),(R Z4012 u8 8),Z6070⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6602 u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u124 Z1449 124),(R u113 Z2613 113),Z4915⟩,⟨⟨(R u65 Z441 65),(R (R Z7398 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u39 Z1770 39),Z3051,(R Z5436 u22 22)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z7736,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u56 Z2044 56),Z3613,(R (R Z5708 u32 32) u102 102)⟩,⟨(R Z1147 u88 88),Z2329,(R (R Z4334 u22 22) u102 102),Z6162⟩⟩,⟨⟨⟨Z141,(R (R Z6789 u16 16) u80 80),Z141,Z141⟩,(R u93 Z1496 93),(R (R Z2783 u102 102) u120 120),Z4981⟩,⟨⟨Z499,(R (R Z7440 u16 16) u80 80),Z499,Z499⟩,Z1825,(R u126 (R Z3205 u125 125) 126),(R Z5502 u22 22)⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z7783,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,Z2152,Z3722,Z5768⟩,⟨(R u93 Z1293 93),Z2435,(R Z4552 u32 32),Z6278⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7015 u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 (R u15 Z1569 15) 29),(R u56 (R u24 Z2859 24) 56),Z5041⟩,⟨⟨Z522,(R (R Z7457 u16 16) u80 80),Z522,Z522⟩,Z1856,(R Z3263 u125 125),(R Z5550 u23 23)⟩,⟨(R Z984 u84 84),Z2203,Z3830,Z5994⟩,⟨Z1356,(R u113 Z2509 113),(R (R (R Z4802 u8 8) u22 22) u32 32),(R Z6374 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6534,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1411,(R u113 Z2557 113),(R (R Z4859 u8 8) u102 102)⟩,⟨⟨Z332,Z7251,Z332,Z332⟩,Z1712,Z3018,Z5152⟩,⟨⟨Z575,(R (R Z7486 u16 16) u80 80),Z575,Z575⟩,(R u39 Z1984 39),Z3451,Z5642⟩,⟨(R u93 Z1083 93),(R (R u45 (R Z2312 u13 13) 45) u47 47),Z4096,Z6090⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6622,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1468 29),Z2628,(R (R Z4955 u22 22) u32 32)⟩,⟨⟨Z471,(R (R Z7405 u16 16) u80 80),Z471,Z471⟩,Z1801,(R u124 Z3085 124),(R Z5453 u22 22)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z7749 u108 108),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R (R Z2080 u102 102) u103 103) u120 120),Z3635,(R Z5716 u32 32)⟩,⟨Z1193,(R u45 Z2334 45),(R Z4382 u23 23),Z6198⟩⟩,⟨⟨⟨Z176,Z6844,Z176,Z176⟩,(R u93 Z1528 93),Z2831,(R Z5002 u32 32)⟩,⟨⟨Z503,(R (R Z7445 u16 16) u80 80),Z503,Z503⟩,Z1829,(R u126 (R Z3209 u125 125) 126),(R (R Z5521 u23 23) u32 32)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7802 u64 64) u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2182,Z3732,(R Z5796 u102 102)⟩,⟨Z1327,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z4604 u102 102),(R (R Z6310 u16 16) u80 80)⟩⟩,⟨⟨⟨Z244,(R (R Z7074 u16 16) u80 80),Z244,Z244⟩,(R u93 Z1590 93),(R u113 Z2928 113),(R (R Z5104 u23 23) u32 32)⟩,⟨⟨Z542,(R (R Z7462 u16 16) u80 80),Z542,Z542⟩,(R Z1866 u108 108),(R u124 Z3296 124),(R Z5567 u23 23)⟩,⟨(R u20 Z992 20),(R Z2237 u108 108),Z3856,Z6010⟩,⟨Z1360,(R u113 Z2514 113),(R (R Z4814 u8 8) u23 23),Z6394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6418,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1390,(R u49 Z2525 49),(R (R Z4825 u8 8) u23 23)⟩,⟨⟨Z276,Z7091,Z276,Z276⟩,(R Z1654 u88 88),(R (R Z2972 u60 60) u62 62),(R Z5127 u32 32)⟩,⟨⟨Z558,(R (R (R Z7469 u16 16) u80 80) u108 108),Z558,Z558⟩,(R u45 (R u39 Z1873 39) 45),(R u126 Z3306 126),Z5597⟩,⟨(R u20 Z997 20),Z2243,Z3880,Z6030⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6554,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1421 20),(R u49 Z2589 49),(R (R Z4875 u8 8) u102 102)⟩,⟨⟨Z392,(R (R Z7298 u16 16) u80 80),Z392,Z392⟩,Z1758,(R u124 Z3030 124),Z5182⟩,⟨⟨(R Z586 u16 16),(R Z7524 u108 108),(R Z586 u16 16),(R Z586 u16 16)⟩,Z2030,Z3462,(R Z5662 u32 32)⟩,⟨Z1139,(R u109 Z2318 109),(R Z4156 u102 102),Z6126⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6749 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1486 93),(R u113 Z2713 113),(R Z4967 u23 23)⟩,⟨⟨Z488,(R (R Z7417 u16 16) u80 80),Z488,Z488⟩,(R Z1817 u103 103),(R u124 Z3100 124),(R (R Z5459 u22 22) u32 32)⟩,⟨⟨(R Z696 u13 13),(R Z7758 u64 64),(R Z696 u13 13),(R Z696 u13 13)⟩,(R u109 Z2116 109),Z3651,(R Z5732 u32 32)⟩,⟨(R Z1199 u88 88),(R u109 Z2359 109),(R Z4472 u32 32),(R (R Z6234 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z6864 u108 108),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u126 (R u93 Z1533 93) 126),(R u56 Z2841 56),(R Z5011 u32 32)⟩,⟨⟨Z508,(R (R Z7450 u16 16) u80 80),Z508,Z508⟩,Z1835,(R Z3237 u47 47),(R Z5531 u23 23)⟩,⟨⟨(R Z930 u84 84),(R Z7836 u64 64),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2187,Z3756,Z5962⟩,⟨Z1344,(R (R Z2486 u80 80) u108 108),(R Z4744 u8 8),(R (R Z6330 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6434,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1395,(R u113 Z2550 113),(R Z4848 u8 8)⟩,⟨⟨Z287,(R (R Z7192 u16 16) u80 80),Z287,Z287⟩,(R (R Z1658 u80 80) u88 88),(R u126 (R u124 Z2984 124) 126),(R (R Z5139 u32 32) u102 102)⟩,⟨⟨(R Z563 u79 79),(R (R Z7474 u16 16) u80 80),(R Z563 u79 79),(R Z563 u79 79)⟩,Z1937,Z3351,(R Z5603 u32 32)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z2253,Z3884,Z6050⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6578,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u124 Z1443 124),(R u113 Z2604 113),(R Z4907 u23 23)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1762,(R u124 Z3034 124),(R (R Z5426 u22 22) u23 23)⟩,⟨⟨Z605,(R Z7613 u108 108),Z605,Z605⟩,(R u56 (R u39 Z2038 39) 56),Z3566,(R Z5674 u102 102)⟩,⟨(R Z1144 u88 88),(R u109 Z2324 109),(R (R Z4314 u22 22) u23 23),(R Z6142 u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6784 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1491 93),Z2734,(R Z4973 u23 23)⟩,⟨⟨Z496,(R (R Z7435 u16 16) u80 80),Z496,Z496⟩,Z1821,(R u45 (R u29 Z3121 29) 45),(R (R Z5476 u22 22) u102 102)⟩,⟨⟨(R Z721 u80 80),(R Z7778 u108 108),(R Z721 u80 80),(R Z721 u80 80)⟩,Z2136,Z3708,(R Z5742 u32 32)⟩,⟨(R u93 Z1286 93),(R u109 Z2409 109),(R Z4528 u32 32),Z6258⟩⟩,⟨⟨⟨(R Z193 u84 84),Z6870,(R Z193 u84 84),(R Z193 u84 84)⟩,Z1553,(R u56 (R u24 Z2850 24) 56),(R Z5023 u102 102)⟩,⟨⟨Z512,(R (R (R Z7454 u16 16) u80 80) u108 108),Z512,Z512⟩,Z1850,(R Z3259 u125 125),(R (R Z5536 u23 23) u32 32)⟩,⟨Z979,Z2197,Z3763,Z5978⟩,⟨Z1353,(R u113 Z2506 113),(R (R Z4759 u8 8) u102 102),Z6350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6502,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1407,(R u113 Z2554 113),(R (R Z4853 u8 8) u32 32)⟩,⟨⟨(R Z298 u102 102),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z298 u102 102),(R Z298 u102 102)⟩,(R u113 (R u65 Z1701 65) 113),(R u124 Z2988 124),(R Z5148 u102 102)⟩,⟨⟨Z568,(R (R Z7481 u16 16) u80 80),Z568,Z568⟩,Z1946,Z3375,Z5616⟩,⟨(R u93 Z1076 93),(R Z2268 u60 60),(R Z4032 u8 8),Z6078⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6606,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u124 Z1452 124),(R u113 Z2614 113),Z4920⟩,⟨⟨(R u65 Z447 65),(R (R Z7400 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1789,(R u124 Z3080 124),(R Z5438 u22 22)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z7737,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u56 Z2047 56),Z3620,(R Z5710 u32 32)⟩,⟨Z1187,(R u45 Z2330 45),(R (R Z4336 u22 22) u102 102),(R (R Z6174 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z6791 u16 16) u80 80),(R Z163 u8 8),(R Z163 u8 8)⟩,(R (R u93 Z1499 93) u125 125),Z2787,Z4985⟩,⟨⟨Z500,(R (R Z7442 u16 16) u80 80),Z500,Z500⟩,Z1826,(R u126 (R Z3206 u125 125) 126),(R (R Z5510 u23 23) u32 32)⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z7786 u64 64),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,Z2156,Z3726,Z5773⟩,⟨Z1304,(R (R Z2456 u47 47) u64 64),(R Z4556 u102 102),(R (R Z6294 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7068 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1580 93),(R (R u56 Z2861 56) u64 64),(R (R Z5091 u22 22) u32 32)⟩,⟨⟨(R u15 Z531 15),(R (R Z7459 u16 16) u80 80),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1857,(R u126 (R u124 Z3291 124) 126),(R (R Z5552 u23 23) u102 102)⟩,⟨(R Z985 u84 84),Z2209,Z3847,Z5998⟩,⟨Z1357,(R u113 Z2510 113),(R (R (R Z4804 u8 8) u22 22) u102 102),Z6378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6538,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1412,(R u113 Z2558 113),(R Z4861 u8 8)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z7258 u108 108),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1723,(R Z3023 u60 60),Z5156⟩,⟨⟨Z579,(R (R (R Z7488 u16 16) u64 64) u80 80),Z579,Z579⟩,(R u39 Z1987 39),Z3452,(R Z5653 u32 32)⟩,⟨Z1091,(R u109 Z2313 109),Z4104,(R Z6098 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6630 u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1472 29),(R u124 Z2662 124),(R Z4960 u22 22)⟩,⟨⟨Z472,(R (R Z7407 u16 16) u80 80),Z472,Z472⟩,(R Z1812 u103 103),(R u124 Z3087 124),(R (R Z5454 u22 22) u32 32)⟩,⟨⟨Z671,(R Z7750 u108 108),Z671,Z671⟩,(R (R Z2082 u102 102) u120 120),Z3637,(R (R Z5718 u32 32) u102 102)⟩,⟨(R Z1195 u88 88),(R u45 Z2336 45),(R Z4404 u23 23),Z6202⟩⟩,⟨⟨⟨Z178,(R Z6847 u64 64),Z178,Z178⟩,(R u93 Z1529 93),(R (R Z2834 u103 103) u120 120),(R (R Z5003 u32 32) u102 102)⟩,⟨⟨Z504,(R (R (R Z7446 u16 16) u80 80) u108 108),Z504,Z504⟩,Z1830,Z3211,(R Z5522 u23 23)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7811 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2183 u108 108),Z3733,(R Z5801 u102 102)⟩,⟨Z1328,Z2469,Z4708,(R (R Z6314 u16 16) u80 80)⟩⟩,⟨⟨⟨Z247,(R (R (R Z7075 u16 16) u80 80) u108 108),Z247,Z247⟩,(R u93 Z1592 93),(R u113 Z2934 113),(R (R Z5106 u23 23) u102 102)⟩,⟨⟨Z546,(R (R Z7464 u16 16) u80 80),Z546,Z546⟩,Z1867,(R u124 Z3297 124),(R Z5571 u23 23)⟩,⟨(R u20 Z993 20),(R Z2238 u108 108),Z3861,Z6014⟩,⟨Z1380,(R u113 Z2516 113),(R (R (R Z4815 u8 8) u23 23) u32 32),(R Z6398 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6422 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1391,(R u49 Z2528 49),(R (R Z4827 u8 8) u32 32)⟩,⟨⟨Z281,(R Z7162 u64 64),Z281,Z281⟩,(R Z1655 u80 80),(R u126 (R u124 Z2973 124) 126),Z5132⟩,⟨⟨(R Z559 u79 79),(R (R (R Z7470 u16 16) u80 80) u108 108),(R Z559 u79 79),(R Z559 u79 79)⟩,(R (R Z1920 u102 102) u103 103),(R u124 Z3309 124),(R Z5598 u32 32)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z2246,Z3881,Z6034⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6566 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z1427 20),(R u49 Z2591 49),(R Z4888 u8 8)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R Z1759 u102 102),(R u124 Z3031 124),(R (R Z5419 u22 22) u23 23)⟩,⟨⟨(R Z588 u16 16),Z7527,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u39 Z2031 39),Z3463,Z5666⟩,⟨Z1140,(R u109 Z2319 109),Z4164,Z6130⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6764 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1487 93),(R u113 Z2714 113),(R (R Z4968 u23 23) u32 32)⟩,⟨⟨Z489,(R (R Z7421 u16 16) u80 80),Z489,Z489⟩,Z1818,(R u124 (R Z3101 u108 108) 124),(R (R Z5463 u22 22) u32 32)⟩,⟨⟨(R Z718 u80 80),Z7759,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u109 Z2121 109),Z3672,(R Z5733 u32 32)⟩,⟨Z1200,(R u126 (R u109 Z2361 109) 126),Z4496,Z6238⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6865 u108 108),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u93 Z1534 93),(R u56 (R u24 Z2844 24) 56),Z5014⟩,⟨⟨Z509,(R (R Z7451 u16 16) u80 80),Z509,Z509⟩,Z1836,Z3242,(R (R Z5532 u23 23) u32 32)⟩,⟨⟨(R Z931 u84 84),(R Z7839 u64 64),(R Z931 u84 84),(R Z931 u84 84)⟩,(R Z2188 u108 108),Z3758,Z5966⟩,⟨Z1347,(R (R Z2487 u80 80) u108 108),(R Z4750 u8 8),(R (R Z6334 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6446 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1396,(R u113 Z2551 113),(R (R Z4849 u8 8) u32 32)⟩,⟨⟨Z290,(R (R (R Z7195 u16 16) u80 80) u108 108),Z290,Z290⟩,(R u49 (R u1 Z1669 1) 49),(R u126 (R u124 Z2985 124) 126),(R Z5142 u32 32)⟩,⟨⟨(R Z564 u79 79),(R (R Z7475 u16 16) u80 80),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1940,Z3352,(R Z5607 u32 32)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z2255,Z3885,Z6062⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6586,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1445,(R u113 Z2605 113),Z4911⟩,⟨⟨(R u65 Z434 65),(R Z7379 u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1763 u102 102),(R u124 Z3035 124),(R (R Z5430 u22 22) u23 23)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z7690 u108 108),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z2041,Z3575,(R Z5679 u102 102)⟩,⟨(R Z1145 u88 88),(R u109 Z2326 109),(R (R Z4316 u22 22) u23 23),Z6146⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1493 93),(R u126 Z2769 126),(R Z4974 u23 23)⟩,⟨⟨Z497,(R (R (R Z7437 u16 16) u80 80) u108 108),Z497,Z497⟩,Z1822,(R u126 Z3195 126),(R Z5489 u22 22)⟩,⟨⟨Z722,(R (R Z7781 u64 64) u108 108),Z722,Z722⟩,Z2150,Z3710,(R Z5746 u32 32)⟩,⟨(R u93 Z1287 93),(R u109 Z2411 109),(R Z4532 u32 32),Z6262⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6873 u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 (R u15 Z1565 15) 29),(R u56 Z2852 56),(R Z5028 u102 102)⟩,⟨⟨(R u15 Z518 15),(R (R Z7455 u16 16) u80 80),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1851,(R Z3260 u125 125),(R (R Z5537 u23 23) u32 32)⟩,⟨Z980,Z2198,Z3823,Z5986⟩,⟨Z1354,(R u113 Z2507 113),(R Z4767 u8 8),Z6358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6510,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1409,(R u113 Z2555 113),(R (R Z4854 u8 8) u32 32)⟩,⟨⟨Z300,Z7248,Z300,Z300⟩,(R u113 (R u65 Z1704 65) 113),(R u126 Z2991 126),Z5150⟩,⟨⟨Z569,(R (R Z7484 u16 16) u80 80),Z569,Z569⟩,Z1948,Z3430,(R Z5619 u102 102)⟩,⟨(R u93 Z1077 93),(R u45 Z2299 45),(R Z4064 u22 22),Z6082⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6610,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u124 Z1455 124),(R u113 Z2616 113),(R (R Z4952 u22 22) u23 23)⟩,⟨⟨Z455,(R (R Z7402 u16 16) u80 80),Z455,Z455⟩,Z1799,(R u124 Z3082 124),(R (R Z5443 u22 22) u32 32)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z7740 u64 64),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z2074,Z3632,(R Z5711 u32 32)⟩,⟨Z1191,(R u45 Z2331 45),(R Z4344 u22 22),Z6182⟩⟩,⟨⟨⟨Z172,(R (R (R Z6792 u16 16) u64 64) u80 80),Z172,Z172⟩,(R u29 Z1506 29),(R u56 (R u39 Z2795 39) 56),Z4990⟩,⟨⟨Z501,(R (R (R Z7443 u16 16) u64 64) u80 80),Z501,Z501⟩,Z1827,(R u126 (R Z3207 u125 125) 126),(R Z5511 u23 23)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7787,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2158,Z3729,Z5778⟩,⟨Z1307,(R (R Z2457 u16 16) u47 47),Z4588,(R (R Z6298 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7072 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1581 93),(R u49 Z2895 49),(R (R Z5093 u22 22) u102 102)⟩,⟨⟨Z536,(R (R (R Z7460 u16 16) u64 64) u80 80),Z536,Z536⟩,Z1860,(R u126 Z3293 126),(R (R Z5558 u23 23) u102 102)⟩,⟨(R Z986 u84 84),(R Z2212 u47 47),Z3854,(R Z6002 u108 108)⟩,⟨Z1358,(R u113 Z2511 113),(R (R Z4807 u8 8) u22 22),Z6382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6542 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1413,(R u49 Z2576 49),(R Z4863 u8 8)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z7259,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1734,(R u124 Z3026 124),(R Z5158 u102 102)⟩,⟨⟨Z580,Z7490,Z580,Z580⟩,(R u39 Z1996 39),Z3454,(R (R Z5654 u32 32) u102 102)⟩,⟨Z1128,(R u109 Z2314 109),Z4120,Z6102⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6638 u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1476 29),(R u124 Z2668 124),(R Z4961 u22 22)⟩,⟨⟨Z475,(R (R Z7409 u16 16) u80 80),Z475,Z475⟩,(R Z1813 u103 103),(R u124 Z3089 124),(R (R (R Z5455 u22 22) u32 32) u102 102)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z7751 u108 108),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,Z2083,Z3642,(R (R Z5719 u32 32) u102 102)⟩,⟨(R Z1196 u88 88),(R u45 Z2338 45),(R Z4420 u23 23),(R Z6206 u108 108)⟩⟩,⟨⟨⟨Z180,Z6851,Z180,Z180⟩,(R u126 (R u93 Z1530 93) 126),(R (R Z2836 u103 103) u120 120),(R Z5005 u32 32)⟩,⟨⟨Z505,(R (R Z7447 u16 16) u80 80),Z505,Z505⟩,Z1832,(R (R Z3232 u47 47) u64 64),(R Z5525 u23 23)⟩,⟨⟨Z883,(R Z7818 u108 108),Z883,Z883⟩,(R Z2184 u108 108),Z3735,(R Z5806 u102 102)⟩,⟨Z1330,Z2475,(R (R Z4737 u8 8) u23 23),(R (R Z6318 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z7080 u16 16) u80 80),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,(R u93 Z1594 93),(R Z2942 u125 125),(R Z5110 u23 23)⟩,⟨⟨Z547,(R (R Z7466 u16 16) u80 80),Z547,Z547⟩,(R Z1868 u108 108),Z3300,(R Z5576 u23 23)⟩,⟨(R u24 (R u20 Z994 20) 24),(R Z2239 u108 108),Z3866,Z6018⟩,⟨Z1381,(R u113 Z2517 113),(R (R Z4819 u8 8) u23 23),Z6406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6426,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1393,(R u49 Z2530 49),(R Z4837 u8 8)⟩,⟨⟨Z284,(R (R Z7173 u16 16) u80 80),Z284,Z284⟩,(R (R Z1656 u80 80) u88 88),(R u124 Z2976 124),Z5137⟩,⟨⟨(R Z560 u79 79),(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1931,Z3324,(R (R Z5599 u32 32) u102 102)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z2249,Z3882,(R (R Z6042 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6570,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1440,(R u113 Z2602 113),(R Z4889 u8 8)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z7303 u16 16) u80 80),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R Z1760 u102 102),(R u124 Z3032 124),(R (R (R Z5420 u22 22) u23 23) u32 32)⟩,⟨⟨Z593,(R Z7547 u108 108),Z593,Z593⟩,(R u39 Z2032 39),Z3465,Z5667⟩,⟨(R Z1142 u88 88),(R u109 Z2321 109),Z4172,Z6134⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6782 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1489 93),(R u113 Z2719 113),(R (R Z4970 u23 23) u102 102)⟩,⟨⟨Z491,(R (R (R Z7422 u16 16) u64 64) u80 80),Z491,Z491⟩,Z1819,(R u124 (R Z3102 u108 108) 124),(R (R Z5464 u22 22) u102 102)⟩,⟨⟨(R Z719 u80 80),(R Z7765 u64 64),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u109 Z2122 109),Z3680,(R Z5737 u32 32)⟩,⟨(R u29 Z1255 29),(R u109 Z2362 109),Z4512,Z6242⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z6868 u64 64) u108 108),(R Z191 u84 84),(R Z191 u84 84)⟩,(R u126 (R u93 Z1535 93) 126),(R u56 Z2846 56),Z5020⟩,⟨⟨Z510,(R (R (R Z7452 u16 16) u64 64) u80 80),Z510,Z510⟩,Z1838,Z3246,(R (R (R Z5533 u23 23) u32 32) u102 102)⟩,⟨⟨(R Z932 u84 84),(R Z7845 u64 64),(R Z932 u84 84),(R Z932 u84 84)⟩,Z2189,Z3759,(R (R Z5970 u16 16) u80 80)⟩,⟨Z1348,(R u49 Z2490 49),(R (R Z4754 u8 8) u23 23),(R (R Z6338 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6494,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1401,(R u113 Z2552 113),(R (R (R Z4850 u8 8) u32 32) u102 102)⟩,⟨⟨(R Z295 u102 102),(R (R Z7199 u16 16) u80 80),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u49 (R u1 Z1675 1) 49),(R u124 Z2986 124),(R Z5143 u32 32)⟩,⟨⟨Z565,(R (R Z7477 u16 16) u80 80),Z565,Z565⟩,Z1943,Z3359,(R Z5608 u102 102)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z2260,(R (R Z3992 u8 8) u22 22),Z6066⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6594,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u124 Z1446 124),(R u113 Z2612 113),(R Z4912 u102 102)⟩,⟨⟨(R u65 Z440 65),(R (R Z7382 u64 64) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1765,Z3044,(R (R Z5432 u22 22) u32 32)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z7693,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u56 Z2042 56),Z3578,Z5697⟩,⟨Z1146,(R (R u109 Z2328 109) u125 125),(R Z4320 u22 22),Z6154⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6787 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1494 93),(R u126 Z2778 126),(R Z4978 u23 23)⟩,⟨⟨Z498,(R (R Z7438 u16 16) u80 80),Z498,Z498⟩,Z1823,(R u126 Z3198 126),(R Z5494 u22 22)⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z7782,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,Z2151,Z3715,(R Z5754 u102 102)⟩,⟨(R u93 Z1292 93),(R u109 Z2420 109),(R Z4536 u32 32),Z6270⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6944 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1566 29),(R u56 (R u24 Z2853 24) 56),Z5036⟩,⟨⟨(R u15 Z519 15),(R (R Z7456 u16 16) u80 80),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1854,(R Z3261 u125 125),(R (R Z5541 u23 23) u32 32)⟩,⟨(R Z983 u84 84),Z2199,Z3829,Z5990⟩,⟨Z1355,(R u113 Z2508 113),(R (R (R Z4799 u8 8) u22 22) u23 23),Z6366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6518,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1410,(R u113 Z2556 113),(R (R Z4858 u8 8) u32 32)⟩,⟨⟨Z329,(R Z7250 u108 108),Z329,Z329⟩,(R u113 (R u65 Z1705 65) 113),Z2999,Z5151⟩,⟨⟨Z574,(R (R (R Z7485 u16 16) u64 64) u80 80),Z574,Z574⟩,(R u39 Z1983 39),Z3434,Z5632⟩,⟨(R u93 Z1082 93),(R u45 Z2306 45),(R Z4080 u32 32),Z6086⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6614,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u124 Z1458 124),(R u113 Z2617 113),(R Z4954 u22 22)⟩,⟨⟨Z459,(R (R Z7403 u16 16) u80 80),Z459,Z459⟩,Z1800,(R u124 Z3083 124),(R Z5449 u22 22)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z7747 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R (R Z2079 u102 102) u103 103) u120 120),Z3633,(R Z5712 u32 32)⟩,⟨Z1192,(R u45 Z2333 45),(R Z4352 u22 22),Z6190⟩⟩,⟨⟨⟨Z174,Z6843,Z174,Z174⟩,(R u93 Z1527 93),Z2828,(R Z4991 u32 32)⟩,⟨⟨Z502,(R (R Z7444 u16 16) u80 80),Z502,Z502⟩,Z1828,(R u126 (R Z3208 u125 125) 126),(R Z5516 u23 23)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7793 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2159,Z3730,Z5782⟩,⟨Z1322,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4596 u102 102),(R (R Z6306 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7073 u16 16) u80 80),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 Z1583 93),(R u113 Z2921 113),(R Z5097 u22 22)⟩,⟨⟨Z541,(R (R (R Z7461 u16 16) u80 80) u108 108),Z541,Z541⟩,Z1863,(R u126 Z3294 126),(R Z5566 u23 23)⟩,⟨(R u24 (R u20 Z990 20) 24),(R Z2236 u108 108),Z3855,Z6006⟩,⟨Z1359,(R u113 Z2513 113),(R (R Z4812 u8 8) u22 22),Z6386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6546,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z1415 20),(R u49 Z2577 49),(R (R Z4869 u8 8) u102 102)⟩,⟨⟨Z380,(R Z7272 u108 108),Z380,Z380⟩,Z1735,(R u124 Z3028 124),(R Z5159 u102 102)⟩,⟨⟨Z581,Z7495,Z581,Z581⟩,(R (R u39 Z1998 39) u47 47),Z3458,(R Z5657 u32 32)⟩,⟨Z1131,(R u109 Z2315 109),(R Z4132 u22 22),Z6106⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6654,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1484 93),(R (R Z2677 u84 84) u120 120),(R Z4965 u22 22)⟩,⟨⟨Z478,(R (R (R Z7410 u16 16) u64 64) u80 80),Z478,Z478⟩,(R Z1814 u103 103),(R u124 Z3093 124),(R (R Z5457 u22 22) u32 32)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z7753 u64 64) u108 108),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u45 Z2084 45),Z3644,(R (R Z5720 u32 32) u102 102)⟩,⟨(R Z1197 u88 88),(R u109 Z2356 109),Z4452,Z6210⟩⟩,⟨⟨⟨Z182,Z6852,Z182,Z182⟩,(R u93 Z1531 93),(R (R Z2837 u103 103) u120 120),(R Z5006 u32 32)⟩,⟨⟨Z506,(R (R Z7448 u16 16) u80 80),Z506,Z506⟩,Z1833,(R (R Z3234 u47 47) u64 64),(R Z5526 u23 23)⟩,⟨⟨Z926,(R (R Z7822 u64 64) u108 108),Z926,Z926⟩,(R Z2185 u108 108),Z3739,Z5954⟩,⟨Z1335,(R (R Z2483 u80 80) u108 108),(R (R Z4740 u8 8) u32 32),(R (R (R Z6322 u16 16) u80 80) u108 108)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u22 22),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,(R Z1604 u79 79),Z2946,Z5117⟩,⟨⟨Z548,(R (R (R Z7467 u16 16) u64 64) u80 80),Z548,Z548⟩,(R Z1869 u108 108),(R u126 (R u124 Z3302 124) 126),(R Z5587 u32 32)⟩,⟨(R u24 (R u20 Z995 20) 24),(R Z2240 u108 108),Z3868,Z6022⟩,⟨Z1383,(R u113 Z2518 113),(R (R Z4820 u8 8) u23 23),Z6410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14973 ok14973)
