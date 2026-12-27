import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s18867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863188238303286) (lf 57349) (lf 57349)) (node (lf 9076653868811560468630) (lf 1107994368239648838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564942032) (lf 114355115524152) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473755)) (node (node (lf 11543879812) (lf 9371954895824997842998) (lf 11543879812) (lf 11543879812)) (node (lf 954873085387358340) (lf 6051171644292049518604) (lf 954873085387358340) (lf 954873085387358340)) (lf 1135037413930598572) (lf 12886327363)) (node (node (lf 1269899) (lf 9298167937122211463254) (lf 1269899) (lf 1269899)) (node (lf 100949364644899552838074382) (lf 936826794798612494) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905775308983) (lf 138546787237955)) (node (node (lf 860169) (lf 85222083723284) (lf 860169) (lf 860169)) (node (lf 1549291054346977352) (lf 82470352125974) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3260675) (lf 9298122870339612098590))) (node (node (node (lf 4630585349) (lf 139649654702156) (lf 4630585349) (lf 4630585349)) (node (lf 1466539) (lf 129752774836328) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 936856481612562500) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 663567) (lf 139650862661708) (lf 663567) (lf 663567)) (node (lf 1646665) (lf 882782498684698636) (lf 1646665) (lf 1646665)) (lf 17181819116) (lf 1135007169977540662)) (node (node (lf 1843359) (lf 882790748243132424) (lf 1843359) (lf 1843359)) (node (lf 16309215443) (lf 882786895388934164) (lf 16309215443) (lf 16309215443)) (lf 17181909236) (lf 1144037461594194016)) (node (node (lf 96218744414351) (lf 137999715991588) (lf 96218744414351) (lf 96218744414351)) (node (lf 2056395) (lf 90165859516452) (lf 2056395) (lf 2056395)) (lf 3326231) (lf 98967589863476))) (node (node (node (lf 4764803079) (lf 1144052855495180412) (lf 4764803079) (lf 4764803079)) (node (lf 1135012671898681516) (lf 639585917635510280) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15369543845) (lf 108858631192646) (lf 15369543845) (lf 15369543845)) (lf 107213927727134)) (node (node (lf 117110136283283) (lf 1135030264285593696) (lf 117110136283283) (lf 117110136283283)) (node (lf 57729259970569) (lf 666610813934665742) (lf 57729259970569) (lf 57729259970569)) (lf 136905641320629) (lf 138551351017539)) (node (node (lf 1026919682631049378) (lf 85221546852364) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 134704470204565) (lf 1071938082557329428) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513899808129212) (lf 136350985863198)) (node (node (lf 64324987412501) (lf 138001997414456) (lf 64324987412501) (lf 64324987412501)) (node (lf 138553499295956) (lf 140748495061028) (lf 138553499295956) (lf 138553499295956)) (lf 3326247) (lf 138551351410812))) (node (node (node (lf 598025) (lf 9298122882434240004148) (lf 598025) (lf 598025)) (node (lf 565315) (lf 7305793433487435923464) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 140751447851088) (lf 15503777959) (lf 15503777959)) (lf 136350045593630)) (node (node (lf 12282224791) (lf 1144030862041055308) (lf 12282224791) (lf 12282224791)) (node (lf 59928820162629) (lf 1153012773601722382) (lf 59928820162629) (lf 59928820162629)) (lf 9298276040563618382004) (lf 116561319460940)) (node (node (lf 2617548809) (lf 1130485979371716622) (lf 2617548809) (lf 2617548809)) (node (lf 135804116164807) (lf 882787994900561942) (lf 135804116164807) (lf 135804116164807)) (lf 17249067257) (lf 105563720106014)) (node (node (lf 1098981675319459988) (lf 138001863344196) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14967038111) (lf 1071947978161979430) (lf 14967038111) (lf 14967038111)) (lf 3457357) (lf 136353804550230)))) (node (node (node (node (lf 1106053) (lf 1144014372588208182) (lf 1106053) (lf 1106053)) (node (lf 1007677) (lf 140754334302278) (lf 1007677) (lf 1007677)) (node (lf 843811) (lf 130849266401336) (lf 843811) (lf 843811)) (lf 3375457)) (node (node (lf 5301854223) (lf 109964048318536) (lf 5301854223) (lf 5301854223)) (node (lf 1630279) (lf 639588119879991308) (lf 1630279) (lf 1630279)) (lf 16040943791) (lf 123158389964896)) (node (node (lf 1279072875734794252) (lf 1135043460572610656) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 5436465225) (lf 1098956382189322254) (lf 5436465225) (lf 5436465225)) (lf 140204310192311) (lf 1008922877850550356)) (node (node (lf 15772000427) (lf 1130533258775068692) (lf 15772000427) (lf 15772000427)) (node (lf 1827037) (lf 1062931982680129558) (lf 1827037) (lf 1827037)) (lf 3482023) (lf 9372080983420424912926))) (node (node (node (lf 4630683653) (lf 136353670348884) (lf 4630683653) (lf 4630683653)) (node (lf 2056363) (lf 138005084799080) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 1062957271447437380) (lf 7315726437) (lf 7315726437)) (lf 3449251)) (node (node (lf 1225023080049508360) (lf 16644571214) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 40136939708425) (lf 891789697939456012) (lf 40136939708425) (lf 40136939708425)) (lf 16577896691) (lf 12885524547)) (node (node (lf 319523) (lf 1130517864806744072) (lf 319523) (lf 319523)) (node (lf 48933972369429) (lf 81370840236052) (lf 48933972369429) (lf 48933972369429)) (lf 2089211) (lf 139654620758083)) (node (node (lf 1071961176664260774) (lf 137999849816102) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510321749) (lf 882795692824231972) (lf 6510321749) (lf 6510321749)) (lf 3473693) (lf 1135006073687605300))) (node (node (node (lf 4765048839) (lf 105565196501044) (lf 4765048839) (lf 4765048839)) (node (lf 8523341855) (lf 639585919782993928) (lf 8523341855) (lf 8523341855)) (node (lf 7986815079) (lf 1098987168515031110) (lf 7986815079) (lf 7986815079)) (lf 900827138461597726)) (node (node (lf 117110136283269) (lf 1144052856703139964) (lf 117110136283269) (lf 117110136283269)) (node (lf 57730333745161) (lf 675618013189423118) (lf 57730333745161) (lf 57730333745161)) (lf 139104933028069) (lf 109964249628744)) (node (node (lf 1368103) (lf 936833944040112140) (lf 1368103) (lf 1368103)) (node (lf 1098995421161226388) (lf 140747421319188) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884496544365527102) (lf 95668115439646)) (node (node (lf 64324987297813) (lf 10402725944) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523620447) (lf 91265371144230) (lf 8523620447) (lf 8523620447)) (lf 3350935) (lf 1008916279237279816))) (node (node (node (lf 1138699) (lf 9372080995515052818484) (lf 1138699) (lf 1138699)) (node (lf 1614019) (lf 1153029265873731592) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 135247849914456) (lf 15906726091) (lf 15906726091)) (lf 11678351523)) (node (node (lf 14429905047) (lf 1144052852273938508) (lf 14429905047) (lf 14429905047)) (node (lf 100344827939109294114947140) (lf 78071231610894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023543) (lf 123158389325900)) (node (node (lf 860199) (lf 85221681070094) (lf 860199) (lf 860199)) (node (lf 1108007568553951430) (lf 82470351863830) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249050873) (lf 136352328040478)) (node (node (lf 65424767508519) (lf 1130534361507938372) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555800657) (lf 140748629278758) (lf 53332555800657) (lf 53332555800657)) (lf 3342673) (lf 1135030262943416416)))) (node (node (node (node (lf 1138823) (lf 116561118871636) (lf 1138823) (lf 1138823)) (node (lf 1548467) (lf 138002668781648) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 134148204068920) (lf 1990885) (lf 1990885)) (lf 3539297)) (node (node (lf 95667109314694) (lf 1135017070146060360) (lf 95667109314694) (lf 95667109314694)) (node (lf 127008023060679) (lf 7305649320498383061004) (lf 127008023060679) (lf 127008023060679)) (lf 140203773485231) (lf 1008913530995081268)) (node (node (lf 1288081174635470870) (lf 1130480481410842632) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 6510223433) (lf 675621311724306452) (lf 6510223433) (lf 6510223433)) (lf 9372063017957968232630) (lf 1008923970718318659)) (node (node (lf 130304812884133) (lf 1130512368188047382) (lf 130304812884133) (lf 130304812884133)) (node (lf 1810587) (lf 747687701855387684) (lf 1810587) (lf 1810587)) (lf 3408145) (lf 11678351438))) (node (node (node (lf 13221568645) (lf 136353804566614) (lf 13221568645) (lf 13221568645)) (node (lf 8389107765) (lf 1130537662727225452) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 140750642413636) (lf 7315693637) (lf 7315693637)) (lf 3391869)) (node (node (lf 12013723795) (lf 1008922877649223764) (lf 12013723795) (lf 12013723795)) (node (lf 57730333745223) (lf 1153035863212032012) (lf 57730333745223) (lf 57730333745223)) (lf 16309182643) (lf 116561118134339)) (node (node (lf 1368227) (lf 137997836943368) (lf 1368227) (lf 1368227)) (node (lf 48933972254741) (lf 882786897804951572) (lf 48933972254741) (lf 48933972254741)) (lf 14020088513050675216444) (lf 95669055635486)) (node (node (lf 8781505959233624260750) (lf 91269867831334) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8389369941) (lf 9002902910864219226148) (lf 8389369941) (lf 8389369941)) (lf 3408159) (lf 136351657066550))) (node (node (node (lf 13355786375) (lf 136352328220724) (lf 13355786375) (lf 13355786375)) (node (lf 17114341567) (lf 9002749773083725561864) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 1153055658313941062) (lf 7449927719) (lf 7449927719)) (lf 107212987547678)) (node (node (lf 10256632915856606773254) (lf 1117010368754532424) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 114912455598217) (lf 7305649321597894688782) (lf 114912455598217) (lf 114912455598217)) (lf 136905641205941) (lf 963880284506996808)) (node (node (lf 127005338427527) (lf 137998105247756) (lf 127005338427527) (lf 127005338427527)) (node (lf 65426915254343) (lf 738672808166719510) (lf 65426915254343) (lf 65426915254343)) (lf 9445881521099734106302) (lf 1144009973467955230)) (node (node (lf 134702322573461) (lf 138005084799032) (lf 134702322573461) (lf 134702322573461)) (node (lf 6376054815) (lf 882796792335859750) (lf 6376054815) (lf 6376054815)) (lf 3227973) (lf 16644407372))) (node (node (node (lf 11476787339) (lf 954868686333313078) (lf 11476787339) (lf 11476787339)) (node (lf 1613893) (lf 1153030365385375752) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 140753863868504) (lf 1941613) (lf 1941613)) (lf 109964250415176)) (node (node (lf 118209782210711) (lf 1144037459110920270) (lf 118209782210711) (lf 118209782210711)) (node (lf 44535523106831) (lf 7674728318260832927758) (lf 44535523106831) (lf 44535523106831)) (lf 140204444672243) (lf 139646433067075)) (node (node (lf 466981) (lf 1130512367651176462) (lf 466981) (lf 466981)) (node (lf 1108007568553853078) (lf 882787997316579350) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249050817) (lf 963857187447865374)) (node (node (lf 135801968418967) (lf 936857584546742342) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585320401457315920) (lf 1062957271447273528) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178841) (lf 1144052855360962684)))) (node (node (node (node (lf 1204363) (lf 138551351427196) (lf 1204363) (lf 1204363)) (node (lf 1564851) (lf 138004547862616) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 891820485338775620) (lf 1990887) (lf 1990887)) (lf 3309929)) (node (node (lf 1006739465) (lf 117660629778508) (lf 1006739465) (lf 1006739465)) (node (lf 963880284776317062) (lf 1153012773467504652) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040960209) (lf 107215270101046)) (node (node (lf 14966579343) (lf 747682759421771784) (lf 14966579343) (lf 14966579343)) (node (lf 1728595) (lf 738671708655091732) (lf 1728595) (lf 1728595)) (lf 141303956300021) (lf 136354475016259)) (node (node (lf 1062944631225090188) (lf 90170355810340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1826971) (lf 9002758795676143108132) (lf 1826971) (lf 1826971)) (lf 3162391) (lf 138550143451260))) (node (node (node (lf 11074183301) (lf 1135030263077634144) (lf 11074183301) (lf 11074183301)) (node (lf 16980123837) (lf 630578720528236552) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 936857581124190278) (lf 15906676933) (lf 15906676933)) (lf 3359103)) (node (node (lf 5704687637) (lf 136353804714070) (lf 5704687637) (lf 5704687637)) (node (lf 57729796874309) (lf 140746884317196) (lf 57729796874309) (lf 57729796874309)) (lf 68727329169461) (lf 123158187999299)) (node (node (lf 99517413499013) (lf 1130484879725854732) (lf 99517413499013) (lf 99517413499013)) (node (lf 134704470319301) (lf 936830093333495828) (lf 134704470319301) (lf 134704470319301)) (lf 139104664527037) (lf 94568603828254)) (node (node (lf 12282388627) (lf 1130537658029604902) (lf 12282388627) (lf 12282388627)) (node (lf 1024093) (lf 1107975676206186532) (lf 1024093) (lf 1024093)) (lf 3522847) (lf 116561118855252))) (node (node (node (lf 11208417415) (lf 136351522062388) (lf 11208417415) (lf 11208417415)) (node (lf 12819226783) (lf 9002758780282980319240) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 1098992666073038928) (lf 16040911047) (lf 16040911047)) (lf 963877533244899358)) (node (node (lf 10671546515) (lf 138546787237964) (lf 10671546515) (lf 10671546515)) (node (lf 114362699776136) (lf 9076536752677232869390) (lf 114362699776136) (lf 114362699776136)) (lf 139104664330421) (lf 1144024269602144328)) (node (node (lf 1035927981061849222) (lf 1130533258238197772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 65426780905495) (lf 747680005273993238) (lf 65426780905495) (lf 65426780905495)) (lf 141304359002361) (lf 819741998834958366)) (node (node (lf 846776247694688404) (lf 1130512371275055172) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101321431) (lf 936839988938145830) (lf 15101321431) (lf 15101321431)) (lf 3211591) (lf 16644407374))) (node (node (node (lf 1155085) (lf 7896107283534492270646) (lf 1155085) (lf 1155085)) (node (lf 97926681115941660810297348) (lf 74773770731528) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16980484325) (lf 11543363651)) (node (node (lf 1220745) (lf 9371909876321398472788) (lf 1220745) (lf 1220745)) (node (lf 100949364644900102929465414) (lf 7674737325460087685134) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140204444672215) (lf 117660831105102)) (node (node (lf 7046897701) (lf 1062934733740933134) (lf 7046897701) (lf 7046897701)) (node (lf 53332287332425) (lf 891795196571336726) (lf 53332287332425) (lf 53332287332425)) (lf 17248821441) (lf 8265096195010743402526)) (node (node (lf 1107989974220161190) (lf 108862053875782) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17248821471) (lf 108858631045176) (lf 17248821471) (lf 17248821471)) (lf 3342681) (lf 1144013273076580404))))) (node (node (node (node (node (lf 155653) (lf 1008906383766847542) (lf 155653) (lf 155653)) (node (lf 3825655861) (lf 1130538759688732742) (lf 3825655861) (lf 3825655861)) (node (lf 843877) (lf 114356189265976) (lf 843877) (lf 843877)) (lf 3490139)) (node (node (lf 1171471) (lf 1144050657008795702) (lf 1171471) (lf 1171471)) (node (lf 1026930679425286276) (lf 7231763265011608305676) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1957999) (lf 13087801518)) (node (node (lf 156136825323532) (lf 9371954913417183887446) (lf 156136825323532) (lf 156136825323532)) (node (lf 1712209) (lf 1153035863346249742) (lf 1712209) (lf 1712209)) (lf 140204310421719) (lf 139646433083459)) (node (node (lf 7046897673) (lf 137998641856532) (lf 7046897673) (lf 7046897673)) (node (lf 1549291054346960968) (lf 1071939182068957206) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3285391) (lf 9371909846634584522782))) (node (node (node (lf 1409392645) (lf 123156980039758) (lf 1409392645) (lf 1409392645)) (node (lf 1466523) (lf 138004547862632) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 9002947964452679057476) (lf 1990851) (lf 1990851)) (lf 3482023)) (node (node (lf 106505) (lf 116561118134350) (lf 106505) (lf 106505)) (node (lf 44535120453701) (lf 882782499758440460) (lf 44535120453701) (lf 44535120453701)) (lf 15973843152) (lf 1144021519950659638)) (node (node (lf 1843393) (lf 1130511267736879112) (lf 1843393) (lf 1843393)) (node (lf 14430134419) (lf 891794094777892884) (lf 14430134419) (lf 14430134419)) (lf 1024123) (lf 1144037459110920259)) (node (node (lf 131403384971407) (lf 1062939682415673380) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663131) (lf 90166933258276) (lf 1663131) (lf 1663131)) (lf 3375389) (lf 954862088592457780))) (node (node (node (lf 1543626759) (lf 7822239241346715402292) (lf 1543626759) (lf 1543626759)) (node (lf 1564735) (lf 7231763262812585050120) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 1071965570348023878) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 819741998096760862)) (node (node (lf 12147925125) (lf 1144037463540351072) (lf 12147925125) (lf 12147925125)) (node (lf 57730333810761) (lf 666610816082149390) (lf 57730333810761) (lf 57730333810761)) (lf 139104664576213) (lf 138551552901244)) (node (node (lf 1026915284114751620) (lf 137998104985612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1098999269653364932) (lf 140747421188116) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9335178535360133824700) (lf 1135001674701570078)) (node (node (lf 31339638464533) (lf 138002668585016) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 882796790993584166) (lf 1826911) (lf 1826911)) (lf 3424565) (lf 139650863038590))) (node (node (node (lf 13490004103) (lf 1117015864970575924) (lf 13490004103) (lf 13490004103)) (node (lf 581699) (lf 7674728314962298044424) (lf 581699) (lf 581699)) (node (lf 1621353597059760200) (lf 129749620686936) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 1134993975838007326)) (node (node (lf 14429708439) (lf 136353803845708) (lf 14429708439) (lf 14429708439)) (node (lf 44535388872717) (lf 882783596854050830) (lf 44535388872717) (lf 44535388872717)) (lf 9150688575524852891828) (lf 117660831105100)) (node (node (lf 7046750245) (lf 738668412469018638) (lf 7046750245) (lf 7046750245)) (node (lf 118211661586583) (lf 891795194289520662) (lf 118211661586583) (lf 118211661586583)) (lf 141304358969537) (lf 954868684722700318)) (node (node (lf 1499191) (lf 107762542248004) (lf 1499191) (lf 1499191)) (node (lf 17114587295) (lf 140748629147686) (lf 17114587295) (lf 17114587295)) (lf 3359055) (lf 1135024765385277526)))) (node (node (node (node (lf 1138821) (lf 109964049104968) (lf 1138821) (lf 1138821)) (node (lf 1007679) (lf 114359611883600) (lf 1007679) (lf 1007679)) (node (lf 106994141370981130044981282) (lf 134148203937848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408225)) (node (node (lf 96217938911371) (lf 954873085050912840) (lf 96217938911371) (lf 96217938911371)) (node (lf 47834058006599) (lf 666609714423037964) (lf 47834058006599) (lf 47834058006599)) (lf 17114718439) (lf 138551552753788)) (node (node (lf 1302559) (lf 1144050659827368032) (lf 1302559) (lf 1302559)) (node (lf 6510223439) (lf 1098956382189453326) (lf 6510223439) (lf 6510223439)) (lf 135805189939383) (lf 1135023662652096579)) (node (node (lf 11745452171) (lf 1130494776001740822) (lf 11745452171) (lf 11745452171)) (node (lf 1810643) (lf 1098960780235964438) (lf 1810643) (lf 1810643)) (lf 3514795) (lf 98967724851252))) (node (node (node (lf 9463472261) (lf 1135023666007867476) (lf 9463472261) (lf 9463472261)) (node (lf 9224227824150015983770) (lf 138005219033192) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 1071964470836396100) (lf 7852597349) (lf 7852597349)) (lf 3187075)) (node (node (lf 1204243) (lf 138551351017550) (lf 1204243) (lf 1204243)) (node (lf 48933703852103) (lf 891789699013197836) (lf 48933703852103) (lf 48933703852103)) (lf 16443662547) (lf 13087801420)) (node (node (lf 352291) (lf 85221278679048) (lf 352291) (lf 352291)) (node (lf 46734814781461) (lf 1098959680723943444) (lf 46734814781461) (lf 46734814781461)) (lf 2056435) (lf 139654621323390)) (node (node (lf 1071952929991475342) (lf 1130511269750145062) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510321741) (lf 882795693897973796) (lf 6510321741) (lf 6510321741)) (lf 3490077) (lf 1144013272942362676))) (node (node (node (lf 9597689991) (lf 954868686199095348) (lf 9597689991) (lf 9597689991)) (node (lf 12953575607) (lf 639585920856735752) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 1107994367903989830) (lf 7047274567) (lf 7047274567)) (lf 86866519416862)) (node (node (lf 954862087049461892) (lf 109956397891656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 114912455614661) (lf 675618016410648590) (lf 114912455614661) (lf 114912455614661)) (lf 139104933028053) (lf 109964249645128)) (node (node (lf 10847144912192639614982) (lf 1130517865075179532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1098999269653250196) (lf 6125057705276382412822) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 115457101795695841518534718) (lf 1008901984646594590)) (node (node (lf 93089501971846011145191444) (lf 16845176888) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510338079) (lf 91266444886054) (lf 6510338079) (lf 6510338079)) (lf 3547567) (lf 11543363660))) (node (node (node (lf 5033271307) (lf 900825490804768822) (lf 5033271307) (lf 5033271307)) (node (lf 1630403) (lf 7674737322161552801800) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 17180721240) (lf 16040943819) (lf 16040943819)) (lf 13087654060)) (node (node (lf 118208171532435) (lf 136353803845710) (lf 118208171532435) (lf 118208171532435)) (node (lf 100344237589254090412032012) (lf 78072305352718) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826975260759) (lf 16643620931)) (node (node (lf 3825524745) (lf 137998239203342) (lf 3825524745) (lf 3825524745)) (node (lf 999917328870719638) (lf 1098960780235571222) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304224751841) (lf 1135012669817847838)) (node (node (lf 65424767508503) (lf 140750642962500) (lf 65424767508503) (lf 65424767508503)) (node (lf 12986944728738600517712) (lf 936856480001851448) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539285) (lf 1144037462198173792)))) (node (node (node (node (lf 1204359) (lf 117660630499414) (lf 1204359) (lf 1204359)) (node (lf 1548459) (lf 140751448006736) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 17180721208) (lf 1876163) (lf 1876163)) (lf 3228003)) (node (node (lf 95668115988618) (lf 1144024269400817736) (lf 95668115988618) (lf 95668115988618)) (node (lf 118210990497927) (lf 738667310608580620) (lf 118210990497927) (lf 118210990497927)) (lf 140203773452463) (lf 1135006070465912884)) (node (node (lf 1288081174635470862) (lf 698136016694919176) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12396644407632502292552) (lf 675621314945531924) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 9150697582724241866934) (lf 1135024762163740739)) (node (node (lf 130303739076749) (lf 137998776467478) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827027) (lf 7305658340891777351716) (lf 1827027) (lf 1827027)) (lf 3457297) (lf 117659422523478))) (node (node (node (lf 10000375941) (lf 1135024765519495254) (lf 10000375941) (lf 10000375941)) (node (lf 1024061) (lf 1130537662861443182) (lf 1024061) (lf 1024061)) (node (lf 7852564549) (lf 140750642544708) (lf 7852564549) (lf 7852564549)) (lf 3416479)) (node (node (lf 14161207443) (lf 136353670496340) (lf 14161207443) (lf 14161207443)) (node (lf 48933166964745) (lf 76972793987084) (lf 48933166964745) (lf 48933166964745)) (lf 9224480056519836713138) (lf 116561320345684)) (node (node (lf 1400995) (lf 1130533257969762312) (lf 1400995) (lf 1400995)) (node (lf 64327403610133) (lf 891794097059708948) (lf 64327403610133) (lf 64327403610133)) (lf 14020088513050138345532) (lf 810742501530304542)) (node (node (lf 12282405043) (lf 137999850209318) (lf 12282405043) (lf 12282405043)) (node (lf 761941) (lf 9076689887159191650340) (lf 761941) (lf 761941)) (lf 3440927) (lf 109964049088584))) (node (node (node (lf 10134610055) (lf 1135012671294242868) (lf 10134610055) (lf 10134610055)) (node (lf 12819292335) (lf 747672308692598792) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 114356189331536) (lf 7986798663) (lf 7986798663)) (lf 954849988058832926)) (node (node (lf 10256777031044682629126) (lf 1117015866312753224) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 114362699792580) (lf 738668410120208398) (lf 114362699792580) (lf 114362699792580)) (lf 136905641074869) (lf 1008916280780783688)) (node (node (lf 819750800901554310) (lf 85221547245580) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48934106488855) (lf 738672809240461334) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099733975230) (lf 864790095105261598)) (node (node (lf 134702859460773) (lf 138005219033144) (lf 134702859460773) (lf 134702859460773)) (node (lf 8523604047) (lf 882796793409601574) (lf 8523604047) (lf 8523604047)) (lf 3260741) (lf 138550008840268))) (node (node (node (lf 13624270987) (lf 1008911881861857334) (lf 13624270987) (lf 13624270987)) (node (lf 46734412161093) (lf 936823495189987336) (lf 46734412161093) (lf 46734412161093)) (lf 1639370194860933196) (lf 11544059980)) (node (node (lf 7896026205551422750854) (lf 138555109113934) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 61028331806735) (lf 882783598196326414) (lf 61028331806735) (lf 61028331806735)) (lf 136905775538391) (lf 139651063988300)) (node (node (lf 303113) (lf 936833944174329870) (lf 303113) (lf 303113)) (node (lf 9076798001593970114710) (lf 1153029266813255702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224555201) (lf 136350045667358)) (node (node (lf 135802505322663) (lf 1130517868967493702) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401323098192) (lf 1098986069003108408) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211609) (lf 819754099905314868)))) (node (node (node (node (lf 1597579) (lf 139650863054974) (lf 1597579) (lf 1597579)) (node (lf 1564843) (lf 17181139032) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 9002902928456405270596) (lf 1892547) (lf 1892547)) (lf 3244397)) (node (node (lf 122893) (lf 123158187999308) (lf 122893) (lf 122893)) (node (lf 1035937878814244998) (lf 882782497342423052) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17248936145) (lf 107214598144054)) (node (node (lf 14966841503) (lf 1130494775062216712) (lf 14966841503) (lf 14966841503)) (node (lf 5839167571) (lf 738671709728833556) (lf 5839167571) (lf 5839167571)) (lf 140754200477940) (lf 136354475827296)) (node (node (lf 1062952877763674252) (lf 137999715598372) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728715) (lf 1153012775078117412) (lf 1728715) (lf 1728715)) (lf 3211543) (lf 139649655079038))) (node (node (node (lf 13221666949) (lf 1144037462332391520) (lf 13221666949) (lf 13221666949)) (node (lf 12685058221) (lf 630578721601978376) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 9002947965552190685254) (lf 15906676901) (lf 15906676901)) (lf 3383707)) (node (node (lf 10182981059645083369476) (lf 1135024766727454806) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 44535120437257) (lf 1098955282677825548) (lf 44535120437257) (lf 44535120437257)) (lf 13724904574675183108148) (lf 123158390112352)) (node (node (lf 125906229502117) (lf 738675560435449868) (lf 125906229502117) (lf 125906229502117)) (node (lf 117112149942421) (lf 1153035863748902932) (lf 117112149942421) (lf 117112149942421)) (lf 9445872513900345131228) (lf 954857689606422558)) (node (node (lf 16308953267) (lf 107762541953080) (lf 16308953267) (lf 16308953267)) (node (lf 15101305045) (lf 140748494929956) (lf 15101305045) (lf 15101305045)) (lf 3162407) (lf 117660630483030))) (node (node (node (lf 13355901063) (lf 954862082686828596) (lf 13355901063) (lf 13355901063)) (node (lf 17114325167) (lf 936823494652919816) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 1107999865461997648) (lf 16040911015) (lf 16040911015)) (lf 1008895937332641822)) (node (node (lf 12282159251) (lf 139646433083468) (lf 12282159251) (lf 12282159251)) (node (lf 5302231115) (lf 7674593210272011567118) (lf 5302231115) (lf 5302231115)) (lf 134705544077493) (lf 5235114051)) (node (node (lf 8486322024707295297670) (lf 1130534357749841932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038939215151174) (lf 747680007421476886) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249067261) (lf 9297978755151535980574)) (node (node (lf 1098981675319574692) (lf 936856485035114564) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 17114603743) (lf 9002947947960004640806) (lf 17114603743) (lf 17114603743)) (lf 3260743) (lf 138550008840270))) (node (node (node (lf 630797) (lf 8265042165009354391606) (lf 630797) (lf 630797)) (node (lf 125908377215173) (lf 140746615881736) (lf 125908377215173) (lf 125908377215173)) (lf 15906676909) (lf 116559775957059)) (node (node (lf 10067542152) (lf 1117015867118059604) (lf 10067542152) (lf 10067542152)) (node (lf 100948774286038799349235726) (lf 891790797451083790) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140204444672183) (lf 123151745400899)) (node (node (lf 7046733833) (lf 1130533258372415502) (lf 7046733833) (lf 7046733833)) (node (lf 12691792317210438565960) (lf 9002902903167637831702) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 9482770506747171569856) (lf 1117009266424315934)) (node (node (lf 1107989974220161174) (lf 138001997692998) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305041) (lf 1062958370958917688) (lf 15101305041) (lf 15101305041)) (lf 3359067) (lf 105565331505206))))) (node (node (node (node (node (lf 155655) (lf 136351657082934) (lf 155655) (lf 155655)) (node (lf 171527639580724) (lf 140750777180230) (lf 171527639580724) (lf 171527639580724)) (node (lf 876647) (lf 1098992666072973368) (lf 876647) (lf 876647)) (lf 3539291)) (node (node (lf 2080497675) (lf 9372080996614564446262) (lf 2080497675) (lf 2080497675)) (node (lf 8412670170696942895236) (lf 7674485122781442850828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1648378493627318350) (lf 11677564995)) (node (node (lf 156136825651220) (lf 1144050659156279382) (lf 156136825651220) (lf 156136825651220)) (node (lf 53331750412365) (lf 78072305614862) (lf 53331750412365) (lf 53331750412365)) (lf 135805995245751) (lf 139651063988302)) (node (node (lf 11745468587) (lf 137998642118676) (lf 11745468587) (lf 11745468587)) (node (lf 778333) (lf 1098960780235833366) (lf 778333) (lf 778333)) (lf 3416479) (lf 1117015863494180894))) (node (node (node (lf 4630618117) (lf 16644423758) (lf 4630618117) (lf 4630618117)) (node (lf 2056371) (lf 130852286480488) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 1153035866970128452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195253)) (node (node (lf 663565) (lf 117660629778510) (lf 663565) (lf 663565)) (node (lf 48933166964805) (lf 1153029266142167052) (lf 48933166964805) (lf 48933166964805)) (lf 17181819088) (lf 109964048269379)) (node (node (lf 15033958558) (lf 1130512367248523272) (lf 15033958558) (lf 15033958558)) (node (lf 8929188018558074372242) (lf 936830091722686484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1040507) (lf 1144037463741677664)) (node (node (lf 131403384938639) (lf 140754334023716) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956932425629850) (lf 1098968476816965668) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391773) (lf 1008905284121002036))) (node (node (node (lf 2617434119) (lf 900825490670551092) (lf 2617434119) (lf 2617434119)) (node (lf 4228309023) (lf 7305550239107557474312) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 1098987168514900038) (lf 1892455) (lf 1892455)) (lf 105563720015902)) (node (node (lf 14295408773) (lf 138555109671036) (lf 14295408773) (lf 14295408773)) (node (lf 48933703852041) (lf 9002677718788222386190) (lf 48933703852041) (lf 48933703852041)) (lf 139104664576181) (lf 139650862661699)) (node (node (lf 1026919682161262724) (lf 1130511268005314572) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 990909030104334484) (lf 1062930883168501780) (lf 990909030104334484) (lf 990909030104334484)) (lf 14093884496544902529118) (lf 810743601041932318)) (node (node (lf 64325255864357) (lf 10402594872) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510338135) (lf 891803990382542886) (lf 6510338135) (lf 6510338135)) (lf 3309881) (lf 109962706124872))) (node (node (node (lf 13490004101) (lf 1135043457619820596) (lf 13490004101) (lf 13490004101)) (node (lf 614467) (lf 882780299661443080) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 130849266532440) (lf 7449976939) (lf 7449976939)) (lf 1144001175226966046)) (node (node (lf 12282159239) (lf 138555109113932) (lf 12282159239) (lf 12282159239)) (node (lf 59928820162573) (lf 891790796243009550) (lf 59928820162573) (lf 59928820162573)) (lf 9298262528114529304756) (lf 123156241842252)) (node (node (lf 466983) (lf 747682759824424974) (lf 466983) (lf 466983)) (node (lf 135804653068487) (lf 936831191234314262) (lf 135804653068487) (lf 135804653068487)) (lf 17249067233) (lf 963875883977457694)) (node (node (lf 34638441930775) (lf 138001863475268) (lf 34638441930775) (lf 34638441930775)) (node (lf 1843297) (lf 1071947978162110502) (lf 1843297) (lf 1843297)) (lf 3408207) (lf 1144031964640034902)))) (node (node (node (node (lf 1204357) (lf 12886327372) (lf 1204357) (lf 1204357)) (node (lf 11585104751533025017898) (lf 138002668650576) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1892581) (lf 135247849783352) (lf 1892581) (lf 1892581)) (lf 3490145)) (node (node (lf 96217938911367) (lf 1008916280579457096) (lf 96217938911367) (lf 96217938911367)) (node (lf 98531217785703672605851654) (lf 666609716570521612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911023) (lf 878301994975412276)) (node (node (lf 52228882882575) (lf 1144052860461236348) (lf 52228882882575) (lf 52228882882575)) (node (lf 5436448841) (lf 6051207677487115059220) (lf 5436448841) (lf 5436448841)) (lf 9372063017957968363734) (lf 1144030862041055299)) (node (node (lf 15772016811) (lf 85222217941014) (lf 15772016811) (lf 15772016811)) (node (lf 1810635) (lf 1107967979624923158) (lf 1810635) (lf 1810635)) (lf 3383707) (lf 12886327468))) (node (node (node (lf 10000343173) (lf 1144030865262624852) (lf 10000343173) (lf 10000343173)) (node (lf 1548349) (lf 17181925480) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1098986069003272260) (lf 7047258181) (lf 7047258181)) (lf 3219847)) (node (node (lf 1543675923) (lf 139650862661710) (lf 1543675923) (lf 1543675923)) (node (lf 57729796874311) (lf 936825694213242892) (lf 57729796874311) (lf 57729796874311)) (lf 16577880275) (lf 12885540931)) (node (node (lf 417827) (lf 137997836812296) (lf 417827) (lf 417827)) (node (lf 64327135158293) (lf 140747420925972) (lf 64327135158293) (lf 64327135158293)) (lf 2056427) (lf 1144052852273938499)) (node (node (lf 1071961176664260750) (lf 1130512369261789222) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389402717) (lf 891802892078989348) (lf 8389402717) (lf 8389402717)) (lf 3522845) (lf 105565331488822))) (node (node (node (lf 10134560903) (lf 963875885453852724) (lf 10134560903) (lf 10134560903)) (node (lf 12953575599) (lf 738665109437841416) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 140750776762438) (lf 7047274535) (lf 7047274535)) (lf 107212987531294)) (node (node (lf 1237015) (lf 963880277192065096) (lf 1237015) (lf 1237015)) (node (lf 110514274869385) (lf 6125057700878335901710) (lf 110514274869385) (lf 110514274869385)) (lf 139104933028021) (lf 954873085252239432)) (node (node (lf 100617059360903) (lf 85221547114508) (lf 100617059360903) (lf 100617059360903)) (node (lf 1761367) (lf 738672806019235862) (lf 1761367) (lf 1761367)) (lf 141304358953199) (lf 136351120080926)) (node (node (lf 99517816152213) (lf 129752774836280) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054863) (lf 1098969576328593446) (lf 6376054863) (lf 6376054863)) (lf 3178821) (lf 116559775957068))) (node (node (node (lf 9597722763) (lf 105565330702390) (lf 9597722763) (lf 9597722763)) (node (lf 1663171) (lf 891787498916200456) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 1071986461069115480) (lf 16040943787) (lf 16040943787)) (lf 13087801516)) (node (node (lf 118209782145171) (lf 1144031961552699470) (lf 118209782145171) (lf 118209782145171)) (node (lf 100344827939109294114947084) (lf 140747018272782) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826975162455) (lf 16644595788)) (node (node (lf 7046897703) (lf 1130511268139532302) (lf 7046897703) (lf 7046897703)) (node (lf 1108007568553951382) (lf 1107967979624529942) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224751809) (lf 1117002669354450974)) (node (node (lf 65424633159703) (lf 140750642700356) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457348696) (lf 107758045659192) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359063) (lf 138555109507196)))) (node (node (node (node (lf 1335431) (lf 123158188638304) (lf 1335431) (lf 1335431)) (node (lf 1548443) (lf 10402725976) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 7674737355146901635140) (lf 1876131) (lf 1876131)) (lf 3211625)) (node (node (lf 95668115988614) (lf 12885540940) (lf 95668115988614) (lf 95668115988614)) (node (lf 127007083520135) (lf 1153011673955860492) (lf 127007083520135) (lf 127007083520135)) (lf 1144045712696983726) (lf 1144013269854871604)) (node (node (lf 10671546511) (lf 1130484879457419272) (lf 10671546511) (lf 10671546511)) (node (lf 15101206729) (lf 6125057704176870785044) (lf 15101206729) (lf 15101206729)) (lf 9372063017957162926262) (lf 1144031961552699459)) (node (node (lf 846771849111306380) (lf 1130538756467507222) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1827019) (lf 747687704002871332) (lf 1827019) (lf 1827019)) (lf 3195157) (lf 123156980662368))) (node (node (node (lf 11074117765) (lf 1144031964774252630) (lf 11074117765) (lf 11074117765)) (node (lf 12953559221) (lf 5239505895649074839560) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1153055658179723332) (lf 6778560549) (lf 6778560549)) (lf 3506557)) (node (node (lf 7748434236364146507923) (lf 1144030866470584404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729259986953) (lf 1062926485121859596) (lf 57729259986953) (lf 57729259986953)) (lf 2007157) (lf 117660831973462)) (node (node (lf 1466531) (lf 1130538755527983112) (lf 1466531) (lf 1466531)) (node (lf 64327135043605) (lf 1153030366190682132) (lf 64327135043605) (lf 64327135043605)) (lf 114852565098911132447113276) (lf 105564660285470)) (node (node (lf 12148170899) (lf 1130533259983028262) (lf 12148170899) (lf 12148170899)) (node (lf 8389369933) (lf 936838889426518052) (lf 8389369933) (lf 8389369933)) (lf 3473695) (lf 12886310988))) (node (node (node (lf 11208351879) (lf 1144019870549000244) (lf 11208351879) (lf 11208351879)) (node (lf 12819292319) (lf 7674593206973476683784) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 1062963868517204048) (lf 6912794663) (lf 6912794663)) (lf 954870333990141982)) (node (node (lf 10256777044238822162438) (lf 1144050658216755272) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 110514207752328) (lf 738668411193950222) (lf 110514207752328) (lf 110514207752328)) (lf 139104664461525) (lf 136352865214536)) (node (node (lf 1035927981531652258) (lf 137998105378828) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 65426915254295) (lf 9002749780780306956310) (lf 65426915254295) (lf 65426915254295)) (lf 9445881521099197104318) (lf 1116991674238009374)) (node (node (lf 134702859460757) (lf 17181925432) (lf 134702859460757) (lf 134702859460757)) (node (lf 6375989279) (lf 891803992664358950) (lf 6375989279) (lf 6375989279)) (lf 3293509) (lf 139649520484428))) (node (node (node (lf 13624500363) (lf 136352328237110) (lf 13624500363) (lf 13624500363)) (node (lf 97926681115943860034904130) (lf 936823496263729160) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16980484331) (lf 11543347267)) (node (node (lf 1237141) (lf 1117010369559838804) (lf 1237141) (lf 1237141)) (node (lf 61028197556295) (lf 882783599270068238) (lf 61028197556295) (lf 61028197556295)) (lf 136905775538359) (lf 116553870327875)) (node (node (lf 860197) (lf 85221681463310) (lf 860197) (lf 860197)) (node (lf 53332287348821) (lf 7674737329858134196246) (lf 53332287348821) (lf 53332287348821)) (lf 17249018081) (lf 1134993975838081054)) (node (node (lf 135801968320663) (lf 108862053744710) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345490641) (lf 140750642249784) (lf 141302345490641) (lf 141302345490641)) (lf 3277145) (lf 105565197287476)))) (node (node (node (node (lf 1597587) (lf 123156980039756) (lf 1597587) (lf 1597587)) (node (lf 1564827) (lf 17180876888) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 1153030369411907652) (lf 1892515) (lf 1892515)) (lf 3309933)) (node (node (lf 5435940877) (lf 16644571212) (lf 5435940877) (lf 5435940877)) (node (lf 8486466154191170060422) (lf 7305793435686459179020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17248919761) (lf 954870335600754742)) (node (node (lf 8191210140077751713934) (lf 85221278416904) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14430150867) (lf 747678907909849108) (lf 14430150867) (lf 14430150867)) (lf 16712122612) (lf 1135030259721961539)) (node (node (lf 8707709974640019669132) (lf 882795697320525860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2056403) (lf 891802890870915108) (lf 2056403) (lf 2056403)) (lf 3277079) (lf 105565197271092))) (node (node (node (lf 13221798021) (lf 138555109523580) (lf 13221798021) (lf 13221798021)) (node (lf 16980091061) (lf 1152998479547695112) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 9076734941847163109446) (lf 16443547845) (lf 16443547845)) (lf 3408255)) (node (node (lf 12147925139) (lf 1144031965982212182) (lf 12147925139) (lf 12147925139)) (node (lf 57730333745221) (lf 140746884448268) (lf 57730333745221) (lf 57730333745221)) (lf 139104933028083) (lf 16644571203)) (node (node (lf 125906229436549) (lf 747682759690207244) (lf 125906229436549) (lf 125906229436549)) (node (lf 134705007206597) (lf 81370840498196) (lf 134705007206597) (lf 134705007206597)) (lf 9445872513900345131196) (lf 963864888861179934)) (node (node (lf 8929043885775664726162) (lf 138001863180344) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980386013) (lf 1062939679261524004) (lf 16980386013) (lf 16980386013)) (lf 3211559) (lf 123158188621920))) (node (node (node (lf 13356032135) (lf 136351522078772) (lf 13356032135) (lf 13356032135)) (node (lf 17114325151) (lf 74772696727560) (lf 17114325151) (lf 17114325151)) (node (lf 16577781959) (lf 140751447720016) (lf 16577781959) (lf 16577781959)) (lf 1008893184392585246)) (node (node (lf 14429642899) (lf 136353669611596) (lf 14429642899) (lf 14429642899)) (node (lf 128656485138570) (lf 747675609374965774) (lf 128656485138570) (lf 128656485138570)) (lf 9298276040563618513108) (lf 13086867532)) (node (node (lf 319525) (lf 1130537656284774412) (lf 319525) (lf 319525)) (node (lf 103367511432038939215151126) (lf 747680008495218710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304359002337) (lf 900825489194156062)) (node (node (lf 1098981675319574676) (lf 1130517868833275972) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101321375) (lf 91266445148198) (lf 15101321375) (lf 15101321375)) (lf 3293511) (lf 139649520484430))) (node (node (node (lf 9463480452) (lf 1117002670965063734) (lf 9463480452) (lf 9463480452)) (node (lf 117111478853765) (lf 1098953083654569992) (lf 117111478853765) (lf 117111478853765)) (lf 16980484269) (lf 139649520484419)) (node (node (lf 1302683) (lf 1144050659022061652) (lf 1302683) (lf 1302683)) (node (lf 100949364644900102929465358) (lf 891790798524825614) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905775440087) (lf 123158389325902)) (node (node (lf 466953) (lf 1130537656418992142) (lf 466953) (lf 466953)) (node (lf 12691792317210438565960) (lf 936831191771381782) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3195139) (lf 8265105202209998159902)) (node (node (lf 1107986125593821334) (lf 1130533262130511942) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17248821469) (lf 1098987168514752568) (lf 17248821469) (lf 17248821469)) (lf 3391835) (lf 100067235692598))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135007173333450806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 516157) (lf 140750776918086) (lf 516157) (lf 516157)) (node (lf 942183) (lf 6980042808) (lf 942183) (lf 942183)) (lf 3318163)) (node (node (lf 5301723147) (lf 109964048302152) (lf 5301723147) (lf 5301723147)) (node (lf 1026937276495052932) (lf 639588118806249484) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 17114718443) (lf 123156980039747)) (node (node (lf 156136825651212) (lf 9372081014206750490710) (lf 156136825651212) (lf 156136825651212)) (node (lf 5436465229) (lf 1062927584633487374) (lf 5436465229) (lf 5436465229)) (lf 140204310323415) (lf 963886881576763476)) (node (node (lf 11611234443) (lf 137998642249748) (lf 11611234443) (lf 11611234443)) (node (lf 12765696389844770111562) (lf 140747555405846) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3449251) (lf 9371954882630858309662))) (node (node (node (lf 2483200005) (lf 139649654702158) (lf 2483200005) (lf 2483200005)) (node (lf 1400987) (lf 138004682096744) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 107759119564868) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 663561) (lf 123158187999310) (lf 663561) (lf 663561)) (node (lf 57729259987013) (lf 7674737324360576057356) (lf 57729259987013) (lf 57729259987013)) (lf 17181802704) (lf 109964250579016)) (node (node (lf 303139) (lf 936833943771676680) (lf 303139) (lf 303139)) (node (lf 1744981) (lf 81369766494228) (lf 1744981) (lf 1744981)) (lf 2072827) (lf 138555109113923)) (node (node (lf 855780147877691534) (lf 91269867438118) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810525) (lf 140748494667812) (lf 1810525) (lf 1810525)) (lf 3440925) (lf 136351522848820))) (node (node (node (lf 4764917767) (lf 105565196484660) (lf 4764917767) (lf 4764917767)) (node (lf 8523341879) (lf 7674485120582419595272) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 140750776631366) (lf 7449944167) (lf 7449944167)) (lf 107215269904414)) (node (node (lf 14295670933) (lf 139654621298814) (lf 14295670933) (lf 14295670933)) (node (lf 57729796874249) (lf 6051207674188580175886) (lf 57729796874249) (lf 57729796874249)) (lf 134706483601589) (lf 139651064529022)) (node (node (lf 8412526040113556504708) (lf 1130512367516958732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1098999269653364884) (lf 1098959680724336660) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14093884496544902398014) (lf 105564794503198)) (node (node (lf 64325255864341) (lf 16845045816) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510338127) (lf 936839987327336486) (lf 6510338127) (lf 6510338127)) (lf 3359035) (lf 954873083708735560))) (node (node (node (lf 109960357789828) (lf 1144050656874577972) (lf 109960357789828) (lf 109960357789828)) (node (lf 680003) (lf 882780300735184904) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 134148204068952) (lf 16040960235) (lf 16040960235)) (lf 1144021518340046878)) (node (node (lf 14429642887) (lf 139654620758092) (lf 14429642887) (lf 14429642887)) (node (lf 59928551661581) (lf 936826793187803150) (lf 59928551661581) (lf 59928551661581)) (lf 9298276040562678857908) (lf 123151745384515)) (node (node (lf 319497) (lf 1130494775464869902) (lf 319497) (lf 319497)) (node (lf 135804116066455) (lf 82469278122006) (lf 135804116066455) (lf 135804116066455)) (lf 17249067201) (lf 1008911880251244574)) (node (node (lf 31339772698647) (lf 1130533261996294212) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690018385) (lf 1098969576328986662) (lf 53332690018385) (lf 53332690018385)) (lf 3457359) (lf 136354475638880)))) (node (node (node (node (lf 1597573) (lf 12886327374) (lf 1597573) (lf 1597573)) (node (lf 1564861) (lf 114359612014672) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 17180590136) (lf 1925349) (lf 1925349)) (lf 3514795)) (node (node (lf 86871016292486) (lf 136352865189960) (lf 86871016292486) (lf 86871016292486)) (node (lf 98531217821732469624815622) (lf 6051207673089068548108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17114718383) (lf 107215270084660)) (node (node (lf 1288081172555022350) (lf 698134917183275016) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 6510223437) (lf 6124994653782087483412) (lf 6510223437) (lf 6510223437)) (lf 9372063017957968363702) (lf 1144030866671910996)) (node (node (lf 8633859947400709554314) (lf 137998776074262) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 2056413) (lf 9076897045045469675542) (lf 2056413) (lf 2056413)) (lf 3375377) (lf 11678351436))) (node (node (node (lf 11074084997) (lf 1008923975952891990) (lf 11074084997) (lf 11074084997)) (node (lf 499765) (lf 1130534364192292972) (lf 499765) (lf 499765)) (node (lf 7852630117) (lf 1107993268392230980) (lf 7852630117) (lf 7852630117)) (lf 3375485)) (node (node (lf 14161191059) (lf 963886881375436884) (lf 14161191059) (lf 14161191059)) (node (lf 44535120453641) (lf 936825695286984716) (lf 44535120453641) (lf 44535120453641)) (lf 16577880243) (lf 13087801422)) (node (node (lf 1351843) (lf 85221278810120) (lf 1351843) (lf 1351843)) (node (lf 64327403610181) (lf 882786896731209748) (lf 64327403610181) (lf 64327403610181)) (lf 2072701) (lf 1144052856904466556)) (node (node (lf 1071961176664227982) (lf 137999850078246) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794717) (lf 891802893152731172) (lf 794717) (lf 794717)) (lf 3359007) (lf 1008906383632629814))) (node (node (node (lf 11208302727) (lf 1008911881727639604) (lf 11208302727) (lf 11208302727)) (node (lf 12953575583) (lf 738665112659066888) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 9076897071433748742214) (lf 7449927751) (lf 7449927751)) (lf 86866653634590)) (node (node (lf 47832447049751) (lf 136352864256072) (lf 47832447049751) (lf 47832447049751)) (node (lf 114912455614601) (lf 738668407972724750) (lf 114912455614601) (lf 114912455614601)) (lf 136905641205973) (lf 963880277192015907)) (node (node (lf 127005875364007) (lf 76974069055500) (lf 127005875364007) (lf 127005875364007)) (node (lf 48934106587159) (lf 7305649325995941199894) (lf 48934106587159) (lf 48934106587159)) (lf 9445881521099734106334) (lf 1135002774213197854)) (node (node (lf 134702322573477) (lf 138004547862584) (lf 134702322573477) (lf 134702322573477)) (node (lf 8523604055) (lf 140748628885542) (lf 8523604055) (lf 8523604055)) (lf 3195205) (lf 123156845822028))) (node (node (node (lf 13624254603) (lf 105565330718774) (lf 13624254603) (lf 13624254603)) (node (lf 1728707) (lf 891787499989942280) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 1108019656671527000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 109962706092099)) (node (node (lf 118208171532423) (lf 1135030259721961550) (lf 118208171532423) (lf 118208171532423)) (node (lf 61028331806791) (lf 7305793436785970806798) (lf 61028331806791) (lf 61028331806791)) (lf 69826975031351) (lf 138546787221571)) (node (node (lf 7046750217) (lf 891790799799894030) (lf 7046750217) (lf 7046750217)) (node (lf 1108003719927611542) (lf 882787996242837526) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17249050849) (lf 86866653708318)) (node (node (lf 135801968418983) (lf 140754334285892) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401457348688) (lf 107759119401016) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424599) (lf 139654621134974)))) (node (node (node (node (lf 1597575) (lf 16644571310) (lf 1597575) (lf 1597575)) (node (lf 2056381) (lf 16845176920) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 891820484265033796) (lf 1925351) (lf 1925351)) (lf 3260777)) (node (node (lf 783713206178758790) (lf 116561118134348) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1035945575462789314) (lf 7674593209172499939340) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 17248936173) (lf 1144021519816441908)) (node (node (lf 14966579351) (lf 738675560167014408) (lf 14966579351) (lf 14966579351)) (node (lf 15034097864) (lf 7305649324896429572116) (lf 15034097864) (lf 15034097864)) (lf 9372058511608756486326) (lf 1144031966183538774)) (node (node (lf 1062952877763674276) (lf 747687708499165220) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 2056415) (lf 747687705076613156) (lf 2056415) (lf 2056415)) (lf 3277077) (lf 16644423852))) (node (node (node (lf 13221601413) (lf 136354475655264) (lf 13221601413) (lf 13221601413)) (node (lf 12953559213) (lf 7674476113383164837896) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 936857580050448454) (lf 16443613413) (lf 16443613413)) (lf 3539325)) (node (node (lf 1220629) (lf 1008923977160851542) (lf 1220629) (lf 1220629)) (node (lf 48933703852101) (lf 1098955282677694476) (lf 48933703852101) (lf 48933703852101)) (lf 68727329300533) (lf 123158188548192)) (node (node (lf 1351717) (lf 698136016963354636) (lf 1351717) (lf 1351717)) (node (lf 102762974726248130400632852) (lf 936830092259754004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304224719085) (lf 94568603811870)) (node (node (lf 16308936883) (lf 1130534359494672422) (lf 16308936883) (lf 16308936883)) (node (lf 761933) (lf 90166933520420) (lf 761933) (lf 761933)) (lf 3490079) (lf 12886310990))) (node (node (node (lf 13355835527) (lf 98961281613876) (lf 13355835527) (lf 13355835527)) (node (lf 17114325175) (lf 747672311913824264) (lf 17114325175) (lf 17114325175)) (node (lf 16577847527) (lf 1071971067906162768) (lf 16577847527) (lf 16577847527)) (lf 963857187447791646)) (node (node (lf 84023517546408279781031942) (lf 16643637324) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 114362699792520) (lf 8781388847497343172622) (lf 114362699792520) (lf 114362699792520)) (lf 139104664461493) (lf 1135017070347386952)) (node (node (lf 1035923583015338118) (lf 1062934733606715404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 65426781003847) (lf 9076536757075279380502) (lf 65426781003847) (lf 65426781003847)) (lf 9408965512754617893054) (lf 9297969747952281223198)) (node (node (lf 134702322458773) (lf 891820488761327684) (lf 134702322458773) (lf 134702322458773)) (node (lf 8523603999) (lf 936839987864404006) (lf 8523603999) (lf 8523603999)) (lf 3162439) (lf 123156845822030))) (node (node (node (lf 7453250302387237781643) (lf 1135012671428460598) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97926681079912863791333380) (lf 1153035862943596552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726061) (lf 13087637580)) (node (node (lf 1237129) (lf 9298122900026426048596) (lf 1237129) (lf 1237129)) (node (lf 61028197523471) (lf 9002893891570336563214) (lf 61028197523471) (lf 61028197523471)) (lf 140204444672231) (lf 117653516173379)) (node (node (lf 3825508361) (lf 137998239596558) (lf 3825508361) (lf 3825508361)) (node (lf 53332287348809) (lf 891795195497594902) (lf 53332287348809) (lf 53332287348809)) (lf 17249018049) (lf 136350045683742)) (node (node (lf 855784546461073558) (lf 138001997561926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101321425) (lf 108857557303352) (lf 15101321425) (lf 15101321425)) (lf 3293529) (lf 136351522865204)))) (node (node (node (node (lf 7158066364012550996100) (lf 16644423756) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2056383) (lf 17181925464) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 936856480538820676) (lf 1990891) (lf 1990891)) (lf 3244399)) (node (node (lf 122889) (lf 138551351017548) (lf 122889) (lf 122889)) (node (lf 1035945575395639430) (lf 7674728317161321299980) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140753462198480) (lf 1008906378532118582)) (node (node (lf 1581215) (lf 137997836550152) (lf 1581215) (lf 1581215)) (node (lf 14295916691) (lf 747678908983590932) (lf 14295916691) (lf 14295916691)) (lf 17181909238) (lf 1135030264486920288)) (node (node (lf 1062952877763625100) (lf 90170356203556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728667) (lf 936838887815708708) (lf 1728667) (lf 1728667)) (lf 3293463) (lf 98967589847092))) (node (node (node (lf 1543577607) (lf 139654621151358) (lf 1543577607) (lf 1543577607)) (node (lf 16980091053) (lf 5534662808028219293704) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 1153035867104346182) (lf 16443547813) (lf 16443547813)) (lf 3506559)) (node (node (lf 14295408787) (lf 136354475802720) (lf 14295408787) (lf 14295408787)) (node (lf 48933166948361) (lf 6051198666989325418510) (lf 48933166948361) (lf 48933166948361)) (lf 136905641320661) (lf 16644595904)) (node (node (lf 810742502000967812) (lf 1130494775330652172) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121510330671253) (lf 1062930883168370708) (lf 121510330671253) (lf 121510330671253)) (lf 9445872513900345000124) (lf 1008900885134966814)) (node (node (lf 1482805) (lf 108862053597240) (lf 1482805) (lf 1482805)) (node (lf 16980353237) (lf 1098968476817358884) (lf 16980353237) (lf 16980353237)) (lf 3260711) (lf 16644571308))) (node (node (node (lf 1122313) (lf 1117009267900710964) (lf 1122313) (lf 1122313)) (node (lf 140750441922748) (lf 74773770469384) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 1098992666073170000) (lf 16577781927) (lf 16577781927)) (lf 1008913529518686238)) (node (node (lf 10671546503) (lf 1135023662652096588) (lf 10671546503) (lf 10671546503)) (node (lf 59928551710733) (lf 747675610448707598) (lf 59928551710733) (lf 59928551710733)) (lf 9298276040563618513076) (lf 116553870311491)) (node (node (lf 3825524773) (lf 698139315632504846) (lf 3825524773) (lf 3825524773)) (node (lf 103367511432038389123694614) (lf 8707610882799672016918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304359002305) (lf 105563720089630)) (node (node (lf 1098977826827436180) (lf 107762542116932) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17114587351) (lf 1062940778773020710) (lf 17114587351) (lf 17114587351)) (lf 3391821) (lf 1008923975818674262))) (node (node (node (lf 11543879818) (lf 1117015865104793654) (lf 11543879818) (lf 11543879818)) (node (lf 1026937276696404162) (lf 140746616012808) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 139104127590573) (lf 139651064365182)) (node (node (lf 1269907) (lf 9372081013107238862932) (lf 1269907) (lf 1269907)) (node (lf 100949364644900102929432590) (lf 936826793724870670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905775440055) (lf 16643637315)) (node (node (lf 860217) (lf 1130538755930636302) (lf 860217) (lf 860217)) (node (lf 1549287205854937160) (lf 9076734915458884042774) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3219847) (lf 1117010365935960094)) (node (node (lf 1107989974220062870) (lf 1130534361642156102) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17248821457) (lf 1107994367903711288) (lf 17248821457) (lf 17248821457)) (lf 3440987) (lf 100067235708982))))))
set_option maxRecDepth 524288 in
private def p18867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b4c1618ad48c770b8c67546338a4212a428f462988720a0a307c60f175a0ab45db462382fe05945cb461388b6055a307c2c305562eba0dec461037918361d78cde816732240594607826232fa302c52719d1172e1828ce68a6b148c29a427584c209d20a5c12902950a3e131828e8a9714942a545478a4a151a2a2c5250a8914c629185308a67148c29945498a4a152219fc2bd067d14de28c85368b73172c2dc45ad8b9616b22fec60f0bf9180e307860c8bef181c2fb45dd8c0e17722cfc6070b3d178631185e08b27188c2c945c38c52170a2c0c6330b01177e31985de8bf718ec2fd440b8c26102a1c3c605070d180630083868bf717ec1c345fd8c060e1a2c0c5fd070d001e2c08006851b115402482f10519339622c829683ff09ac0ff41e184d6078266ec0fd19c9327e1368cdc8aff09a42bf45b38a5216ca2aac269193d02d607f80b4896714ac259418f8266063a2a7c5290a9d154e29485528a7f14a42aa41578262055a0aac13102a90b7613682dc828f04bc0a34145825e05120a0c12f0281050e097814282a704c40a9428184d20a02143c269050d11be296846e8a7b149c29f453b8a4e14f214ec5270a7506f6135829c826b04d40de413f825e04fa08ec0fd0239150e2938542990308cc640428384d20a0a13fc26904fd07d602c81f499c7095c67140818a520202666c269199934a606c801e833f12a428b41998332084c0cf4cd98a02147265dc2cd19892ed60288cc4973f2ed40bf8b9e867f00a419f4c8780a2188622c8cc48bff10e431645c984a6321a2e0c5c90b8116861ef8cd883eb04c40fa8cba8957168406a433f84c210b4310432584c617fa059c4ab074a02cc19240af815e0e9219dc33f067509e613082789a4f08f4115415b80b204c40fa815a8a6f10dc29b45ff86a60a3a2f7c3870bde18a42ff4d1580ae32c266dc05d195d0d961b28d148c4f0f2466d461f8c4e187a2e3c43105ce3462106c63b0b8e0832692c0ad01770cc401480ba9a4712a42864ca7838e0cd405d45f98262329a1a5c50103f90d261a4838b069516862d085c90bf13486280836e850b09a41424d1f8442069a68ec213034d346e208850c8c5703542e6c5cd0b3318ac2cc462d84d200dc14145cf8b9e0cc431685f30705346623284729a2f02b406a441d8836107400f4d1586c20e92278c4f10849344e0f781f30455056609881589a23000c06a4537895214dc26e4d0f8b4a16c2686c18d04550086010837088a7098c2298351051d342e01d80fa9a13107c24a437184c210cc197827886df0dbc1c98370996f017465b4d07863a0db2310c33104f116fe2df80d4812b09a404a45bf8536176a0ffc45d00a20a720fec1fd043207fa14bc26b052d16762df829b8c4216720f0c0570535077e0f0821103bd329e02e8ca69a0b038c1f0836c99af0e3c1c482570aa5139e27d8cd689c3139c20884e086770cec1d24d038952137a680c495094533fe12981f699fb12a467c4cfb8a52149c2bd4515992208ac25781bc8a23144420c851482b7117c0ad419d849a32ca0c3c091030e01b40ce4cf988ae15342874cf780da01f267ac10100f91896316862499e701b40474cf18266061c00f428d84c60a32677c1b3045533b6098845b084918c60c281a68b0b18c42c2860b07d909de13082768baf18ac2eb44ab8a5612aa675c261085a0ae413b44ab89560e92674c4d90a7d339e16d83ab05d5339607183e1023902061f1825d0aa901fe03f800b0101338e29483df0a12154a670c4d5098610922d9c2510aa9161e1ae85870b65337e1f6833302091506293853f0a8212a421b84248aff00ec140457d800e15fc2be4cdd88d60b7214fc05b053d336e1f7854906cf18e4304429f84d60d9c22e829e99b3096c2ab4cd784ae154219ec1fb06da06cc18e80ca86730ce419e83a499ab0f940924cd3837608aa2fac4d30a39160e2c185f506fd155e294855699a309a4097803d003d327e21c8286800300140008c9e8b2b18b42ca4ccf846a0492666c441007a0a0a2eac6070ba9327e05d8c9f06fd01de08080768c2f185c665c6210be93326039808e998f071c42f429984d60a62662c26b053532f622c8461035132de1358cbc8b5f32dc2d74cc3890606b2660c2fb0b1216d22c6c58d0b5d32fe294815b08b6117c2ab4cbd88c20a6a65dc45f02b132e6098815a996f18ec3044cb5817e031400f4cb3830a06b2658c26b053d32be1358461053d178e31d85e28b2f18842cb461b8c4e186a656c4a909b9327e64f85949957149c2a04ca98c5a173a653c46102b117b631d85ec8bcf169430545898b12179a2c6c58d0c120fba2c3c5870bdd329611b8c8e99470dfc650c5cf193f18b42f945518a52154264ec5cf0c5a185264dc0fd0202023a64cc1850351325e206850e8b17162c31a4c9580f211c46474c9388ae143a648c133026a08aa647c185033516ee2dd862b0b99323610981a89903148c6404c8b8096019c005808e8b4b18cc2d24c8984da09bc1d24c87836632160c2823b0455320e1dc810499030ee42984095887a0a12049c0930022025263fc31d068d31f6319863098f7012c0474c798c7616ba63bc63f0b6f183c2db46398c7618e263ac079033531ce11d81968b570f1c1e587768b17162c2d543f380f61f421f8c3c707dd0e161f9838507e1) (ReplayFast.packedGroup 6 0x8cc299493780ba2eca487c3b90a6519a607e8124883b059c0c089b0882b13e41b443918cd2025c027804b0722026c4b4816512c90e464a081651279025e0168669126e055c04b42f78826105400f4157887200c41688282812f025c0978131132d025e3348157005e025c0bf81751331055e04b866901fe040400f817f04d60e641c8839f01f203dc1a2898106d626344dd89bf138a0cc41a98706812f025c4878936812f254c4ab8c9b044e08740d68a250cd2089c10a80971766055c4ba89f9083a0bdc01781950f21255e113821d0352025c04d8974926f255c64d895f014224da4afc0a512af252404d8c9b12e524ee25e84b2924303a407d46698cd2254c051892e922f05f44e4490f893200b23cfc0391b3119ce0ba89168cd318740bf80a3128118760bf891c8c0b119c676441d81fe040420e4417882e1202016c02d12ae026c64d8978805b19a410a822703360e441cf86050c3a19cc018802f005a0d1448782e70f9a1e7c04d8c9b12bd1e7e10a8223017207643cf490f924205d44f146738cd2181430e8c9b0136244a30ec90f005e19ca302c0a30c09175630e85d504ed2486490803d0062245a490c921005e267233bc3cb1b1919ce6d7893a8cd319a410a8227033619cc03d8da712a5025e08080fd012d19a610a8227033636a464d86688ce703fc08086730cee007a334c227043a069c33449979b5605d40b489969b57267c0ae89b09b5303fc0808131003e36a46d589569b5336a433b8dad1b5f05d44a94dad84d20b9c17289db04d2126c4f54da9882636a46d5c07b0ced369e10a8227033603fc0808da70262007c0ba84131b53050c49d4da7842a089c0cd821d035219a607f81010cd619a400f4605820203f404f808f126d114e1df823d0c090dfe1a8837f08a53696137826b06d5368e21c8437068536861f0850101e20db26cfc52d01df11ac1d240eb81d603bc00f4d9d879214941d785809b370c741a24d9983ae051a6cbc3ab05d9135e23c84750849131626284d7084936562f383ec9b27179c1f74d9185220b4a6c7c39b072a0db26c6c1130b5e0fb26c5c46905b9051e21f8146835f13e41ef8552835706bc10d81aa9b130c6c2fd4d878aca3616247825b0a7d35e61de8d789b070c8c05a4d81847232aa6bfc38b06d935f612483d70a9116ce1ef85b29af710ec0a14d53816e354a6bcc5731955330e0418cc2828310ec0a04d7789f6154a6bac2470a8d35ce24784e685db0b6c176456b8ad6133429e414d829a33fa6b8c47b08ee10926b7c4b5190135b611884b90a61357611f8d5c9ad7061412d81ac9ad309c41a14d67851a07f26b2c1b303b90ba616d82e89ac7031c1a34d5d877a35726b0c43d0505055622d81549abf0c7c05a45eb8b5a17aa6aec56f1a9d356e0ca8d59887605126abc233077211c42994d55863a0daa6a9c4b503b9354602a801e9a9f11f46554d4d98ee044a6a5c45d052d352611081969a8f09340d64d4589de151a6a1cd4305d5042605c81089a8717842d44d4188ba2ed269fc43f028134f601d86289a77033427481fa9a73162417d45b58b2616d269bc3310052328c13c4d35805e050a693c4e309ba06cc69340d3866a034a146c05505190a1622082849a67110401e8ad09a63055c2e481589a5f00e421f81d7028900de01b82809a5b110401e8286993f01bc64f418f88da063a142c03d050934ae00582dc99d30b2c3164cbf807633a2657c5e10c012ee606381dc976711840ab4b91887e05125abc1b304a607ea56cc38906d92b5e11d8c8e81bb037405a4ad386a60aac1474ad182b2055c0a285c902852b3e2208144958f086c0cd4abf8882050a2c1c32506a60dfe2c185da865300bc09f428d834a184a0f2c32906a60dfa011c28d009e07940118caf15a1008e0f2828d00460a845698b5715ae113c07b8ac7008e0d4c19285db0536013c07c8abf159e345c0f181eb02b2117c56c4b5795a6013c150845b02b2078c07c80f7157e2b1c02383531a2e0a6c2ed832508962b52192c04706492d3e30483ec969b0d4c5a64acd8496097a549c3ed0b02182a547c1b303b12a0622f815692c70d04143406b80d62d3a466c33f193a118a146c1e5051921e666585da8d9f0ef414e463b8852118a311c4591961183e2fd85a28b9f173c19f45e987760d12060c0c101690fa6012863a81a710cc13c4023804600ac069804f00cd0dfe1ac8bb886532d441a88b5681a7339c19480f701f2034c146cacf15aa05b456640d3973e0a345a68b9d01a62e82146c37f051a0bc45d7816d17250a36466828d1a562e4a146c04303ce33ac0b68baf16360a341a983e78bb60a6c68b437f96a605b45a54329973e32fc0f2c0a1173d06f63118ba302d22e42069c2f106a62332035c35306aa2eca011c0f70c1e2a042f48b9f15a62b545638963037a2b44131804706a6112c367828f0bb2176c14d8ccb07020f9c1f480f9157e2b3c05680231a2e034c2be81e506fe01ac08983290b720e1a0decac700a207fc0de8ad9159a07b41aa81fd10f1183e67385e901ee2e7c54782f10c1d2a3e466860f013a2a3c1a98a929a570d4c5ca4ceb97422edc0b68b9499d30d0404a4ce780a20a6266fc5130a1a0954548c3e30239183e04e8a908bd32e7c2f480510c1d17a65cf82990c1d07a60f381e916ad17062e085e8997f)) (q (ReplayFast.packedGroup 6 0x61400a8527047619a464281cf08fa065a4d2c491128237a24c0c527139202041f184571bd9250600a823b09222466126857104bd245e11d81391c29244e2af825e91e315c423e84a08923124400a487380f6040a248c493106d005600a8491049a37a2411c36f009e26023c3c233133d1c960be818102ce2f2a248c0150922094440a47219bb21c82248c49110291c8605b865f8466320a248c0151c12093c121883b0e9612442d18c791045196e19084f3098206da248c2331b9107e6570816515d900564ea801503f236fc45f41f9802a049400a84910d6e1aec4ea80fd0cb6053c70981f90e4233ec09d89a48cb703f400a88c309221adc35d89d5030a38244398db30bf236c422f8e170c720f3c45b80e306dd124600a8125002a1aec35b89d5193203f46d94015823e08ec4ea825f002a04c47048491029e33d42b387210cbe1c9437e824907ae196a390ce130a5614b4212449193aa047c11d825f1c1212442b3878711021c84478465b811238742d881128c3b245c30e892e892338244ea811f0476097c70f801502620614248801700aa013c0d6849b1b66245c489892689230564246819d01061e1412489571c3a16c200ac9d5023e06140d38c990cb6124400b8015009624646d94721848a08cc6cb8ddb0b6112462488c9b0e4112460c2823b0a52023c64d8cf30036065409d84908cb706140d38c9918ee196c32f8db31282246263bc24918ed387e11d857704bd38761198dda9c3706cc0fb47218e4a1c846d94ddd846637724eac9d51029386648f817f1261385e1dc82330476168c3178c83134e35bc29980b700f2077423882210335275611d825f0aee20da4d2c9d5145a05e44d24de587a209241e780cf1bc9385601581949c2717244afc02d072211c44af4e09918208ec41c824d1c12097a63bc185034e3264041848318ee255a708c24d1c152a060278a809c1f06b40d3845b1c1b013c0ac4db399ea12242468db31939382e2b3825e9c1315dc4844db38a5636ca63bcc771af9124612d849099eb11ec67a4e0784b2123c6f58db09c0b140407881fa9c070ed417285329c0303dc1b541f9836634a42e4852b03f137fe28485569bfb13346fdc5690a4107e60d985c904a614b40fc4df986562a326fbc4d31beb031c0ef4df388ae145a6f8c4e90906152a249c5691be1124624984911b6537c623e89ba9333020424389988343094c07e80e1137e08ac0d089969bdf343c4cf4ded991215026f5c25b092606a422f8d8c9bd309640924de781e603ea6f2cc77022134ee5108d3b0221378e08a80fa9bc303dc4cb81249bbf123c0404cc39afa330c4ab4ddd877214cc2c589a69bb731f42d283b9134e14cc03c847115ad06262968189045534a611d813b09a2076a411c82312ad037e06f8d289bb316b431b8d6e9baf012c0334dd589a214826e9c56109cd036606c8d5e9ba303fc0da8c849b9b0ee41198dcd020936e60468db89b9f04e406181de9b9b162c6404dcb8106265a6e4c99f1039371e09c8cf69b8b13740ee4dc383be370655f83489b7f15844ce84f7091e139c12d81851b6136f611d8221039a06526ddc2210426076a6dcc08b003d36de05e801e836f06dc2594db5836e076c0ee80390285168627c85a09b6708ec6428c91036e10926d8c1a91b5a06b26d7c05705a936b602a81589b5706dc1154da984d209ac1694da788221034289460780b2181a411c82301121d2a256c4ad0849366616c82d300a232c20a9c04f02a5365e04483d5022536361f1825d0aad0bb618382ec9af332046b6c0b7096a0d226b3c3d10225358e2d2899e9aa709541154d51819e0f440884d45818e0d22699cc9d094113fe0d980e103f507e621284f5029e07e227ac4f509fe109267ac23b027606140cb4c9d8912123421246278a4a189a4ebc24d13ad173e15e85ce991b0c146cb4ad3808e2b4a510c3d714410f3e12383ce937708f44dd49a78466269a5d9c3b11ad9008615f802081a700a40694963887a258a55fc03d157d2a4611c8d78944b33342ff8194944309242a349f984660ee42d28c7d020a354c64043cf879e35124cfc3b7133d27d61e283af07d927c624789518ac202024a6c951129a0e922c3c5870221278e1f1825d0aae03846b3899693af323412f49cd86ce151a4e4c3e304ba154a4e2c4d31ac526fe070825503ed26ee266853a936306a40d6806d1aa1269e1dc8106934701ec443499f80f6041a4cec25b091e1542278c4f709e1266612e83e30102154c24584f0932f0974548498d87aa33040874191887606440a149638076258a4c0c45f02b125e6027845f1a6519ce07f81010ce525d6265853c92270284489497392e627d44f882b713ad25ce4b989df0556276a4b9c2a50546282a4b4c0f706d919ce0978035003d10761658ccc805b00b43398969123a025c20e805512e525a60c08173133d19ce4b48391125e247433949738302027c4ba49178302245a48ec03512e5246620e892f123205b448e49738876064c0a1496992d20024015809692d325cc4e4896902ca26c24b9c96902fe05a44d34969809e33d404b496585a6019a17bc0ff02020bda016c02d134628840bc89cc805b2594004803500592596080807d0721257e1138215020201f403f8035032d255e1eb811292a7118c64e83e89283012c64d493d8772) (ReplayFast.packedGroup 6 0xa840334923924624a44fb82a3141924a615b82a513e5248e4ec89dd0556278220ec2a11246398420e49239d3e248c67489e492473a7c15082c9199a278220ece9f124624c4750841d12513abe316819a9d3f3a7c16082a1057a39844964e9f9d3e24c41508e609d5b0b244fb4eab99da128a73dc52d0a5609ac73d4ea9856224b2753c37f064e34b2752c49b14593a8e295852908be1432750c2c312593a7e15f8a1699d31104051895519d2029c5084e9d87fe283274dca17056a24b254cc9c70562270254ac0f7132528f6296852b025e09a42208424885f10bc19782e104e915ce11c85728c7f126c03f8abd0c7e01fc54a849b14792a5654a849b00fe05a454c4a95862a01fc24d8e5f02ea2a5272fc04f1cbd30fe21e8c7e8c7f126c03f8181157918962bb8e248b6f16dc31f456b847a0ef42b544bb897618942f945ef844608740fb45d58baa30fc60e82b7188d17562ea8c31054631722eac28905563a6a1afc5ef06bd171e17380250baa171a74dcc25054a30fa2ddc5bb02953a661ba89f49d2f0eec1a14e95816e0d221b3c3cb07de0d9c5104177973e29cc0bb8c009d270f646aa4e9187261002747c0f90691371e1e48dc69d1b303c5dd817714f515ce2b9853c98ff0eec63f4d0f8cbe343c088497583662ee22b6c56d12e93a2e2b48aca9d1308bc0824873876e21ca23fc23f08fd33f628c8cfc81b302fc06c4227844e00b42388215033526c609989b09d0f091c3fd4e8582ea05745ec4e83855239946fbca65057229e2690c0e91a41370606384d31b8237da383c7070da20dd4366470786ee0de438340dd817a0372740c3c907960f143c14e7f887a0a1a63ac9f9134e088463a4e7d813e026c0508a36946b029c0528a349cbb39741f74e7b88c2109273cc82b06ea20ca73bc3cb0b46169463c860b022602841f74e758492189a737ce6f1492028c5434e7383ea0da2738c2a914bf299452f8a789cdf026c04f8a389c3b0e6c1c683469b8f27341f741db8432083c0ed4d498476065c6e3819a863f01f409c8d491c39030618f80c09cdb0c7c0794e6b8582307a570c0fd15c1386623e854294bb38640be8181139516362c689568553297461382a91881297e1538a6c94bb0ad41608c1681bb0c8c06e4a5781d2386a529ca5302fa05fc53c4a5394ba0604603477f80f622823bdc77b06ea1dfa482c90506ea23f2392c72514ae05a40bf8a5294af1c9452b816514bd043e1e5858d021d03060da80c081bb06d406e4417881a105a734c0310505399e4cf880c9b6f00cc6db4e65986e314c15a8a729cc710e413f4e6180a2397e01780669cbb16bc0884e5b805e375a72cc43d09b9390672088b89caf038c1b54e55875a0eac47244198832103426e405380a6012c07d4e5387de16bc0894e51875a0eac1d488de9c830dd44594e3583ba12a46e2caed1b890d6e1e2835a9c47343c64a40138026002406544bf897e388a565c3bf1c6902c607e80b10239243e11985a518fa269c48780791c8102c6058822a8a2b2b7c0f38aca83e3063c28a40b183e202c2641c00b1905393e0058009011d12b664484ad074911fe23f84c90a7502c60588135895e04d2084c22f07660422718c43709c916762ce814a9a7f094c71841419a7e050429d4e3d8472092c71e4975847225d2726c4f309fa35c2440c245049222026f7cdef1b2d392e11f822a89c710f42714e49887a349a723c07305b9391600c80130121390e11b825e9c8311c40cc4e3f8a12341a258c4b1064604d25c8c47d172214ea717c24d046e38ba0cfc51f033e1482661cc790c72330a29ac471096a14d2715cc8109d238aa2c5cd510b162eca71ec56d04bd25d61df89749c7700ac03e44cb8996146a71cc4a90a1d0bb61db82ec9bff132414e425784ae37fa71bc4cb0a4138d6265829c9907002404840f184aa03c20d1c2331905063e0d1818e93c713ec4f14e339a1e255a718cc790c7233ec1108cc29c5f0614567863d0b62330a716c50101d20d2c49b836e9c5712d428d4e29805e03ea713c4cf0a41354611783b301720412567c2330772169463e8ace998709246614c95848a3542567c9a7192a14ca2e1c5a50209169e01e8ace8397169c2e181ca9907169463e8c83038e3202712c24d04bd388e26784249723066c0cb8035172138860de8e2102e705d40b98a5e9c4305c40de4e1f84de09a41a14e1d806a00cc0ec4ddf8ab6377a70bcaff155a02645394e1383ba00e40ed4e0b87ae09240884543847a13641df85429c1303e470249578492255a702cdd9005e07626f4c29105ad04f609e81de826704cc09881a89bb70f7c2ab4d4d9afa09241eb8d4c9bb3076457681429a1b14b46864dcf934a06aa35bcdb300b2069a00ac0150d6e1ef26e4c2451b2d1ade00a82350d6e093412f85770fcd36ae2958daa9b6706b40d38d7788b605620c7c071031d354e2548c9709b934ee12a8e048dcb1b94374801e99f70f5c1248c790c7234ea64dc2571aed2bb60ec843f03b92b860d98d528c7f18fc2a549d58aee1482078c3e101e204724d2c45f0a1d25061288e0a8d6f00543ca466987120d122c3c39d071e0d12248c3e319110c6e18d83d10b0d0536025804f034d0396072814c802b250435b86bb0922005429389a51ba206144ea8dcf024a19a46dc8db30359275624889a51282))) (q (q (ReplayFast.packedGroup 6 0x34bc51e841d1a5a06fc193818302da2454492891b0002117c49a416b81ae000c2d3803d083a0e5c10f838f044a0e741688e5b1cbe39840338285138a01346aa81f7064a0474468887d019e1db206bc00308822afc114821701ae0b440ab8eae81af01040018441025e035c4fd8e7b02d624c206bc0031a5a010402e80030b4e00fc6978a3d037e1074193898712620004515845f02d5034e66680028083034c02089ca81a701740018a3d088a00f420e82d11cc2019c14289c1009a0c9c2c1898e8083000c220812f123e01044e08e7b02de26a2020c003123e017420e804101a63a9c4e940d3800628f422f81691351017600189c7199a0b444968183142d00fe0018d2d0006169c10b82251771008601f8003147a008422f805c8043008406980030b4e00fc2fa8a3d072e0e7402e846106d223ac18388e2804308041a6802101ad08064e7803e8043008400182cd19cd035e01080d706a60d4407b899481af280c1aa80f71321034e696800280bb05a40bf89a8807f00840018a1700ba27ec51e85a7088209a4296852b072e0e744e58165136633b422f8a2714560da4177835111d617d46964021814e0084499891d014a2442010c00308e209a422080a7004224c4181852d0a5605a4755891a8043000c51e805d007e116c01080d313f5008601f8003157e11c411482170336008451e845b01ae0bc447c40d7800628f401f845708b62afc2388229042e066c01080f7043e08a40d3822504021ffc050896712c207b44bf403f88e200fa010c0030b4e00f41348225073a04bc010405d80060b347304021809601b46798cd101be36dc05a40038006029c010400380ba000c4fd80d3000600844fd80d70606128c0018021051a02844b840d7800627642168021083a24744a383e91952185404d897101a60a344ff844708c5034e0b489ac80bb04bc02e80d701a624cc21d8e7b02d2246a069c021005e034c1b3827512b233dc050897a84eb034c13a8367143204bc295852d04d628bc22c8425087e28c41978473085a008417183e919521854028841d08c6113420289b486cf09ac296852b025e10ec73d842508b205a44db427584d614b4295812f13ce27a421d84590849034e0108433088e008420e842d08c6185465483e904ea0cfc069837b1a5e0d9a13ac3a1072e0e3c1ce837e81a710742238021085a118c30a8ca901a60cbc13a80f906e111ce1c7839d0b0e34bc1a140d780ba0084511891d11ed01761358021083a14b4295812f00ba297406b89e5144e1164212843f1452285c21785d30b2e03dc07c8993130e272c0e38d2481af035c4f48473135605b44de447380420a34050896c81af04bc06b8e7b087e00842398a33051a02844be4473825e035c73d843f073a0e3c1a1802105c201442028335065e03e44c24405825e39ec21f85f908c232c466c88dc81af0084170842908e209ac181841d0a5a14ac09784a308b2109421f8169137226bc21780d70ba2101430d847281af10bc65486150c7501762388483004200fe18184a28043000c47a87c5004224e44fd40218f8a000c4fd87c5127e289c4f288f5125210c4135841d0452087c09785c712aa00d44a1893708c217e402e8e7b035a26c465881e3087e33cc055834d01da28a40858993142e00fc06b85cd0041250e4e5816b82d626ca49fc7c51d4a23d23e2c8f5127e1f1452e493f800605fc4e04929800624a44fe849d141124a64948a23123a255405189398f8a24c2494c12f127239ec21d8cb7059e24a249cc1690302246c3e2c2cf1cc1000e3e2800311eb2844466c17f13851f1646687c505c20b8c47a8a23123a255247ac8f5119a1f1417189388f8b23d400182890f8a02844bb828d1366059c49882d31cb51f1647a87c5127324e4050817f12d524e60018289051a24e401a81690302246c0258964927305a449f47c59272000c20e80790452085c0cd828905a61f1249cc8cd11ea107424b8939145923e64bb816912cd23d6466841d11f223d4517891d12b6289c49cc44b085a254a47ac47111e923e647a88cd123a23dc47c82e302fe250a47cc2ef00060a2420e82d3119523de052895491eb000c25148cd91f22792219c9e7123a02944a2437f943224744a6437b946224744ae437185c20b8c1b3c989123a24e2001ca5d13e610740018d2f06ce0dec1b8817f13050dee20e89f3000634bc47c836686e310744f980031a5e0d9c225842d11990d9e4f28987066203dc4c983530b06100c69b400186a200041bf400393e6107400189e514522a5421983531a6e03e44c34003800605fc4e8400380060d9c4f9841d089605a44d5832f0b050d9e00180f7064b262c0b6898e800727cc1ce838f0686000c28e817f072e0a241ce836913a623d44de4003889627cc20e81f500060c941bd400388be38340f1839d05120e5c4f981f506d613a4181841d0a4e14a42ec85db19520a6c66588f7008e23e4197837100060d9a47cc17f137923de0fa837b82fe263a1b3c35311f20dec47b80d7075a0d9a4f9ca17139f05fc4e34929939e060c49948f5865e0d4447a441d93e624a420e893113f60acc74d49f3925210744f982b51d5927ce7548924925310744f989fb1252107402789ad02da27da4f9c929009e27cc15889f702da26ba4fbc41d153127ce494804f136605944e54929805e) (ReplayFast.packedGroup 6 0x182c34c86390bc6151435782db05fa0be42c0808306ae03c435a40d7820a126c24c83af0606124424182f501ae0f2431383ef040e091c3058d630d35035e17a841b0846093c33380d7003a26ec287424f846a093c12f40d785ea1a8c135826f01ae007406680cf1b021c5c1c4837285eb08d4566410589220414395848306060bc435f81058932126c1818491090604141bd801d05e3047c2ea410595960ebc08286b3023e1852082c2f10c16169408242f187de0f2417a811f0d8d04161788627040e091c082863b01721acc71e869c8c771a3c71e868c8c6300040cb401d803a1cba30ac70f1cea19522fac0010452085c0cb45eb8472244a2eac3af0792189c1f782070492182c6b1864c8ba708d412f431b819e0c6a2e3c01d0d1510ce12d84328b2f0c141f7458784ba06ba248c4910b0e005c00d808f0b8e165a2e6c2371281171e1288433042625022cbc941046e19aa2c3c4910036005c0478683091e35ac3364491823e03f400784908b07000456844ff84aa13fa248c529092115ce11f847d0a75157611f8d4e86cf0d9c35d43379aa217ac19b44d9877e15c423e8d8086cf0d9c3444433891e06b21b3c367047210cc71244538ae2114a239c14303bd111611a8d64886715c41b3441d86b22e1220ac23507d7094412f43e98c1631f45d942f587860f241e583c505e90f7630482df861e0fba134c4d31a89003e06986bb04ea1a9c135800f04d2006c35f82d505a60c0c35586af00fa0b6c03d83dd077e0b7c36143dd8712034c35d83e9074e09ac13786b307d60dd41ee43eb84d20fac4a78aa10c1203e46fc85fa880b0ef41ed855d0801034e202827501a61b5c6ae8670880b09ac134831505a50fe60ba815d17b90fd61ec836a87bb380435a437b803a1b0a1b8c24d0c610d9e00e871e868b0ef419ac3d9080109d613a82a1002e003c033427584d209ac154827485e31a5c05c8e8885530aa415982c9057e306213ac27505e10cbe1ef83a484eb09ac1348275064b0a941588a6685e309ac1348a5e84eb2984136c2bd14dd035e1e582451cb9007600e827501ae09ac13482f104da25cc18183ff06f60a9450242f181ae09ac134892306060ffc1b882a5141109b6135826d04d209bc17885d507f60fdc1d240d784d609b4134826f01ae0c0c2ea83fd07f2248c4b983a484eb09a41358275064a0cbc00e8335056e0b0c60c433584d609a460a82bd18710cbe00e826905560a941588c20864b00741978311064a0cbc19a86e8865f0c9413a801d04d630dc1538c52864b09d41348c1f04d609a460b801d055a09a461342ef85de29841558a6285df0adc1528a6a84eb00741508316830708d4312401d85be007406987090b160d120b5c32b0bf5034e069801d03060d9c007801b00fa09d4177816b0dc201ec18a83fd15610bbe1fd83fd18b909d6007801b00fa060c1b38325065e05ac2d882ef00f60dc41bd8c8904ea0f7437986dd0c9a0dfe044895686f7282c1ff8a1a86e33a7450f4325801e006c069807d003a0d9c370807b062a2524558894b07f23222177c26d04de253455683f51571007617782df01a609ac00e8017001e09a400d86e50f0e16b416a8637190212d474742df85be060c192860b0b4a31f44d382e712790c961b383b907de0f0c1e583c5078e09ac137837a85eb09ac1378659082a199a16fc36707720bd437683ef07860b7a17ac18304d2182c197837e85bf09ac13783ef078a0f2437184150de5060e1b8836701ae08cc1dc801d002e003c134801b05be0bd40c1860b064a1bf437282db133e01ec6a142f585ea0b7c1b8836701ae08cc1dc87090dc20fa41f7832d9ac6182a192c3e907dd0bd619382df06e20d9c06b83b90a5e09a41e0832507d20fbc30585a518fa197c640833313c2277c64442df880a0d9c1dc852307120f0c19283ef0c12182c2d28c7d0cbe269c640893d083a0cb419985fb05be1b7413582691862305c17a849b1855107613483c306ce0ee41c4832507de182c2d289a7030601ec370432586ce035c134826f068a162c38483251c3d10166d480d287d309ac13783c5078e0f2437c84150e090dfe0c186e086e30dc41b380d70e360ee4135826f134e169430583ef07860f2c1e283c706f7194472b86f886e301ec37640d786e20ffc1fd80d686e309a461289dd13b60bc21b3c0d3060636a21a2c0150d210bc61fc83fd19110806185830f0db9060e2d28c7d1af2197a069c2f10da6034c18586ca81a70bc436983b904d6034c1c283ef03060f0c1e583c50d9a192436880e31aa9034e17882690c12182c2d28c7d01a6197c4d38c81127a02dc25a83490d9a0cbc19689e104010cd617182e11bb90cbe2d28c7d0cbe0cd464042ef84d209bc1dd82ef064b1c841a242f18d9208cc0078269003601ec4cf807d0b5a18dc64084b505de1b3436a8575154a05ac55c42ef84d209bc74b42758a520f6c6444201864e0ee4297852304d2277c1e08c890d920f0c16f85fa83070c9c1d680d30e0e182c1f783c307963694071864882d70cbc1988dcc81af09a44f589ef07ee3222069cc7d0b4a09a4640865f096a02dc19983490d99017618e86691aa9010626c8974807f0d146b08346804305d40b88c0680070ef42b9400180020084508800100422332000c00301a60b2c0b580d70082017400185a7007e)) (q (ReplayFast.packedGroup 6 0x16c41db86828d2332bc17543db84ce09941c385b902210ec634883db0762148c133826502461a5c2fd85a30f0e1aa234bc3d50d590f6e34b83bb0d361a8c18a840107b61a9e09186c48d47048c2b286c48d3709241eb852304ce099409186ad07721a6a34ec26704ca0e1c2dc85ad02260274083469b870e16e46cb46999a72180234bc1230d611a4609186c08d1f0f846aa42f988ba0be21fcc3f919d503c60788cde8d1b131c17e468b8a1a0472344c673076b179c18f426f876a09ba341c26504ce16020edc1db1c3519fe43188fb09722422339c3ab04dd19c61aa835116c507a60af81e88aaf2d8c5b6835116cd04be09785568af304bc2bc45eb825e17aa2eac12f0ba91856097861486af04bc1ab44ad825e12b2007c12f001d037e09780de8a8304bc2a0450d825e143227ac12f09e9172609785c889af04bc26b4425825e1092211c12f084510860978420883704bc20d40eb825e03aa209c12f08250fc609783f086f704bc1bd4367825e0d9a17ec12f05f9007e097801e873308741cc853e8cdb057c5f4466b98262f3c0b18ba68cd32afc01c83488ccf15dc4eb4659933e1f4a32ac99f11d119462fc8e7288cf129423384a68c9b013c017843f0b0519260dc8d828c8f0ed416d838683d702b40f580d48aa70f7c27c855904b6154a320c3df0c81132e2b484ca8af315846e984fb090e122c007851a826304c42bc41e58aea0792272c52b09c90c961598324885f0adc217464181d238fa31dc00112f10cd61dd83348327156c0c94631846e389202ac25b00a909d61dd8274808308f4020461d859e321a2e4c5271bd915e607e8980834314a40d044f58ac213d22abc3df0c2a154a262c1bb096512461288563035d036e0dc80db19fd0d2e2938e4a863f08bc4cf42ef893206aa174cd7f0801089e24a849e84470f6c6c3413181fa14a412e8c90825f04c409781bc83cb0c54252406b83ca01ac5d641f781d20d2a0e6c20f03ed064e23a81930a7e0e241ca8cab042611ba0c9c20f043632ac1c6846e8273141c3024055891e155a019ce7d146a291c0518a848037006c113824d030a08d4111803303b213140a6861c80370bc41268dd1030a08d46488dab00360154639813b006a108c2784055849a08d412f80330036064c0ef81851b5610dc09c849700aa047c6794139835a12440d3411b80fa36ca00dc2f10b9209340c282351b56324456b81950876046c2ea85f90035046e1268235030a065409c82f1190a07342e48db30236048c07b806719223744286808315ae10ec2388dab04be15dc4a0857108461274212801b05a6117c138836f05d20054185830f0ede236c71788d885d300541d78e8107de182430585df05de1ddc174877285df31e43188113048a220a08dc2f1049a08d46488185032a04e46e885c9039a36cc2868c85039e2b5c21d8dab0066097c18f84911b5a17e422f851d0236127416b85710af20a0c1778349002a394446a876d119e330c30482e28237046c6f3431f849a08d456b825f092e006a0e6c235049a2b5c12f849700ab067402a801a806706141788235049a00cc6de8227045500ce1268185006631cc11a82f1039a08ac080831e85df0aa41778e8282fb0c94530417382e618ec0bf817d149d18ee0b98ba3030229320b9c17102e500ce12682f1030a08d40198dd109e2125c12f4133835a04cc286407d8022002403e463184320884661459385b60c1c2c985e10b1202a417582fb00be09c414482d48b5f0dfc2d782e28c2b141c28182fc81a706140d38c8f01a60652302c3df0a9d0cde1d980b9066d17ae0328063003d0d5e22b8cab08ce0d5a2eac46708b20bf22e3c4fb0a3d13961128527042e00040ec84e48b0b022416d8307131912fe234806f05b9003e00784be81bf003c06f4541801e3932286c00f1b7113d6007899889e3003c4d844d7801e13c2262c00f0ce512460078604884b003c6b84423801e3272210c00f1a65106e00784f481d7003c0754413801e32d21f8c00f09ad0dee00784c486e7003c6784367801e33821abc00f0a810bf60078424803f003c00f42f980a232ea082c3ad0792041217ac03105010bc6178800102fe05d44cd40239bae008a178c001134205c44e54229834a125206bc0010452085c0ca85ff01ad0b9e206850c85c70c2c1f84275863a0d0a08dc2511bb50466110821303b1034e007843b0c09025e0078673012d007600e80d3155a0b8455040d385ca0b9c60f401d98aa2ad41718c28802f02941f7400f802e007413a852701a6049407e866d001e322408c811b19661a0a13ac01706f5093e1ed854e840309442f5401b849a326200bc01704ea171a00bc24f003a005c00d8201033909d6127801d11e109be1e482de849f048c1b383af049e047c320424f849e124433f424f849e0c0c091836707960fbc304866b049a31e44ab8083003a106c00b8cc30356088467d8158837b06f40b8817502ba2f2a135c5770a3d093e00e84210826129425185710901080608f808e820b161429940d7845218c200ec01d01a60d9a00ec483003a080406b83af0d560f2431383ef040e0cb206bc201003a120c178401d8922035c00e8da881af09d436c401d8922035c082849b093200744dd872a81af0ebc18184831cea0f2429280d7075e0c0c241862707de1aac32382470c12) (q (ReplayFast.packedGroup 6 0x3a2a09cc11d01de101438183c70e1a06bc09c872c835f04741d7826704ca148c10085fb152618bc1998c80827303bc202870d023a1c0c1d781390ad2197434a8d510b4a182c17141398ad20cda077c0ef02261aa2077c0ef023a04e408e83af04ce09940d785fb04120cb408e83af05bd06be08e83af07b904e61e283c7035d03be0778645022703bc08e811f0272192c1d983850226182a09cc20b01de047c3318139023a0984248856d0ca50986077851a841704e4077820b023e1244330420b841603bc273420b8466148c09c811d075e099c13283c5070e17f434185ad0c6a182c4d38c810a660fbc25a82e50dd6158c290413981de101433241138bbe190a077c0ef023a0ebc08986910a46082c0858678822704741e583af04ce099408981390a4608cc1c385fd0d0616b431a860b020e32041f78e030c1a1b7a09cc113060a03bc35d811c822703bc0898523053a044c29180ef023a0f2c1d7813918f2182413041398226148c077811d069a1c9c10583050796098c0888c95019a0d5435084fb03fa336c5004113860a03bc08e83cb075e099c13283870bfa16e431a8139022612d46408327192a1c9c2bc86a0864f03bc1328267023a0ebc1e585fd0c6a04e408984b519020a763558304827304741e583af04ca099c1c385ad01de02dc1008e89018e1a4a089c11d075e0f2c1328267070e16e418280ef0692044c103822f04660f6c3608693019a11143508c950e260c741ef8d0701f60be41b5411384ca099c08e83af079617f431a80ef022611c449e86ef04ca099c08e83af079617f431a8471127a1a0c30580ef0271044e08e83af0796099413386830c1617f431a80ef022624f4130c6ef0273165c3804113823a0ebc1e5826504ce0e1c2d6810700f21a0c30583ef05ca1aa43428ca50ce903be0898261063a0efc1bc832707be03bc6d1829d0a7a130c1d8860502720e621d8c3570baa0da214ec3df041e085429f8d9f025d03be1ef831d077e149c14e8cab09aa083c10a812f01de14fa193c379080a1ca42028261064e044c29784ca84c309841bcc5690ab60f52130c11d075e098450e869084c304741e583af04c21a0c30583b107dd0986130826313da281c1d88a130596398c1bc823f0a7610f413f4379823a19ec1bc866e87ab101439443b1823a0f5418786da860b10141ea87028227047432b811307aa1afa089c3b1023a0f2c08986110609044e1d8811d07960ebc13382650b720c1430485fb0416044c04486fe860b04741d783ef060a1baa1d8c10b0ada0ec40924657823a0ebc348820907960fb430585a5020e082c04d867687ab04741d7830b07a9146e08f866089cf047c32b4405880a1a1c08e83c9075e099c1328d9d0c160fbc2d8863d023e19846be895705e61bfa202c687023e146c273826704ca04746ce863d075e14941e48a9309d228842a38653048e101228dc26b0d0d139e343811d07920ebc13382651b3a182c1f785250bfa18d427385ad0ada146c083869d1c06197c08f864a8cbf04741e4851b0d0e15b434e82490aee197a34ec69f0cc6092434e469f823e1a1a34ec11d075e0f2413382651b3a182c1f785250d39146e343856d023a099c13283c91b3a18f4103822f0466151c34984e909a615dc28d4687823a0ebc13382651b3a182c17186ac8cfb11f433e4367877e0d9c14e4305860a1bfa273c11d075e099c132852507920e1a14fccb1053e015c4cb439389f6326c1c9868719ae139c245848707e237fc17e4687837624ea32ec65b137613341f884fd0a350cde08e870d0e2a0dd433e82670ae6124c25a83370d29183e269852089971c343968acb099611e423a860189fa13cc17e411d8762047435c420184ce0994307411d876204741db86e6823b0ec41328267023a1c8c2928201070e16e408f86b30cb908061d8811d0d621c8a08ec3b1023a1c7410086b88b1308e42af853c873314a429f8399041e17241d2835f88d232aa0c9c48703250c0618e83e306d904761d886b90772148c1d8826704ca1c6424885630e22047432e83d10b0216c464a869f1ae61a1a08ec3b10e32124438885630102272424184e90df60ee4291826704c609941e68601023a16240668dcb060104761dc852304ce098c132835e81d70f84075811c8d7f1bdc1ba86f48d771c2c1ba86ab8d561c9a35ac9970d1e015c039850d012106be2b0825d035e1bda329c65706ea194a359c37f0df51ac61e986fa8d5f122c09c46ab8e26124436046a589f21a662b089c88d23099c13283cb15251a0612e8cdc8cf31c0418586788763048c1d886c504461a021d8c1230761197e292826704ca0ee42c085fd0c7a18d471585468c870984132807b076e0baa1eac26704c60994321808907aa082c34c43b18d5214941d886a50242191418683d7076e0984133826500f61a42307c65f0772183a332c11f0cc91a9e1ec8d068d4712f4211469b86aa288214bc2970532103400482828d2f0a0c13a424f8aca0a5c6a5824e8cf3198c32187008c9f11740f04643811219e2127c48b049d1016280864287670c1c32743b182460ec4090864487630c541d883b3080a1a9a33cc26304ca0f546608d9687670ec42b7867907ae092429286970db6365c2d883b30d051a5e1d886790dbe38dc37546798762357434b80890cf11a5e1eb852512ae) (ReplayFast.packedGroup 6 0xc2c187854311b2102c3b744c5934e0f6c3ab410f8642043a0adc15b06d5095e65b8d4103f907e61c583890afa35041b540ed81da1922087c505098903ae04c823704ae38940754035994a00d40cb40eb84ae026411b825f0486086c08f8acd0922147c2a084fd0336024c03e8cb9075e147c2a084a10906129c181862703f2043c3a840198032003472280ea89a70b4c16b84b1806239fa17fc66b05fe05b40bc8b9a893b3a145cf42ff8cda2f0212bc577013108260c282371ab63292097c39f025d05360c2814d00ce00bc70a416b894a119c24a413b94aa05a453a412f873a12c4115410f8112209a083c2c9057a298a04cc3e5024a043c18e812f020e08ec07e83e10132061467a82591b56108c250813b193102660b58099021d061e464877f134d05ae0838209021f0f9409284d5075e043c0978107047603f40b5818519ea095c12c8dab0846128423e88c707920fbc3058acf118905ae0b5810f830e043c0834187820e124c1f28187075e0bfc45688c911420b8c243c5e70f0d107e24e8d91084904be083812f021f0f94087812487bf0f84071853e825f041c1ef80c71c3208ec1f2812f0af6134c1d784d51aca1474274841e825f041c1ef83e5025e04921efc3df02d70ebc454816b05c5107e302881a87bf158440d82ff89aa0ebc1e483ef02d7182430585a50bbe203c408816b10190b2e40780890e8d09a6169803105ad095e1ef8d84830f1a94092413b884a117c23083688133041c70c831d07ca031c0718d050d1e24dc097857b013204ec0d989be827711742878e39083e0d2424a82cb09490266682845d07ca0c5c1888645198a350403e8098825f0c7468280e30d1e117406e823b0d0204bc2818c8300ae061c1b986b50276121c17e4209863a031c13480e31a0a1a3c17c80fa821f09640c280dd01c6337428680c3122e03ea083c209021e041c12b83af05c618243058c790b4a0c7c3af85af1b922284320886c84af1d841e583af04ae169430584d507dd095e18f8894820f043c18e820904ae0c2c1e383af045e0b8c304860b0c72178c2d2831f020e190c68284e91b42199c4368d750c21095e10488a9112a1a2435288ac821f082417f8509078e0c2c1d782e30c12182c63c85e30b4a354433286630112372445a810f10e20f7c06682568a13228c2c588ab101e0ec445442ff84120bfc1d782e30c16169430f42ff9146162c45588a90b0e22b4344889484132144424830b075e0f1c1f7860b0b4a082417f860d10a50bfe3c388468413212c424830b075e0f1c1f786090c1616942ef884702d70ebc1e3899f00f60b6c439820902d6172a12bc50905fe095a1afc35f0b91199e340808301c613e46c682ff86de120c14482fe8ccb1d8c6a887528cc71d8c2d788a28cc3296c04f8ae68cbf21a46a888fe8cbb219c6a888fc8caf0a140cc4653998a004c07d464f881e3402325c88b1aa22112322c0e307c23414327836a8b0f15642c3464380f6227201ac03519ed187e18f8e890172225a308c8a1063e2152306c47d1d1518161e483ef1d0e27322fec27d05a917ee1078ac68bab2f5c0f38c008ba70f2c72945b988d6391a2dacab9014629ea25cc851118a12e4459412f84ba11dc23d8615025e125c6c64487890e11ba2c6cd21196e07da2bec38b15b1150e185830f11b514fe12c868a8a370c841b6451385c622b204cca7716060264558431186220c2c18788ca89670c8425944fb81d22d5a273c47d191d06560c2819489ab0c2c187889489970c2c18788d68867015c00f43eb8866005c1d982391c4a20c421980170ae60ecc11c82df097a0fac4788df30a3d12161178dee888b047c1d94433802e15c41d944218846053c0d543dd955a026c57f43b3802e0cac6ae87ba86570cac45b43b18ad211f42b9847f097a10821ccc47f09ad0cae44c8017114a0ebc17186090c1616942ef832a86f302b41bc432b878e0ebc03d899f063e21cc64685cb05b6082442684710bf6150c19588ae86f30354003c29b000d005e1bc87e30732048c1bc83991066006c4308185049a240410089070792047c3c083af045e330c1248e77020e182400b439986f222ea1c2c45f0a2d0de61bc812306f2204c4528223117a04843b28249046637bc44c4379870a0de43ef438586f21f841ee83790f26047c1d8873d08161f921bcc3dd06f20ecc417437987ba08dc219811f0c4a0de41cc838488670f7408f8237128210cc205883488671e0c137877088170f2c1d682491cee269c052809b0b19101618b84a287bb22dc45283ad05c6182c2d28787113109be3c385e704dd0f6e117810687ab158c12f43c380fa33ca1d9c11f0efa080471789028403159c10043b18aee1894109848f086626746e9866709ee36b21ccc30b11d50e161d6820b07dd0de61e18e810ace361219bc5a518e90c9e2ba84a6860b121430f830481df14ac669400781de001a182c0ef08150b96077857c85bf08dc0d7429f862a129a14ec5b50151099e169845d1b3109961ff8c3084c7061412c80fd0a520f8c4f88055091e37ac1158c99095e344c28942618aee174a105cacf0c15080612d8e42835f15dc56641398ab6157208ec27d05b1044e22e829e81df03bc08986bc81df101408e83af04ce09940778703078e04e439685230bf618242cb86f0827304e407784050cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce12c8de301f6140c35b40218182047426884c1016634d4010851f070a0bfa010c0c1016603e42688d350232370407b811f023a0ecc12c8519022e018c6d98021082a134a010c303059e16cc03583750041045e1d983e5062e0c440d840b381821304268825901fa02cc05e80c301ea07540e881d70a7e34341cb82fd0456062c09681511c4102ce06084d107ca158c6e0811d0782096407e8de301f6139408b80b30302179a0d8c5b306ea177a0c0c25901fa074c0e781431a1a34aa08ec25907ca0d340718cdd0a2e0f7c0618de30b9200c40178317023204741888c5d184a2e7c59d84351a6e0af4630411d8a320dbc65e8bb48183047c060811d07be172c249411d8186077c017866901f6038c24940c18ac6047c1f2857b023a0f7c06080c701f2075c7208e8c818304741ef8563023e0f942bd8259099a184472084db098e03040a18423023206c40c08e0d082e127a0c0c5f905ae0602266c11d07be047c1d983c7099904762b1811f07ca15ec12c80c30b9a0ecc1e386150c22390426d811d00ca060208ec11d0301185608f84cd875e0c0c26683ee8b9b0f840718cdd0b92191418e84190b9918462778c5c8c1f03e40ef802f0be918162fc82d68beb050c130851c8bcf046435b43df81ba0f7a249c3c707660ebc24945cb818e370a0c0c3e50af60602249ce4107da182431c84928303172c0c08c6a8b9b17240f081128b93019407d45c391420f3c43645b3878a0ebc1f786090c7221c41e787c28ac737f423f451787c2038c06e853f018638a40ef44ef861e0c2c3e544cd8c1218e43e183cf10e9124e3f783cf0f6111fe08f87be82070ebc6ca8102830305d40c08bbb1a6a29ea229c5f910450c9622f836e8553108c252426d8b86182a0bece7102fa0aa4192826c878f0f241e340c18182143220accbd1a290abe1578c40863711fc6d9420996fa0d6461b40c99c260324346411384120daa02dc05b02250986208840d0a2d03ae0758255016e1d1413087f50636173416f87f91bca1fca18dc37b04c302dc3c540eb8fee02de22982550b6608d420a84cd0aee124c16f826101320dec10c821b04863a0430783af063602dc07585c8816f1d444048c95019e02da18dc74f1082201c73c882b09de0c6a266c4cd0e620eb42b144cd899a1e622b1c79b0b5e1e42266c4cd13a910562d984530ac610522e3c5610b8d114e40b845304aa1d3411a879706f60f2c1d685e707de0c3c40f45e78c12182c63c89f9192a06cc40245b384aa3352229c255102e1d3441e85b308a620a41ba837b0f2d16ce1d78571079608d41f6860918f21e5c566837b192a201212ac255023e1fd212ac11f101a0eac18785b31036205c3c6809903120ecc3fd8e8704a916ce2d988168bbf2e7c600817918a5044e08986231b1917563058e988b9722e41bb888e822b17545be40c1822a03022e4c63d0c160f3c74c8800827b0f2409e425589de371a0c4c23b01fa09540d984ff1a52062420d45b389ea15846ea45ab85c61e822cbc561091e12920b7c437094105860b08a51177e05bc5cc455d820e1572006c00d001203ca0bdc241045505860b0816302f629620b0cbe702c229f2083c597020e12f22cbc2b705860b14533457394ea39941588a6a8abb37dc539445988ae0bf21e6c4591989073610881cc837306e405f8d5e86cf156c0c989c90102115c1b3420d85b60f320dbc55b0d5e06da096c0bd0186007a095c12b025a08321e6c3cd1b1113de247899d09ee36c21a3c3bb068d156623d84a68a9f0fc4655453d846e246205bc0b70b6114ee1ff8c028a6b0dac1b7832119f2373a25ecc2118a60afc53a417d9ce20aa40be445988b232dc0d5447f8316007a1ccc1930aba15cc23f8399071212f205bc5a518fa02da25ec4bd0a9e122c17e4207840e267a1b4c18b06d1140e110821303b90f1e1e283c711d90da61298cee83371234252413d878e1f7205bc2331a1e269c05b807903ba14d40cd40c989b6032409e415b82b60da2262c3c70989139e2918646898b0eac2cb44978052329a1ccc5590731102e1668c4087d715d42904393847e139a1bdc09907d50dc62ad83928267096409941b78ab6064c11e837106f60e2c29d847907e218540db4371847a0dec29e43378cb6134417e40eb98fa03aa0cbc031050d053659e816d163903ae6ab833681a733345128196813303ac04c80d30c61046e0e38333108503ae04c80d301d605342d9811f11e2046a104c50306dd055641280890e99053604c823701a62b34075815504be03dc128814d04120dba0aac099046e034c56681550e49082630e845902d5053664984571a11046e3a68e550b9503be12580ee81a702642ef824d030a08dc4af811b01d203bc2fa80d3084a00d2069c5df02360264074895f030a08dc12680ef0036047c075819d06e2034c03c85670ae2126c24b85e7075e065c0f785a7029a102c2be82d90b5603e41f78d9b0c12182c2d2865d1a7e13120a6c311029a172208dc0990bbe006c08f811b0786393c104411b8132177c1268185033a125c08d8ca48beb053c2844035830a08dc01a45e7849a061411b822b092e17d2197c529065d0dce11080b506e5178e2088c968bbf02642b3811f01d60ebc3a685cb904a16bc41f45c98cc205fc2c3ca75013e2c02284c50b03f9140e190850e8817) (ReplayFast.packedGroup 6 0x209206fc22f037e04dc2d38e9503963a2206ec0eb0b16204206cc0eb105a162c42040b78c1a0062058c3c9075e02c2029c39500a502362b48398810306fc05b405d847e2e42029c38d06bd006600c83af00a60174040808d079602ae187848707dd023601080ab0e6502060108743011a1ea202ec7d100321cdc1e580530fa602041d789d504d612d42748c810c5e18d431c860314420fbc3c780df0606165a029c0810472014c1df805d0abe32ac2c484c304a200841f8848b0aa2117c0a082fe80bb036404080530ada017206cc01900421ccc39b80ab8e7208bc19684c480bb0ebc3ec85af0fdd014e00c80530e760f2c01087a30f9a0eac045405380a6017406c83a9010202ac06e8375002e124407385af0b161f6a073c58b0fe1037606180ab8752020401087a9046603ac1268625042616ac304860b198631f43d5853308e202aa02ec05307960ea406e805d07e61f4408480e3861e364a02ec0530796038c06f82490752017434487ca81c7014c04082390c4a030c1ba84910f25037e07880e681bb020411c80210f4e189407540d980421e9c2c587ec818708bc06140538032008439983a91aa2169402940c3875202e406140d197a205b461340c3879609b41f640b199862d3a057c3e91d310246124881a811b0f2c045c30f01b9016e31e85b10c16016c1f6408180323352038cc790c72016e34d8e0a80ab032c07f80ae8033047c02a80d104ba0f8c29480c301fa008402d868101c6190418e836b0032320c18080570d6a04d4048832f00e20efc0bd405b80aa0344061802101020904045805b1c8a0234265405b81160c0c06883e51bc2265c02d82d70621022e068844501020ebc0108241078a015412a80c30116391404683ef0c16169418f87d0811b03cc34c408b81a2015412e83e307ca37844cb80e10c0e1c92040c0d107c614a406180fd077e064c2ad836701022724098853908f2122c25685b91c3a03d44cb405589aa03441f180b1011a030c010805501c6190418e836b0c8a047416780b30652127202ac0d10162030c0458055022e01942f580df01b206e41108e06822f023408c405581a227c424783e300aa02c404680c30116104c08b80210482097408e812d1b4e068411081ef035104b66818e6906910476058808d0186046604584131bc502c608b80210482034412e83e30a52030c1f286811bc2265c22280e101ea01544f880b11b4e340c0c5834901be09f418883e5062e01fc3d983771c2d045e6ef80d081e7097429480fd0af207c44a840c581ea031405f853e81a3047c06180d107660f840718d0701e613541d784e9022e14043df41179b8e091c3d640f38a8604f407340d189de0342078c30f0fa9034608f83c501a2039e1d780210faa1eac06ec3b507dd034601087b50d121e72064cb7f18b60d4c61e40c381a2030c064811f01ba1a9440b40dd823e1a0401087bf023e154c120825d13c6168427c818f025e3412064c4451d32182c2d28d510191030e06180d1823e1ee2061c3a901860f240648d510b4a182c1f7811f09a9032608f80210f39030e01080c30b4a182c1d4811f0a25030e6a887aa818334d40ef407784a20f52010c1bf016e01dc01040bd8eb61e241e787808157123c2b084a0812f140427d4077830602f2029c60b05c61ce2010c021017a014c1d787b1048a01743ec4053846a01dc029402180421d0203bc1b31c11017618580890ba5014e02983e50042333c48c812480a702f404b83e50042333c0608053018e03d402e80c30e4901760608021002e02ac5294053999e093407d805301ce037403b8dc309b6131c21180c90d6e0c6c0d5818d0bf217f402e40c99c9e050c0b9407780ee1c92061c5f906de354c4d284111b6902ce2fc832502b102ae482877b1bca1ec203bc0ab02b20884246807680a700346ec8219036a014a04bc3e50042333c04b8a5d00b1025e0d980e504a600846b28a8f01f62bb46ec8abf012e03a47278d0d0166131c21080c88167005c20c8cb105aa02cc52940598366039405a812c80a700340798dd900a6016468f40c187ca00846678e11017b0f9401081248157376405581dc816b04041b440ab883200240ac40779b6206b420684191c9e11ca010c47f13e2008202ec4810809008601081b3037e038467f814f09fe13a40f18563023e042c03b80f91c12084c02e8d3b1b820ecc1e383af017a077c55f802f1a6a397c6cc8521084e0a84181849b07de04cc304860b015602d431c85ed0b4a0c6406083750f7103061ad835d008e03442cf86190b8a061c2a2844f040a118c60340bd8ac600840d9811f00ee01746e083af01c233fc69d8cdb078e0ecc0728e09045a053c27f80fd096a146432680bd00ce134c18183ef0c16169463e85310cb102f603280b3181e2eec0bc8c6a80bb06cc7048217042603e40708cff029e13fc1f2857b00ba077c0178d3507be346a02ec0f90366038467f814f09fe096407e84a91a4603c41ef85c903c20694018805d02de349a03bc0210366038407280fb017a030c096853f0a1a062c1ca807f00ed02ce1bb83750f8d0086060811d0042183c01080c10a420084060811d1b8201fc08f80b3017a030c07a850d0a7e17d41ca8dbb00ee04b42fa83e50766096428e8261050e045c18b83110b660dd40bb411785b20b5424d82951b61)) (q (ReplayFast.packedGroup 6 0x4444ab80cd010607ec6f88d46826315bc1a240198972048c00c40b981d214140dd8d07017100860108015026208fc0ec857100ba086c12f41d9804204c404083b1003504ce11781328263026400a811d026a04c408f812d048a121409541878942168c241812f8c72152a010c021030e04f42bb824d1c8604ba0e8c5fb034d073e2ac82a883970b6c18382ea818b04f411983a7071204940e5813900f6267c2d485ad0bc218dc29884b5020a0b6c18382eb04e20d240628080839700540ec41c18382073c0e581d114d9082e20882e6840b16dc4ab41f18d2e077613a803b18fd068e19881a283b304cc0a8858b0279075e0188d0a83a715fc140803101f507460e782ad14f1073e0e081cb05860aac53741cb858e0b1415741c18ae6399416482b3187106e63388bfe836b0d441a98b8c83632f340b180e0835b398c32b41a9844a00040ec41a5849a08dc12f81418aee050204bc0971c59068e15e8ca3067d006600c867e83430064440418f8032173a0c6c0190f29062600c874a830f006441c418380320df20c0c019070105ee00c838282ef00644014173803221ea0b7c01910fd056600c877882a30064458414380321d9a0a0c0190f0904f600c88c08273006444d41378032223209ac0190f4904ce00c884e826300643d7412f80321fa2096c0190e7d04ae00c87d6823b00643e7411980320c4a083c01911dd041600c88a68207006440e40fd8032230a079c019121503ae00c883a81bf00643f540dd80321f2206cc0d901ba037c0b18b6906a62fe2071c17902da2e62070cbe7177e057c60840df978a0d4c5ac40dd980e058c5e440d997422d345ce40c3809636ba05ec3ff05b102e627084b280db01b471d40b78aca338a058c52b0a5a0bf2057ce230f0d02ae2ae8107015612f415d8c2681570b1c735409980321ef2046c6610142029c520408b8032234a040c019102901c600c883680b700643f340218032242200ac0190029006e45f801981160064038805b0042061412c80fd047636ac67a8423035a352423e83af0132020408e83c50036023426a83ef0c1218e41e785c304de21da045c019023a0f14038805b0042061412c80fd047636ac67a8423035a352423e83af011a150c1f786090c720264040801b0b8602ac46440818476062457080e109fe3a8c70d40718032008402d801b19a9006602d8019023a0f14045853d046e1894057811f010238bc038408181022192057c08b00b6006411b86250a7a02c2045c08b015e09bc0408846815f0204429805b00320ec4040885081170204046885481030064045805b0172006404080af011602dc05e822f075e04741ba83c501ba13541f7860b0b4a31f44878e890a62169c6b640bd8032016c05c80de816f04741e280190116016c05b80b9846e1892045c08b015e016c00c80b1023a0f1405c8e2f023e01c205cc68911c902c604680d9121902be07580e301150206057808100b6023400c811d013206144fa86090c7202f4061824d0162330c05c40c3823a27d43048639017a0f3c30585a5026502f608e89f50c1218e463c80190132023405e80b1110a325405c40bd823a0f1405b40b180b60dec11b820b13e90206040805b04a602bc00c811d030a08dc08f822f13ea182c2d28acf017a02c43448774817b023432a4081810202bc00c811d13ea182c05e80c301bf1a2444f40c3810202bc117808d003204744fa860b0b4a195405ec3af0b4a3a2463e81a31902243c25a81c101bd02be02d8019075e04744fa860b0b4a03ca040c081075e04bc00b83c507da182c2d280c3015d02e608f80bc815f04bc00b80af01720372061c12f002e1694057805b003208dc56786890172237a057c08d0cbe02bc0614081875e016c04083c907da182c2d2801901e70e4c03c83da8103047404080eb803214f402d40e380b60ec400c405b80b6047c075805b01c60952075c05b04aa023441383af05c6182c2d2831f1041038e344880c81bb1a2444b40d9811a14bc0978017078a0eb405588e681870234297812f002e0f141d680ab11c102e609b8d50816f02343bf88a1075e038c1ed4081878a023445a877f01720dd4081405b80b602343a880eb0d121d22038c3ad01561dca02dc08100320dec07580b70492379406183ad0b5e016c03885a50ce603ac40f87fd05be04d2061cde5100e206416f883c816f0f2c0468841075e02ac410405b8796016a038c2310a4a0f2c304860b0c7201c40958c7d0a92151c082853109da13ac23284b70609020604080b7102e136400c408181020364061882b01ba00641bd82371bca04640d788008187047406180ea81b3023406c408187ca00641bd808101e6046607580c3105103ce2b480f3024902360468119004208ec04c813104c6095208cc12d003236fc046811910a104b6075808d826204b427a801913e2158408c808d06f60f141d78819015e02ac713889681870dd4061412d825a04e2045c12f07660f141d7808b113904e608c88b3003235441bd81378b4a1752096c019025a0efc09c4135845e399a099c31f10d904c608c8cd4825f026400c412d825a006404c811907660f141d680ab113904b647983af05c6182c2d2831f11c904761bd80188233159c1288e430031045e04185928213022414e8dc881e7390c10d805c81e3106c28f40e78112) (q (ReplayFast.packedGroup 6 0x16d208fc0a304022a8206bcab3014629e202dc01b010204d401a801b19160204069803701ae126402d813d02a606f202dcc8b1cc2397c177805a81af006c64581991cc2397c099805b8596049201bc139026a33341c880d7033200dc21c8d3d093218a423b800b0012393c16e8e6f07ee0ce40f8805b07660a6409e82cb023e28fc1a98a44827b06541078cb28273055c09a8ccd033104d6030873482670bbc0c281d080c31ed403080a90f6d034e00d83c301a600ac03e8066825b22a40448768825704ac0968b0103122bf2096c147033a2be2095caff15f6064c5824125824a2bcc57d8187160904960928aef03f62bf2092c17d033a2bd207eca7b14fe067453840d381fa020400d807d05960f3404f807f01a604945328a6d030e29e2092c12502fa0674533412594c207ec53740fd81fa01f4092812b011605cc57a412b95e6080458241258c5a1034662811f160a06a457d411f834a05cc57e411d95fe05cc58040fd806a006c07e8a4881a70614069807d041e36ca07ec0fd148e051c52540fd80f20ffc03e811d148607ec07e411d8bfe292c250819d0c42291208bca83150e07ec544410382062a840c38aa8820706740fd8a9c81bf2a7c55781fb15590206091803480b731fc7368346806b020402d811f010200d408185c7035e08b408e80df0376168c08b411d810200d40c64103810200d40c68081023e005401a86250426040c0d081350256121408e411f810200d400d812c822f267c08e40fd94960f0c51d40c5897202466ae87be8103006c092407784461e3200dc121003501ce1dd831d1aaa01cc1d2401b823e0204090801b023e00544f880fd001a04f41dc80c50266096409c807b133e16a42d685e10c6e04141e984e7039601dc18c82711ade0d0a03bc139001a04f41dc810500f60054099899f0b5217840e5815100ee024408b8cdc8037006c02dc03500b508d62558180846301741fa422f8896085e0c08879040506e62ab81b917ee0d6460641b986a606e2001c217000508ae18a8130844b148428f8225094905663b1812302b108962548458842f085c20e8c6e81ff040407f85ea844300c40384207871615f46a083f4815301ec04483070152163c2c88c790b4a081c6cb403f806200fc140421b84360884611817d18b108860c481771859086e6228c1b026e30ea01fc3bb007d085e1a98351171d05761fc849d028e04dc5e9815d17550846150846283070a840c1418185420602106c2a104f10816150827682f70a840bd420385420a3a08cc2a10231022e15f808a84030b0404541fb857a022a030c06101150766186808a83830c2404541b58572022a0d6c2c5011506a615a808a834b0acc045419d8562022a0c9c2ad01150626155808a830f0a9c045417d854a022a0bbc2a3011505ce164808a82df0b1c04541478586022a081c561028d005e00b8102806f00dc0d640538746014a0a7c2170351051e12d84f68283339c0554137856e022a083c4f30a35005e0da8b8106b231a2001cc4f188a2dec1b783550766000c00b410396f231041aa8c4a80ef04f409c81050656054429183b900ee269a079cd8b074902ae05582d9011503ae145808a81bb0b5c0e0808a815f05f4045409184e6022a039c0730865022e06e808b112604dc111880a8117037405780dd11120f4c1dc8091096a037409b808b0776149444389a30f0e0b6c2d485ad070e178418c8d690395024606e8091015f02bc448409181ba32043178c79012203aa045c0dd026e022c090875c8123037409081368117022c06e810b026e0244448856b0c96168c63c80ea8123037412488870466037404840eb81d62222078c07b05d9037609180dc81df09146f740eb86fe1d7206ec03501b902be006808a812337bc444408b911e048c0454077841a168a02ec38b1d2100861ec82e8801b14bc0488021024615a40908d5d0ad6017431985210a3e1324077807701ee00341d9860108ea1282006c34d070a00340a38e2080ef15a429780910042147c29084c901de02bc71b80eb04fe0fdc6ae8633024604842b5805d01e20ecc6a5838500ee03ec3c68c8b035501de07c879f02fa01da078c0af0a5e024401083bd0ad215ac02e860109fa11d4655821308de0e6c1b58bb50ca503be0c984d681d715a402e84a480ef01dc06c8203108902be2978091004201740f24091812211d423c856901e102462b484a100bb01742b484a70a5e02440108e3d08fa0262048c0910ad202bc29c8520815f15a41de83570a3d024602e8569094d017624c852f00ba00846ae8dfb152202bc3c6405d9bf602bc2b484831c7a0dc402e8d5d0c7e147c27485010766048439a83d10122206c04d820480bb37ec26484991c7a15a44dd80f108da02642b4805c815f1324351407790d6048c0b94071850630fc140403580ee00d405780eb00e100d603b856701e601c40c28077023e092c11b814118ee053c2b8895f01de109401a819d090635346be80890c7a2b3c083407180ee15dc03840f380ee15dc07940eb823e069401085771c5e03ca057c56700ef08dc057820100ee01c2057c16f046e2b34010811f03b2189472180eb0312090c1eb851f09d202bc2fd8079030e269a057c52f0a82040c057801682df08dc56681770c4a05ba0ecc63100e106ee1098211049a0f5c1248c790c72) (ReplayFast.packedGroup 6 0x11ac1fe80f906ca037202ac3d9063a0eec6cf8494807303a40fe85ef00aa02dc004812300ae09a401c40558a1602dc1ec8361092a0ff46cf403981d2004c2bd8055007206f202ac3d9126e0234749836f07160e6c1ce8a8100aa03ea01cc00901d2022c01c85c88117169c00480571b223564327814480ef048400480bd012609d4009834d01f203140aa807196162bdc58481a3158901865f98c111816068c59540138aea00d2006c08f01c60382004c035001a0ffc004400d802600d400680e90d4e3a4c2858cb7198a17bc008804b84ea31fc0ee83d905e20182009c00d021e16340748035002602d407c825706de142c110804b003231c4628817d1869004e074801300b632dc2848cc48027002400680e91242004c00a805b1a5a32dc0ed404b87e21b3a00ac015009609941008c6a809705cc0458c32802b04d453d400981d2012c01a83d9066a008411884010a16350400a8cc50012004c03880aa8097012c06e80e9009600342c680351d2602d403b40978666331a03bc56f00ee006461d8c59033a317a03bc077012e05dc0c982f5184d025e00c8c4480ef051c0c480191891012e074825701d232dc0fe850b03c2012c66240618afe0a0c030833a809701f4019400d81d2003401a83d907fe012c3538d550a16350466280091ac202aa029c05300ee283c0b9892680ef06b40a3892e80a701dc495404b801a00d42b7800d006a0ffc1ec82f10b1a03a4270841900a603e45da809707ea0dbc10a823b07360c8429b804b00fe027c057c01d0fa1027e03f83f30206037c0c48aaa80a7003401a83ff01d203ec65f80aa801b00d42c680e907b2003402983bb1a0e3554282850b196e331400880fb018e073404f84df081e17bc17882dd06c9014e006858d01d203ec65f80af015632dc1fd81fd0a163314008801303aa386c10e821f06ca014c0308cac801b033407482571d26074c6ae807f001a0322066c0e907b2095c1b5839f073a0e6c1b785051d2603e42c6804b09c206cc6e2823b00fe0fcc064c103157902d607c8d6503be083c72f8a56812f06cc05a80e912422a3c1ff80971cbe07f40988e34816b0f6407480c71aaa095c490409f8ade027a006cd5d001a0fca04dc09b014f088c01a409b8102042c01a809300ae0c0c04d824f07660f44053808901d625bc57d80b505b6161417d834f0bca0edc2c040b581022032053c081101d026e040809b101d027e1de854e813700d405b8081013620343fd8819048a06dc24287f4813700d405b80810466203407787fa81331384622408f83622e92046c93702b501ee30b821080f3079c5c34077941605bc50a406387fe02aa030c40f05b9005600a83bb01d20fec0e980ab002a03a4103405b81ba0ffc07e805b034a06a4635405b94e231340b98c4680b3083c68e4057862a00d2025c3391cb1010600d87350132010411980770f8609243da8def0f6d0106025801b0e6a026403b800f0f861f043dc824900821e743db84850f69012e00d8735013201dc3c6800f0f861f0429387b706fe16c42d28d510f3a06cc11e80b501ca0164030807f011e381418a8032806f0324104835506a22dd2007c0a7006a005c18a8035001e1e340668816801f00dc00b808d00c600d4111800f0a22015c02581aa80af07d4059404b806a023401b8223002e003c06b80630036115c6bb8e3900b601ec0b28bda806f005c01a8315006e006c03c8cf30096015c06e4079802e00d418a8037013e026c03c801b00b6034a053c03700360f0a04dc0350aea147a02dc0350036028404d876900b6029c111881680b70c0c00b8d5d0f1a1ed403f805a814f227446388c51c661e1a04dc0350606033400b878d001f15d4006822303ca0fac0cd829f0912067c3198337001e38c203dcae7014e026c03d8142813702340c28e0f04b6090c573809b01ee2d94044810d020a22b44378d5d019e22ac1d9801700c602cc4d381ab178e168c24181ed025d029e39a80890f6d023604f803300f2023405080350036005c0698575053e02842c38033123a05d45cf408d811a027c0bf8a4a813f017c04f80a7023a18140b38ada81af00dc00b801b00c633cc06b80f701f2028400b80f115d62ba45648ac10666063c0bd8ae30be20b342eb8ae508962b4a078c01700c602040b8817f10ea2b5428a891d1aee128a06bc01b006e017c03c808101a722a443a81090ed100de00d80350102005c18a80d30e8e203401b880e81a700d400d8081002e0c54069807b8e6a1d843af8d5d00f61dac4d385a90bc203c43b48471064d034e01a8081002e088c18a805b11421ed444a837f1aba16c444f85a5134e190c066c5750ab2028e233822480b7088c03d803710de22b43db824507ae357445589a70b4631e40888c95019a0ecc45483d90aea041c0e7403780f60c1c054805f02ce181454b4017806e034c00b805b0146035c0538a39028e28ea06bcaad146e05cc55740a3814a028c09d405b806e034c00d80d700a2019c018805b1916045c0528af107ba07ec58040d7806e034c00d80d7191604aa06bc0a101362ab4553819d155d016e050809b01bd005e01b80810bf20374706804f08be03dc05983b3002e05fc0dc403780b6006c01a808101a600dc09980a30272047c06b4139811605cc5514133806e04cc1ff813594fe07ec534413387fe)))) (q (q (ReplayFast.packedGroup 6 0x24c5a14043805202b406a859b0536165417285db092e10240938203175a1934622402b800a03dc07c834d17da2dbc59780ad0086019422980090056305c029804718560354227829b0bb6080a029c065051a014a015c0f700ca114c004802b059e0a340304065800a03445f6404396de078c0f3845317a100ae0028bed00560b3c0048e610bf22ea40af8bd08057014c07b800516de2bcc0218bed01f2008460f802b013a2a82015cc2b185201445978b6f069a00ac03f8067184e10a42238065185e0d841b9807702d22f4203bc9370bf207cc07684f080cb02c40f5405381ee00145b78af30086278407c8b2f17da277c1a680650056014c0108c2900ee01440338c270852023403e8c2f03d61124058c59f014b1864108408d811e30c203ecc9f06c901de015807d12c901960028aa1013a307c029c0d7000b0014017c009002d001600280f701f2006c1a68065059e0084017807700a62c9404680a115810236592808d014a2a2a03bc02f000a0b3c00d8beb00ee2b8c04680a5153501de017800517de0b3c0108bf1085203e459080f716c202b41a68043030208d42fb81e30c3217e4108844d178500be07b80f9069a00bc03b817f16e202b40588bd303ce011411a40b1869a03e407b8005059e0084017807702fe2dc405680510166078c0588af5008608d2058c2cf051a128a03bc17f166100be002817f069a03dc03282cf0042014c07c802f02e22c6a017c0f9069a03dc03282cf0042014c59c8b45005e2d1c1708b1301fe014421f8076805f00bc2174077968a10c4148834d0b062c7c0f38045030217cc2f88ca90b32344410240538662068c01481830be632a42ca820d084e10d42188b8901762ef2002c0f701f20d34029806505a6024c03b80b1017e0cc40d18029030617cc6548595041a109c21a800516f22ebc05dc0c11a4900160148331030617cc654820d086a109c20185f10bae16540d18203000a011c05d8b53018306fc0a240bf82fe2d22058c05305a6024c619805305a6024c1a681810be2175c60e80f7069a112c101804716e501de02982d3012603e41a68c13165a068c5fa405380ee024c025c053028e012a029c053031204dc60c405380a6308203bc0f701d60e2c061809f00ee02c40fd8c4c817b002c0088066817301dc0588b35189a063c623408982b2022442d40b1830e05f46354077983a035c0ce8c3280e72fb40da8c0680c30084251405382fa30e2025c103033a07ec60a402f99420602016c02d01ca03e4055402d805a03dc067402d805a0d04084402d818e03e418e802d005e104c1498053009500be06380f5063a00b40618d0708ba02fc07c80e3019202f40088101198a09ec058807306ca01bc019402d81d603dc06e4021805e033407c80f301ca03841a6810501ce0b4c010802d08f610dc21d807f03be0064030817f00ed00b6047806508e200b407c80e5016203046ac80b905fa11a41b28063020d02e606180b9020f38340de40c1816a019407c80e50186030419089690a0a041a060c0e5083e137406041078a6e143c0ef84af032238d2010c02f0102119c01082fd020e003a010c08108f60084053878c804311ec0708081019a03e407980e5020a03dc010810b0876077c12080c3013e0e3c073802f08e200b42f1816b01da17ac0c58d130379042e21b8cac820b004c29084370145039618e80e481cf033407b80c301ce07e404f40e7805e033407b80c3001202d45da8112805f03cc06680f71b2200bc1b784611cc20572017c0f31b22002406680f701f2038400d8081018613f422e850701fa03c420c821b0032077c0178dd70ed214d4073812481e7033407b803108720a1c067c0fd05f2033a066c0ab019a03740298e63017a0bc40798628819b02ac21c801b08e2030c06e8de9052602c4066808f005a03cc143831d074a332425f803281e7030c00581d706c603ca066c0ab01020334082810981f603a4007410781d21414010410580761552081c08b183e305c0c98c268117022c61b818718a5022e0bb81b5188100d6045803480e301c401a406380c600d201cc0390069012e0258034818b031401a40b7816e00d207ece93006903c611880348123024401a40ef845600d2001c003006903ae1fa8034807f00fc01a40e58bd200d202ec05d0069038e0ee803481c304c401a4021804200d206fc53b0069035e132803481a70fac01a40cf8d4e00d2066c3350069032613a8034818f31fc01a40c387b200d205ec3bb006902d62b28034813f100401a409387fe00d2047c3fd0069005601a83ff002902360618cf280b7016c01a4073806a0f64039408b86460fd203bc3f3157501c602b82d306c20ff42ba83d9074a000403b406381d20024031856f0aea0d3400480e906de07f449b84fb09c20f6402b836d0646094c19e80fb059a00640308321052201c4251817102fe10946bd8bbe80e300241ec80e906da0c8c0fe836f069a078c49b828d04a613ec19e84e101f60b3400c807100c205fc5c58b4718ce010c02ac0ad046900e600480570ade00e402a84a280ef0ff402b856f05a602f4221836501f2053c270405581d2002402a806380ca075c031405581d207f429b85050a1610940918d7b03b6155403b403981d207f42858505039a17bc05b80090026015c02a80390366295c6e2821f092a) (ReplayFast.packedGroup 6 0x1e04083b2800b094c06d8a570195000607b8001001e03f40058007001234b40028bad02f2102a002c00101ee003c07e8009006a17ac6968007001600140758321073e0e741b780f90022114c54081f31a42062c72481df002e2c5c04b8bb0802f05e45998c490386009a004c0070016001400080f7001e03f4004828508a600465c9817917a9001e0058005000203dc00780fd006203e400d834d0022005c0038dd7050a02540ef801d033a2b7c5cb8be703860ccc044401d97ba05e45ca4007869a03e407b8001001e00140058011002e001c1b782d1004203c400e8bdf16b62f7421480470896080c2ee80a4803b007c5ec8b5d003a100c203844f17ca33f45f38181038e0ccc25d401d803a2b4a00fc44b030217c42fb85d70c32080c0238b5f0852084200bcb1d161e2c7c023822f0339001e008800b000a03dc000800f01d60c8407e803501f20d340f1800903ee17ac0348d2d004a001c58f81791629001e0e681e3151e138c003844b02f2005c5a54011801603dc000800f01d60c841cf839d06de03f401a803101f20d3431d804f08a62a040f98067003e078c690818b00d239240ef80250052112c0c085f10bae080c023802b02f22d542158010805705e45864029869a001c5a380ef0031001e0038b53008e0152003c1c3000e2e2c013c33310bd00960128b81167a2edc003c047015a001a012c02502f22c62012c44b002e05e45a84017808e01f2005c005000203dc00780f9069a002c00b8bc9164e2d9c5fb8c0708a602b4023844b03c601da00bc0f70002003c01a800b0bd601a400280eb073e0dbc07c834d002e2fe45e58b2916d218ec22980ad008e2e8c0f180079a2e049c0138006802f03dc000800f006a002c2f5800501d60c841cf839d06de03f407c8017178a2c8c31d8453150207cc5ce8d21031639240ef8bfd0666072442f401781ee0004007800b05a2001407e80f9069a112c00b845303c612c40cb8427004a30145b58b2b15a6011c1f34025889608bc02380111621005e1a68b59008e08ba005c005000203dc007800908a62f245e2819d17950016002800b002e00940c4819d01be304a012c00b000a0d3422a8049042d005e0058455009200141a68217002d00762ed8ccb0301005e0058005000203dc00780fd006203e4004819d050a025400b815f16a5005e0ef814903ce057c006811b1635002e00080f7001e03f40058017050a05b40af8bae802f002c002800101ee003c07c801702da2de200bc34d008a079c0b680551665002e00280f70002003c1b780fd01f20d345918bf9089a002c168802101e22fec214801117fa10f428c80ef19590046199807b0305002e142816317390016000800f000a002c5fb400f806201441668066801700c4005806700a205b4620400b82da102a002c0f7004a000407b828901fa115402480f9069a00140058203050a05b40af8bb68017079c0a485db05360354056814c800b05a460340018016078c00b800f00160004049802b000a03dc07c834d059e00d42f5806900222ddc0f38bf6802304a402484550406176403c8b2716ce00a405682e4801f00040498041000a2f8a005c001012601040028be30002024c00280f7170e04a400080930056001407c801b069a011400880091686003c00e8c8b0eb20214005401d9916021c0054011808a04a4000802b000a03dc07c834d059e00d42f58069001e2c9c0b68b3c801f00a41bc40018082001407b80f9069a0004008804300020084020802b000a03dc07c834d001e014c00e8b41170631b4022843105c2016200ec0f901ee00140158041004200040218053003a00965b3816d1701007607c80050056010401080010086003c0298025008a1144094801d05c238ec59f8069005202b417285bd029500961a680f9000a00ac02080210002010c0078053008a1144012845105e6052c2e08118804b0114012806d15862c1c2188058804b0094218842d18c500960228059151a00942dd820480b300a4056862b0409014e58e8bdf17c200a421882e1040a174430d8d18801f02040f1800e80870004020802b000a03e407b801b069a00246458011036a2c146328bdd0086022c6a08e6103d201ca021c2f303561ffa008cbd718ae2cdc5be8115008a1144056859d01a9000601080010026129a000c0010082001400d8c7b0022001471d808301420f72008cadd00172ba40b68b04800303dc05e8d910042010407c801b0102129c04782d3037a040407080e5000201bc005400180020d940fe800e8017004400580c3071a33246c7846b00ea027c2a68495034e016410c85fb1c6a04fa020c00501f2039407b8081009e114c00480ed01fe17ac021828d0c26116c029802101de122425380630026141417e8071074201bc1ee80650c9a01fc00c8d31008101fe55b809d161101960cc80ae80a703dc22980570011010e07c80f708a603b400485eb00d203fc0f1802b000a0d340298b4118122e0c03082cf06de310c22f80470085014e07b845300a60024167806080a703dc22980f901da00242f580ff03c6013c015800501ca02041a6836f01d63484540845f03e607bc1ce806500a62fdc5938047089e01f605680778b7e080a032c18b008234c41a580c509c22e12029c18b00d2013c0298047008234c41a580c50131014e0f1804305a6)) (q (ReplayFast.packedGroup 4 0x4b46b3400781020242002c001000d000e00080050006339c14b801480070004003805b000a000c04980088007003400d805b001600040188ccd050610f4105805f01ee03e4035800303be06e40e2885d0eaa02a442c400d8036002c002809b01021da2005c0010026002c28f8d4b00b5002e0098521001600c46b0400b800a00046738013001303e405c400580020014009800b001e00240ff851e80170014009800100160372002c081000200140a08009000b001400083b3002233340e080dd00620bd41418067004610f4026804f1bea003406c81c503b2215a008c001052d00160008005052e00041d980050002037401880f701f20a0c01b803f041602d402e4005800205040044001805e000402b80c301ba02ac00280fb01d20d8c00b8011007a1944710401780ae03741b180ab01c2030c21e844104f6034c0ef80190ca20582008c057010200b4143400580ae000406e80ab01020044016800500ba0d840318057015634b43028e208023258c069400581ea030c1b6800100ae02ac040802d007603741498de9050e103c17b8011016e001400b822900ae0084253808f0002037452e8365193e00ca00bc05700c1001605b8021000a00e4113401180ae00842f180b5094d003e01882f50506133c069400b99ca1292004c04b0205) (q (ReplayFast.packedGroup 1 0x147a003c003000a004c02b80d3087a028a002c005014e020440b4005803602043b488c70492001c46280050f0e2272002c08100361da400285a318f2) (ReplayFast.packedGroup 0 0x180050026015c000800704ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18867 : (runProg 6 (evenMask 217) (s18867,get4 s18867 0) p18867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h20 h24 h60 h64 h76 h78 h80 h92 h102 h103 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u24 (R u20 (R u8 Z1207 8) 20) 24)
  have u22 := (R u24 (R u20 (R u8 Z1213 8) 20) 24)
  have u32 := (R u24 (R u20 (R u8 Z1218 8) 20) 24)
  have u56 := (R u24 (R u20 (R u8 Z1220 8) 20) 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s18867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5525 u23 23),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1412,Z6595,Z1412,Z1412⟩,⟨(R Z2482 u108 108),(R (R Z7705 u92 92) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3738⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z5701,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R Z1760 u102 102),Z6887,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2785 u102 102),(R (R Z4379 u23 23) u32 32)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5855,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2003,(R Z7146 u116 116),Z2003,Z2003⟩,Z3035,(R Z4643 u103 103)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R Z6190 u92 92),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7377 u108 108) u116 116),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3323,Z5301⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5558 u23 23) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1493 93),(R Z6654 u116 116),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),(R Z7742 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3823⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z5724 u32 32) u102 102),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1818,(R Z6994 u108 108),Z1818,Z1818⟩,(R u120 (R (R Z2888 u88 88) u116 116) 120),Z4507⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5990,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u109 Z2121 109),(R Z7238 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z3104 u92 92) u108 108) u116 116),Z4706⟩,⟨⟨Z1186,(R Z6380 u116 116),Z1186,Z1186⟩,⟨(R u109 Z2325 109),(R (R Z7515 u92 92) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3430,(R (R Z5435 u22 22) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5586 u23 23),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1552 u78 78),(R Z6737 u92 92),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2558 113),(R (R Z7776 u108 108) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4196 u22 22)⟩,⟨⟨Z495,(R Z5745 u32 32),Z495,Z495⟩,⟨Z1834,(R Z7042 u92 92),Z1834,Z1834⟩,Z2976,(R Z4547 u32 32)⟩,⟨⟨(R Z931 u84 84),(R Z6058 u92 92),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2182,(R Z7274 u108 108),Z2182,Z2182⟩,Z3208,(R (R Z5219 u22 22) u60 60)⟩,⟨⟨Z1317,(R Z6500 u92 92),Z1317,Z1317⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7556 u64 64) u116 116),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3506,(R (R Z5462 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z5641,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6839,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7807 u64 64) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4243 u60 60)⟩,⟨⟨(R u76 Z544 76),(R Z5801 u102 102),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1936,(R Z7106 u64 64),Z1936,Z1936⟩,Z2995,(R Z4596 u102 102)⟩,⟨⟨(R u20 Z992 20),Z6108,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2229,(R Z7343 u92 92),Z2229,Z2229⟩,(R u120 Z3295 120),(R (R Z5260 u32 32) u103 103)⟩,⟨⟨(R Z1359 u92 92),(R Z6544 u108 108),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2421 109),(R Z7614 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3675,(R (R Z5496 u22 22) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5531 u23 23),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1472 29),(R Z6600 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2498 49),(R (R Z7714 u92 92) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3758⟩,⟨⟨(R u8 Z309 8),(R (R Z5709 u32 32) u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1765,(R Z6895 u116 116),Z1765,Z1765⟩,(R u120 Z2817 120),(R Z4404 u23 23)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5866 u60 60),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u8 Z2037 8),(R Z7155 u108 108),(R u8 Z2037 8),(R u8 Z2037 8)⟩,Z3044,Z4656⟩,⟨⟨(R u93 Z1077 93),Z6216,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2313 109),(R Z7383 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3335,Z5312⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5569 u23 23) u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1497 93),(R Z6664 u116 116),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),(R Z7749 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3861⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R (R Z5729 u32 32) u60 60) u103 103),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1822,(R Z7002 u108 108),Z1822,Z1822⟩,(R u113 Z2921 113),(R (R Z4519 u32 32) u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6000,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2140,(R (R Z7242 u92 92) u116 116),Z2140,Z2140⟩,(R u109 (R u93 Z3147 93) 109),(R Z4727 u60 60)⟩,⟨⟨(R Z1196 u88 88),(R Z6408 u92 92),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2330 45),(R Z7524 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3455,(R Z5441 u22 22)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5600 u32 32) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1569 29),(R Z6741 u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2577 49),(R Z7784 u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4216⟩,⟨⟨Z505,(R Z5752 u32 32),Z505,Z505⟩,⟨Z1838,(R Z7057 u92 92),Z1838,Z1838⟩,Z2983,(R Z4556 u102 102)⟩,⟨⟨Z936,Z6070,Z936,Z936⟩,⟨(R Z2186 u108 108),(R (R Z7282 u64 64) u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3235 u64 64),(R (R Z5226 u23 23) u102 102)⟩,⟨⟨Z1327,(R (R Z6510 u92 92) u116 116),Z1327,Z1327⟩,⟨(R u45 Z2385 45),(R (R Z7581 u92 92) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3613,(R Z5468 u22 22)⟩⟩,⟨⟨⟨Z194,Z5652,Z194,Z194⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6847 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2713 113),(R (R Z7821 u108 108) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4314 u22 22) u23 23)⟩,⟨⟨(R u76 Z548 76),(R Z5816 u102 102),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1945,(R (R Z7121 u92 92) u108 108),Z1945,Z1945⟩,Z2999,(R Z4604 u102 102)⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z6126 u92 92),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z2236 u108 108),(R (R Z7347 u92 92) u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u120 Z3301 120),(R (R Z5265 u32 32) u60 60)⟩,⟨⟨Z1369,Z6556,Z1369,Z1369⟩,⟨Z2446,(R (R Z7622 u64 64) u116 116),Z2446,Z2446⟩,Z3696,(R Z5501 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5535 u23 23) u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1485 93),(R Z6608 u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R (R Z7720 u92 92) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3764⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5715 u32 32),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1799,Z6950,Z1799,Z1799⟩,Z2828,Z4452⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5956,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u8 Z2048 8),(R Z7177 u92 92),(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3048,Z4675⟩,⟨⟨Z1139,Z6260,Z1139,Z1139⟩,⟨(R u109 Z2317 109),(R Z7490 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3393,(R (R (R Z5423 u22 22) u23 23) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5574 u23 23) u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1507 29),Z6680,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),(R (R Z7753 u64 64) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3874⟩,⟨⟨(R u65 Z446 65),(R Z5733 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1826,(R Z7015 u64 64),Z1826,Z1826⟩,(R u113 Z2939 113),(R Z4527 u32 32)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6008 u116 116),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2151,(R Z7251 u116 116),Z2151,Z2151⟩,(R Z3181 u64 64),(R (R Z5208 u22 22) u23 23)⟩,⟨⟨Z1200,(R Z6426 u116 116),Z1200,Z1200⟩,⟨(R u45 Z2335 45),Z7536,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3462,(R (R Z5451 u22 22) u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5605 u32 32) u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1583 93),Z6803,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2588 49),(R Z7795 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4224 u103 103)⟩,⟨⟨(R Z533 u12 12),(R Z5776 u60 60),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1857,Z7086,Z1857,Z1857⟩,Z2987,Z4568⟩,⟨⟨Z981,(R Z6076 u108 108),Z981,Z981⟩,⟨Z2197,(R Z7313 u108 108),Z2197,Z2197⟩,Z3259,(R Z5234 u23 23)⟩,⟨⟨Z1343,(R Z6524 u92 92),Z1343,Z1343⟩,⟨(R u45 Z2395 45),(R Z7590 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3635,(R (R (R Z5478 u22 22) u60 60) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5656 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1712,(R Z6855 u64 64),Z1712,Z1712⟩,⟨Z2734,(R (R Z7831 u64 64) u108 108),Z2734,Z2734⟩,(R Z4332 u22 22)⟩,⟨⟨Z557,(R Z5831 u103 103),Z557,Z557⟩,⟨Z1984,Z7129,Z1984,Z1984⟩,Z3026,(R Z4619 u102 102)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z6136,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R Z2240 u108 108),(R Z7356 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u120 Z3305 120),(R Z5279 u102 102)⟩,⟨⟨Z1402,Z6570,Z1402,Z1402⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7692 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3725,(R Z5508 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5540 u23 23) u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1489 93),(R Z6636 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R Z7735 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3799⟩,⟨⟨(R u8 Z354 8),(R (R Z5719 u32 32) u102 102),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1813 u103 103),(R Z6970 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2869 120),(R Z4472 u32 32)⟩,⟨⟨(R u80 Z759 80),Z5978,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z2083,(R Z7208 u108 108),Z2083,Z2083⟩,Z3079,(R Z4699 u60 60)⟩,⟨⟨(R Z1144 u88 88),(R Z6358 u92 92),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2321 109),Z7498,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3422,(R (R Z5429 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5579 u23 23),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1530 93),(R Z6724 u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2554 113),(R Z7770 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3880⟩,⟨⟨(R u14 Z478 14),(R (R Z5740 u32 32) u60 60),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1830,(R (R Z7021 u64 64) u108 108),Z1830,Z1830⟩,Z2965,(R Z4535 u32 32)⟩,⟨⟨Z926,Z6036,Z926,Z926⟩,⟨Z2170,(R Z7266 u116 116),Z2170,Z2170⟩,Z3202,(R (R Z5214 u22 22) u103 103)⟩,⟨⟨(R u93 Z1292 93),Z6440,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7550 u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3467,(R (R Z5457 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5622 u60 60) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1593 93),Z6815,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2613 113),(R Z7800 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4232⟩,⟨⟨(R u76 Z539 76),(R (R Z5794 u102 102) u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R Z1870 u108 108) u116 116),Z7093,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z2991,Z4588⟩,⟨⟨(R Z986 u84 84),Z6084,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2209,(R Z7321 u92 92),Z2209,Z2209⟩,Z3291,(R Z5250 u103 103)⟩,⟨⟨(R Z1354 u92 92),Z6536,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2409 109),(R Z7606 u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3644,(R (R (R Z5485 u22 22) u60 60) u103 103)⟩⟩,⟨⟨⟨Z247,Z5666,Z247,Z247⟩,⟨Z1736,(R (R Z6863 u108 108) u116 116),Z1736,Z1736⟩,(R u120 Z2771 120),(R (R Z4339 u22 22) u103 103)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5842,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1998,Z7137,Z1998,Z1998⟩,Z3031,(R Z4628 u103 103)⟩,⟨⟨(R u20 Z1004 20),Z6150,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2253,(R Z7364 u116 116),Z2253,Z2253⟩,(R u120 Z3310 120),Z5293⟩,⟨⟨(R Z1408 u92 92),(R Z6578 u116 116),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u80 Z2471 80),(R (R Z7699 u92 92) u116 116),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3732,(R Z5520 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5527 u23 23),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1415 20),Z6596,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u49 Z2490 49),(R (R Z7706 u92 92) u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3739⟩,⟨⟨Z300,(R Z5706 u60 60),Z300,Z300⟩,⟨(R Z1761 u102 102),Z6891,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2787,(R (R Z4380 u23 23) u32 32)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5856,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z2030,(R Z7151 u64 64),Z2030,Z2030⟩,Z3037,(R Z4647 u103 103)⟩,⟨⟨(R u20 Z1009 20),(R Z6192 u92 92),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7379 u108 108),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3324,Z5302⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5561 u23 23) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1494 93),(R Z6656 u116 116),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),Z7745,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3830⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z5725 u32 32) u103 103),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1819,(R Z6995 u116 116),Z1819,Z1819⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120),Z4512⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5992,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u109 Z2122 109),(R Z7239 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3115 29) 45),Z4707⟩,⟨⟨Z1190,Z6382,Z1190,Z1190⟩,⟨(R u109 Z2326 109),(R (R Z7516 u92 92) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3451,(R Z5436 u22 22)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5591,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1553,Z6738,Z1553,Z1553⟩,⟨(R Z2574 u116 116),(R Z7778 u108 108),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z4207⟩,⟨⟨(R u76 Z499 76),(R Z5746 u32 32),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1835,(R Z7046 u108 108),Z1835,Z1835⟩,Z2978,(R Z4548 u32 32)⟩,⟨⟨(R Z932 u84 84),(R Z6060 u92 92),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z2183 u108 108),(R (R Z7277 u64 64) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3209,(R Z5220 u22 22)⟩,⟨⟨Z1321,(R Z6504 u92 92),Z1321,Z1321⟩,⟨Z2382,(R Z7578 u92 92),Z2382,Z2382⟩,Z3566,(R (R Z5463 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5644 u60 60),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6840,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7818 u108 108) u116 116),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z4247⟩,⟨⟨(R u76 Z545 76),(R (R Z5804 u60 60) u102 102),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1937,(R Z7118 u92 92),Z1937,Z1937⟩,Z2996,(R Z4600 u102 102)⟩,⟨⟨(R u20 Z993 20),Z6115,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2230,(R Z7344 u92 92),Z2230,Z2230⟩,Z3297,(R Z5261 u32 32)⟩,⟨⟨Z1360,(R Z6546 u116 116),Z1360,Z1360⟩,⟨(R u109 Z2424 109),(R (R Z7617 u64 64) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3680,(R Z5497 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5532 u23 23) u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1476 29),(R Z6602 u108 108),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2505 49),(R (R Z7715 u92 92) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3759⟩,⟨⟨Z340,(R Z5710 u32 32),Z340,Z340⟩,⟨Z1770,(R Z6906 u92 92),Z1770,Z1770⟩,(R u120 Z2818 120),(R Z4416 u23 23)⟩,⟨⟨Z724,(R Z5867 u60 60),Z724,Z724⟩,⟨(R u8 Z2039 8),(R Z7160 u116 116),(R u8 Z2039 8),(R u8 Z2039 8)⟩,Z3045,Z4667⟩,⟨⟨(R u93 Z1082 93),Z6244,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2314 109),(R Z7385 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337,(R (R Z5418 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5570 u23 23),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1499 93),(R Z6668 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),(R Z7750 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3866⟩,⟨⟨Z406,(R (R Z5730 u32 32) u103 103),Z406,Z406⟩,⟨Z1823,(R Z7003 u116 116),Z1823,Z1823⟩,(R u113 Z2927 113),(R (R Z4520 u32 32) u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6002 u108 108),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2145,(R Z7245 u92 92),Z2145,Z2145⟩,(R u109 (R u93 Z3150 93) 109),(R Z4728 u60 60)⟩,⟨⟨(R Z1197 u88 88),Z6412,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2331 45),(R Z7525 u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3456,(R Z5442 u22 22)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5601 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1580 93),(R Z6742 u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),(R Z7785 u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4219 u102 102)⟩,⟨⟨(R Z510 u78 78),(R (R Z5753 u102 102) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1845,(R Z7062 u116 116),Z1845,Z1845⟩,Z2984,(R Z4560 u103 103)⟩,⟨⟨(R Z962 u23 23),Z6072,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z2188 u108 108),Z7307,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3237,(R Z5230 u23 23)⟩,⟨⟨Z1328,(R (R Z6512 u92 92) u116 116),Z1328,Z1328⟩,⟨(R u45 Z2386 45),(R (R Z7582 u92 92) u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3620,(R (R (R Z5473 u22 22) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5653 u32 32),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6848,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2719 113),(R (R (R Z7822 u64 64) u108 108) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4316 u22 22) u23 23)⟩,⟨⟨Z551,(R (R Z5825 u60 60) u103 103),Z551,Z551⟩,⟨Z1946,(R (R Z7122 u92 92) u116 116),Z1946,Z1946⟩,Z3011,(R (R Z4611 u60 60) u102 102)⟩,⟨⟨(R u20 Z997 20),(R Z6128 u92 92),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z2237 u108 108),(R Z7350 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3302,(R Z5266 u32 32)⟩,⟨⟨Z1370,(R Z6566 u64 64),Z1370,Z1370⟩,⟨(R Z2457 u16 16),(R Z7689 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3715,(R Z5502 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5536 u23 23) u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1486 93),(R Z6627 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7722 u64 64) u92 92) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3769⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5716 u32 32),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1800,(R Z6952 u108 108),Z1800,Z1800⟩,Z2831,Z4463⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5958,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z2051 u56 56),(R Z7182 u116 116),(R Z2051 u56 56),(R Z2051 u56 56)⟩,Z3049,Z4687⟩,⟨⟨Z1140,(R Z6272 u116 116),Z1140,Z1140⟩,⟨(R u109 Z2318 109),Z7492,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3395,(R (R Z5425 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5575 u23 23),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6692,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2530 49),(R (R Z7758 u64 64) u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3875⟩,⟨⟨(R u65 Z447 65),(R (R Z5735 u32 32) u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1827,(R (R Z7016 u108 108) u116 116),Z1827,Z1827⟩,Z2942,(R Z4528 u32 32)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6012,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2152,(R Z7259 u116 116),Z2152,Z2152⟩,(R Z3182 u64 64),(R Z5209 u22 22)⟩,⟨⟨(R u93 Z1281 93),(R Z6428 u116 116),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7537,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3463,(R (R Z5454 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5606 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1590 93),(R Z6807 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R (R Z7797 u108 108) u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4227⟩,⟨⟨(R Z534 u12 12),(R Z5780 u60 60),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7088 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2988,Z4572⟩,⟨⟨(R Z983 u84 84),(R Z6078 u116 116),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2198,(R Z7314 u116 116),Z2198,Z2198⟩,Z3260,(R Z5236 u32 32)⟩,⟨⟨Z1351,(R Z6528 u92 92),Z1351,Z1351⟩,⟨(R u45 Z2396 45),(R Z7591 u116 116),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3637,(R (R Z5479 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5658 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1723,(R Z6856 u108 108),Z1723,Z1723⟩,(R (R Z2757 u22 22) u56 56),(R (R Z4334 u22 22) u102 102)⟩,⟨⟨Z564,(R (R Z5835 u60 60) u103 103),Z564,Z564⟩,⟨Z1987,(R Z7130 u108 108),Z1987,Z1987⟩,Z3028,(R Z4620 u102 102)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z6138,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z2241,(R Z7361 u64 64),Z2241,Z2241⟩,Z3306,(R (R Z5282 u60 60) u102 102)⟩,⟨⟨Z1404,Z6572,Z1404,Z1404⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7694 u92 92),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3726,(R Z5509 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5541 u23 23) u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1490 93),(R (R Z6650 u64 64) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),Z7738,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3813⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z5720 u32 32) u102 102),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1814 u103 103),(R Z6982 u92 92),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 Z2874 120),(R Z4480 u102 102)⟩,⟨⟨(R u80 Z760 80),Z5980,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u45 Z2084 45),(R Z7209 u116 116),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3101 u92 92) u108 108),(R Z4700 u60 60)⟩,⟨⟨(R Z1145 u88 88),(R Z6360 u92 92),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2322 109),(R Z7500 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3424,(R (R Z5430 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5580 u23 23),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1531 93),(R Z6725 u116 116),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z7773,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3881⟩,⟨⟨(R Z483 u12 12),(R Z5741 u32 32),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1831,(R Z7024 u116 116),Z1831,Z1831⟩,(R Z2970 u60 60),(R Z4536 u32 32)⟩,⟨⟨Z927,Z6046,Z927,Z927⟩,⟨Z2171,(R Z7271 u64 64),Z2171,Z2171⟩,Z3205,(R Z5215 u22 22)⟩,⟨⟨(R u93 Z1293 93),(R Z6494 u92 92),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2356 109),(R (R Z7551 u64 64) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3498,(R (R Z5458 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5625 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1594 93),(R Z6831 u92 92),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2614 113),(R Z7801 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4234⟩,⟨⟨(R u76 Z541 76),(R (R Z5795 u102 102) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u45 Z1873 45),Z7099,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2992,(R (R Z4591 u102 102) u103 103)⟩,⟨⟨Z988,Z6088,Z988,Z988⟩,⟨Z2210,(R Z7325 u108 108),Z2210,Z2210⟩,(R u120 Z3292 120),Z5256⟩,⟨⟨(R Z1355 u92 92),Z6538,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2411 109),Z7609,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3647,(R (R Z5486 u22 22) u103 103)⟩⟩,⟨⟨⟨(R u14 (R u8 Z262 8) 14),Z5667,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1752,(R (R Z6868 u64 64) u108 108),Z1752,Z1752⟩,(R u120 Z2773 120),(R Z4343 u22 22)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5844 u60 60),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1999,(R Z7138 u108 108),Z1999,Z1999⟩,Z3032,(R Z4631 u103 103)⟩,⟨⟨(R u20 Z1005 20),Z6152,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z2263 u60 60),Z7367,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3313,(R Z5295 u60 60)⟩,⟨⟨(R Z1409 u92 92),(R Z6580 u116 116),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u80 Z2476 80),(R Z7700 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3733,(R (R Z5521 u23 23) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5529 u23 23) u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1436 u12 12) u32 32) u60 60),(R Z6598 u64 64),(R (R (R Z1436 u12 12) u32 32) u60 60),(R (R (R Z1436 u12 12) u32 32) u60 60)⟩,⟨(R u49 Z2495 49),(R Z7709 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3741⟩,⟨⟨(R u8 Z302 8),Z5707,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1762,Z6893,Z1762,Z1762⟩,(R (R Z2810 u23 23) u56 56),(R (R Z4387 u23 23) u102 102)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5861 u60 60),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z2032,(R (R Z7152 u108 108) u116 116),Z2032,Z2032⟩,Z3041,(R Z4648 u103 103)⟩,⟨⟨(R u93 Z1070 93),(R Z6208 u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2297 45),(R Z7380 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3331,(R Z5304 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5563 u23 23) u60 60) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1495 93),(R Z6658 u116 116),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),(R Z7747 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3843⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z5726 u32 32) u103 103),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1820,(R Z7000 u64 64),Z1820,Z1820⟩,(R u120 (R (R Z2891 u88 88) u116 116) 120),(R Z4515 u32 32)⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5996,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z2133,(R Z7240 u92 92),Z2133,Z2133⟩,(R u45 (R u29 Z3121 29) 45),Z4708⟩,⟨⟨Z1193,(R Z6400 u64 64),Z1193,Z1193⟩,⟨(R u109 Z2328 109),(R Z7519 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3452,(R Z5438 u22 22)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5598 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1565 29),Z6739,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,(R Z7779 u108 108),Z2575,Z2575⟩,(R Z4211 u32 32)⟩,⟨⟨(R u76 Z500 76),(R (R Z5750 u32 32) u60 60),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1836,Z7050,Z1836,Z1836⟩,Z2979,(R Z4551 u32 32)⟩,⟨⟨(R Z933 u84 84),Z6064,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z2184 u108 108),(R Z7278 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3232 u64 64),(R Z5222 u23 23)⟩,⟨⟨Z1322,(R (R Z6506 u92 92) u108 108),Z1322,Z1322⟩,⟨(R u45 Z2383 45),(R Z7579 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3586,(R (R Z5464 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5650 u60 60),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6841 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7819 u108 108) u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4251⟩,⟨⟨(R u76 Z546 76),(R (R Z5814 u60 60) u102 102),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1940,(R Z7119 u92 92),Z1940,Z1940⟩,Z2997,(R Z4602 u102 102)⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z6118,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z2232,(R Z7345 u92 92),Z2232,Z2232⟩,(R u120 Z3298 120),(R Z5262 u32 32)⟩,⟨⟨Z1366,(R Z6548 u116 116),Z1366,Z1366⟩,⟨Z2435,(R Z7619 u116 116),Z2435,Z2435⟩,Z3682,(R Z5498 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5533 u23 23) u32 32) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6604 u108 108),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2506 113),(R (R Z7716 u92 92) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3762⟩,⟨⟨Z343,(R Z5712 u32 32),Z343,Z343⟩,⟨Z1788,(R Z6910 u108 108),Z1788,Z1788⟩,(R u120 Z2820 120),Z4424⟩,⟨⟨Z742,(R Z5872 u60 60),Z742,Z742⟩,⟨(R u8 Z2043 8),Z7174,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z3046,Z4671⟩,⟨⟨(R u93 Z1083 93),(R Z6250 u92 92),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2315 109),(R Z7386 u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3341,(R (R (R Z5420 u22 22) u23 23) u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5571 u23 23),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1500,(R (R Z6672 u64 64) u116 116),Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R Z7751 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3868⟩,⟨⟨(R u1 Z408 1),(R (R Z5731 u32 32) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1824,(R Z7009 u108 108),Z1824,Z1824⟩,(R u113 Z2933 113),(R (R Z4523 u32 32) u103 103)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6004 u108 108),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2146,(R (R Z7247 u64 64) u92 92),Z2146,Z2146⟩,(R u109 (R u93 Z3151 93) 109),Z4731⟩,⟨⟨(R Z1198 u88 88),Z6416,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2332 45),(R Z7532 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3458,(R (R Z5443 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5602 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1581 93),(R Z6795 u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),(R (R Z7786 u64 64) u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4220 u102 102)⟩,⟨⟨Z512,(R Z5762 u103 103),Z512,Z512⟩,⟨Z1848,Z7082,Z1848,Z1848⟩,Z2985,Z4564⟩,⟨⟨Z979,(R Z6074 u108 108),Z979,Z979⟩,⟨Z2189,(R Z7309 u92 92),Z2189,Z2189⟩,Z3242,(R (R Z5232 u23 23) u60 60)⟩,⟨⟨Z1341,(R Z6514 u92 92),Z1341,Z1341⟩,⟨(R u45 Z2393 45),(R Z7585 u92 92),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3632,(R (R Z5474 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5654 u32 32) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6849 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2720 113),(R Z7823 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4328 u22 22) u32 32)⟩,⟨⟨Z554,(R Z5827 u103 103),Z554,Z554⟩,⟨Z1948,(R (R Z7127 u64 64) u92 92),Z1948,Z1948⟩,Z3016,(R (R Z4612 u60 60) u102 102)⟩,⟨⟨(R u20 Z998 20),Z6132,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z2238 u108 108),(R Z7351 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3303,(R Z5274 u60 60)⟩,⟨⟨Z1380,(R Z6567 u64 64),Z1380,Z1380⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7690 u92 92) u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3716,(R (R Z5506 u22 22) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5537 u23 23) u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1487 93),(R (R Z6630 u108 108) u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),Z7733,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3794⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z5717 u32 32) u102 102) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1801,(R Z6958 u64 64),Z1801,Z1801⟩,(R Z2839 u103 103),Z4467⟩,⟨⟨(R u80 Z755 80),Z5964,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u120 Z2073 120),Z7202,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3050,Z4691⟩,⟨⟨(R Z1142 u88 88),Z6288,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2319 109),(R Z7494 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3413,(R (R Z5426 u22 22) u23 23)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5576 u23 23),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1527 93),Z6713,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),(R Z7767 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3878⟩,⟨⟨Z455,(R Z5737 u32 32),Z455,Z455⟩,⟨Z1828,(R Z7017 u108 108),Z1828,Z1828⟩,Z2946,(R Z4532 u32 32)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6024,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2156,(R Z7264 u64 64),Z2156,Z2156⟩,Z3183,(R (R Z5211 u22 22) u32 32)⟩,⟨⟨(R u93 Z1286 93),Z6432,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2337 45),(R Z7540 u116 116),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464,(R (R (R Z5455 u22 22) u32 32) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5607 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1591 93),Z6810,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2591 49),(R Z7798 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4228⟩,⟨⟨(R Z536 u12 12),(R Z5787 u60 60),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7089 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2989,(R Z4580 u60 60)⟩,⟨⟨(R Z984 u84 84),(R Z6080 u116 116),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z2199,Z7317,Z2199,Z2199⟩,Z3261,(R Z5244 u60 60)⟩,⟨⟨Z1352,(R (R Z6532 u64 64) u92 92),Z1352,Z1352⟩,⟨(R u45 Z2397 45),(R Z7599 u116 116),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3639,(R (R Z5480 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5660 u32 32) u60 60),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1733,(R Z6857 u116 116),Z1733,Z1733⟩,(R u120 Z2762 120),(R (R Z4335 u22 22) u102 102)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5840 u60 60),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1989,(R Z7131 u116 116),Z1989,Z1989⟩,Z3029,(R Z4623 u103 103)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z6146 u116 116),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z2243,Z7362,Z2243,Z2243⟩,(R u120 Z3307 120),(R Z5283 u102 102)⟩,⟨⟨Z1406,(R Z6574 u108 108),Z1406,Z1406⟩,⟨Z2469,(R (R Z7696 u64 64) u92 92),Z2469,Z2469⟩,Z3729,(R (R Z5510 u23 23) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5554 u23 23) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1491 93),(R (R Z6651 u64 64) u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),(R Z7740 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3816⟩,⟨⟨(R u8 Z357 8),(R (R (R Z5722 u32 32) u60 60) u102 102),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1815,Z6992,Z1815,Z1815⟩,(R u120 Z2880 120),Z4488⟩,⟨⟨Z776,(R Z5986 u92 92),Z776,Z776⟩,⟨(R u109 Z2110 109),(R Z7220 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R (R Z3102 u92 92) u108 108) u116 116),Z4703⟩,⟨⟨Z1146,Z6362,Z1146,Z1146⟩,⟨(R u109 Z2323 109),(R Z7513 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3427,(R (R Z5432 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5584 u23 23) u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1533 93),(R Z6730 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),Z7774,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3882⟩,⟨⟨(R u76 Z488 76),(R Z5742 u32 32),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1832,(R (R Z7026 u64 64) u116 116),Z1832,Z1832⟩,Z2973,(R (R Z4543 u32 32) u60 60)⟩,⟨⟨Z929,Z6050,Z929,Z929⟩,⟨Z2179,(R (R Z7272 u108 108) u116 116),Z2179,Z2179⟩,Z3206,(R Z5216 u22 22)⟩,⟨⟨Z1304,(R Z6496 u92 92),Z1304,Z1304⟩,⟨(R u109 Z2358 109),(R Z7552 u116 116),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3500,(R (R Z5459 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5629 u60 60) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1595 93),(R (R Z6832 u92 92) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2615 113),(R (R Z7802 u64 64) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4235⟩,⟨⟨(R u76 Z542 76),(R (R Z5799 u60 60) u102 102),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z7100 u108 108),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z2993,(R (R Z4592 u102 102) u103 103)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z6092,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z2212,(R Z7326 u116 116),Z2212,Z2212⟩,Z3293,(R Z5258 u32 32)⟩,⟨⟨(R Z1356 u92 92),Z6540,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2412 109),(R (R Z7612 u108 108) u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3649,(R (R Z5487 u22 22) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z5669 u60 60),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1753,(R Z6871 u116 116),Z1753,Z1753⟩,(R u120 Z2775 120),(R Z4367 u22 22)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5851 u60 60),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z2001,(R Z7139 u116 116),Z2001,Z2001⟩,Z3033,(R Z4632 u103 103)⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z6160,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R Z2264 u12 12),(R Z7370 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3319,Z5298⟩,⟨⟨(R Z1410 u92 92),Z6584,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u80 Z2477 80),(R Z7702 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3735,(R (R Z5523 u23 23) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5530 u23 23),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1468 29),(R Z6599 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z7712 u92 92) u108 108) u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3756⟩,⟨⟨(R u8 Z304 8),(R (R Z5708 u32 32) u102 102),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R Z1763 u102 102),(R Z6894 u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u120 Z2815 120),(R Z4403 u23 23)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5862,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u8 Z2034 8),(R Z7153 u108 108),(R u8 Z2034 8),(R u8 Z2034 8)⟩,Z3042,Z4652⟩,⟨⟨(R u93 Z1076 93),(R Z6212 u116 116),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7382 u64 64) u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3333,Z5306⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5565 u23 23) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1496 93),(R Z6660 u116 116),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R (R Z7748 u108 108) u116 116),Z2522,Z2522⟩,Z3854⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z5727 u32 32) u103 103),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1821,Z7001,Z1821,Z1821⟩,(R u120 (R (R Z2892 u88 88) u116 116) 120),(R Z4516 u32 32)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5998,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2136,(R (R Z7241 u92 92) u108 108),Z2136,Z2136⟩,(R u109 (R u93 Z3141 93) 109),(R Z4723 u60 60)⟩,⟨⟨(R Z1195 u88 88),(R Z6406 u92 92),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2329,(R (R Z7521 u64 64) u92 92),Z2329,Z2329⟩,Z3454,(R (R Z5440 u22 22) u60 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5599 u32 32) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1566 29),Z6740,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),(R (R Z7781 u64 64) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z4212 u32 32)⟩,⟨⟨(R u76 Z501 76),(R (R Z5751 u32 32) u60 60),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1837,Z7054,Z1837,Z1837⟩,Z2982,(R Z4552 u32 32)⟩,⟨⟨Z934,Z6068,Z934,Z934⟩,⟨(R Z2185 u108 108),(R Z7280 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3234 u64 64),(R (R Z5224 u23 23) u32 32)⟩,⟨⟨Z1323,(R (R Z6508 u92 92) u108 108),Z1323,Z1323⟩,⟨(R u45 Z2384 45),(R Z7580 u92 92),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3589,(R Z5466 u22 22)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5651 u60 60),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6842 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),(R (R Z7820 u108 108) u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4252⟩,⟨⟨(R u76 Z547 76),(R (R Z5815 u60 60) u102 102),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1943,(R Z7120 u92 92),Z1943,Z1943⟩,Z2998,(R Z4603 u102 102)⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z6120,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z2235,(R (R Z7346 u92 92) u108 108),Z2235,Z2235⟩,(R u120 Z3299 120),(R Z5263 u32 32)⟩,⟨⟨Z1368,Z6552,Z1368,Z1368⟩,⟨Z2440,(R Z7620 u116 116),Z2440,Z2440⟩,Z3684,(R (R Z5500 u22 22) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5534 u23 23) u32 32) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1484 93),(R Z6606 u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3763⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5714 u32 32) u60 60),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1789,Z6918,Z1789,Z1789⟩,(R u120 Z2822 120),(R Z4428 u32 32)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5954,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u8 Z2045 8),Z7175,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z3047,Z4672⟩,⟨⟨Z1091,(R Z6252 u92 92),Z1091,Z1091⟩,⟨(R u109 Z2316 109),Z7395,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3392,(R (R (R Z5422 u22 22) u23 23) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5572 u23 23),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6676,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2527 49),(R Z7752 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3873⟩,⟨⟨(R u65 Z441 65),(R Z5732 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1825,(R Z7010 u116 116),Z1825,Z1825⟩,(R u113 Z2934 113),(R (R Z4524 u32 32) u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6006 u116 116),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2150,(R Z7250 u108 108),Z2150,Z2150⟩,Z3158,Z4732⟩,⟨⟨(R Z1199 u88 88),(R Z6424 u108 108),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7533 u116 116),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3460,(R Z5449 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5603 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1582 93),(R Z6800 u116 116),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2587 49),Z7794,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4223 u103 103)⟩,⟨⟨Z531,(R (R Z5765 u60 60) u103 103),Z531,Z531⟩,⟨Z1851,(R Z7084 u92 92),Z1851,Z1851⟩,Z2986,Z4565⟩,⟨⟨Z980,(R Z6075 u108 108),Z980,Z980⟩,⟨Z2193,Z7311,Z2193,Z2193⟩,Z3258,(R Z5233 u23 23)⟩,⟨⟨Z1342,(R Z6516 u92 92),Z1342,Z1342⟩,⟨(R u45 Z2394 45),(R (R Z7587 u64 64) u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3633,(R (R Z5476 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5655 u32 32) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6850 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2731,(R Z7830 u108 108),Z2731,Z2731⟩,(R Z4331 u22 22)⟩,⟨⟨Z556,(R Z5830 u103 103),Z556,Z556⟩,⟨Z1983,Z7128,Z1983,Z1983⟩,Z3018,(R Z4615 u102 102)⟩,⟨⟨(R u20 Z999 20),Z6135,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z2239 u108 108),(R Z7355 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u120 Z3304 120),(R (R Z5277 u102 102) u103 103)⟩,⟨⟨Z1401,(R Z6568 u64 64),Z1401,Z1401⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7691 u92 92) u116 116),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3719,(R (R Z5507 u22 22) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5539 u23 23) u32 32) u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1488 93),(R (R Z6632 u108 108) u116 116),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),(R Z7734 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3797⟩,⟨⟨(R Z352 u103 103),(R (R Z5718 u32 32) u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1812 u103 103),Z6963,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2868 120),Z4468⟩,⟨⟨(R u80 Z757 80),Z5974,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z7206,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,Z3051,Z4692⟩,⟨⟨(R Z1143 u88 88),Z6350,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2320 109),(R Z7495 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3417,(R (R (R Z5428 u22 22) u23 23) u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5578 u23 23) u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1528 93),Z6723,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),(R Z7769 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3879⟩,⟨⟨Z459,(R Z5738 u32 32),Z459,Z459⟩,⟨Z1829,(R Z7019 u108 108),Z1829,Z1829⟩,Z2964,(R Z4534 u32 32)⟩,⟨⟨Z883,Z6030,Z883,Z883⟩,⟨Z2159,(R Z7265 u108 108),Z2159,Z2159⟩,Z3195,(R (R Z5213 u22 22) u102 102)⟩,⟨⟨(R u93 Z1287 93),Z6436,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7546 u108 108) u116 116),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3465,(R (R (R Z5456 u22 22) u32 32) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5617 u102 102) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1592 93),(R Z6812 u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2612 113),(R Z7799 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4231⟩,⟨⟨Z538,(R (R (R Z5793 u60 60) u102 102) u103 103),Z538,Z538⟩,⟨(R (R Z1869 u108 108) u116 116),Z7091,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z2990,Z4584⟩,⟨⟨(R Z985 u84 84),Z6082,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2203,Z7318,Z2203,Z2203⟩,Z3263,Z5245⟩,⟨⟨Z1353,Z6534,Z1353,Z1353⟩,⟨(R u45 Z2398 45),(R Z7605 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3642,(R (R Z5483 u22 22) u103 103)⟩⟩,⟨⟨⟨Z244,(R Z5661 u32 32),Z244,Z244⟩,⟨Z1735,(R Z6862 u64 64),Z1735,Z1735⟩,(R u120 Z2764 120),(R (R Z4336 u22 22) u102 102)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5841,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1996,Z7134,Z1996,Z1996⟩,Z3030,(R Z4627 u103 103)⟩,⟨⟨(R u20 Z1003 20),(R Z6148 u116 116),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2247,(R Z7363 u108 108),Z2247,Z2247⟩,(R u120 Z3308 120),(R (R Z5289 u60 60) u103 103)⟩,⟨⟨(R Z1407 u92 92),(R Z6576 u108 108),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u80 Z2470 80),(R (R Z7698 u92 92) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3730,(R (R Z5518 u23 23) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5556 u23 23) u60 60) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1492 93),(R (R Z6652 u64 64) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R Z7741 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3821⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z5723 u32 32) u102 102),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1817 u103 103),Z6993,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 (R Z2887 u116 116) 120),Z4495⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z5988 u92 92),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u109 Z2116 109),(R Z7221 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R (R Z3103 u92 92) u108 108) u116 116),Z4704⟩,⟨⟨(R Z1147 u88 88),(R Z6378 u116 116),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2324 109),(R Z7514 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3428,(R (R Z5434 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5585 u23 23) u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1535 93),Z6732,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R Z7775 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3885⟩,⟨⟨(R u76 Z489 76),(R (R Z5744 u32 32) u60 60),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1833,Z7039,Z1833,Z1833⟩,Z2975,(R (R Z4544 u32 32) u60 60)⟩,⟨⟨(R Z930 u84 84),Z6052,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2180,(R Z7273 u108 108),Z2180,Z2180⟩,Z3207,(R Z5217 u22 22)⟩,⟨⟨Z1307,(R Z6498 u92 92),Z1307,Z1307⟩,⟨(R u109 Z2361 109),(R Z7554 u116 116),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3503,(R (R (R Z5461 u22 22) u32 32) u60 60)⟩⟩,⟨⟨⟨Z141,(R Z5635 u60 60),Z141,Z141⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z6833 u92 92) u116 116),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2616 113),(R Z7805 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4236⟩,⟨⟨(R u76 Z543 76),(R Z5800 u102 102),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1934,(R Z7101 u116 116),Z1934,Z1934⟩,Z2994,(R Z4595 u102 102)⟩,⟨⟨(R u20 Z991 20),Z6102,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2215,Z7327,Z2215,Z2215⟩,Z3294,(R (R Z5259 u32 32) u102 102)⟩,⟨⟨(R Z1357 u92 92),(R Z6542 u108 108),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2420 109),(R Z7613 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3672,(R Z5494 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z5699 u60 60),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1759 u102 102),(R (R Z6873 u64 64) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2778,(R Z4368 u22 22)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5852,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z2002,(R Z7145 u108 108),Z2002,Z2002⟩,Z3034,(R (R Z4639 u60 60) u103 103)⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z6164,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R (R Z2266 u12 12) u60 60),Z7375,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3320,(R Z5300 u60 60)⟩,⟨⟨(R Z1411 u92 92),Z6588,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u80 Z2481 80),(R Z7703 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3737,(R (R Z5524 u23 23) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18867 ok18867)
