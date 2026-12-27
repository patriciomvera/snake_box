import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s15326 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7305793433487435923464) (lf 548869) (lf 548869)) (lf 417835) (lf 15906709713) (lf 6346382602065745772560)) (node (node (lf 95118293049477) (lf 13153894448) (lf 95118293049477) (lf 95118293049477)) (lf 57729259987013) (lf 3375413) (lf 7822194189957278826520)) (node (node (lf 12416393365) (lf 7674737348549831868472) (lf 12416393365) (lf 12416393365)) (lf 64327403610181) (lf 3309941) (lf 94569274654764)) (node (lf 90673421238059478307651620) (lf 15101305037) (lf 116559508168788) (lf 864790089333997620))) (node (node (node (lf 2483134469) (lf 8707836055084459556872) (lf 2483134469) (lf 2483134469)) (lf 4094009373) (lf 1777849) (lf 774698306516647952)) (node (node (lf 10035389090457605734408) (lf 127556503011396) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 57730333745161) (lf 3408193) (lf 7822284261949826400280)) (node (node (lf 120958896808076) (lf 936857582734803014) (lf 120958896808076) (lf 120958896808076)) (lf 9003002017000365523092) (lf 864780748316999696) (lf 954862088324022324)) (node (lf 35737416605713) (lf 12987084341976450662480) (lf 123156241842222) (lf 918839882871832640))) (node (node (node (lf 40133852274697) (lf 828739305840508940) (lf 40133852274697) (lf 40133852274697)) (lf 96718788228421268288241712) (lf 3482023) (lf 864770299064221712)) (node (node (lf 46732801187861) (lf 134155988795496) (lf 46732801187861) (lf 46732801187861)) (lf 130306155323533) (lf 3457359) (lf 1008898685977493532)) (node (lf 125905692598437) (lf 53332287332377) (lf 107212584845336) (lf 7084360466799689891884)) (node (lf 101716973740181) (lf 7047258181) (lf 107215269199936) (lf 16375513115))) (node (node (node (lf 42333143932939) (lf 7231952420594004721684) (lf 42333143932939) (lf 42333143932939)) (lf 46734412161093) (lf 3440925) (lf 7084252369413516525592)) (node (node (lf 117110136348821) (lf 891820483057057840) (lf 117110136348821) (lf 117110136348821)) (lf 5436448785) (lf 3473755) (lf 810733700605444124)) (node (lf 828755251310133384) (lf 1810643) (lf 918820090991370268) (lf 1008900880974135340)) (node (lf 3825639449) (lf 1621353597059760200) (lf 123158389325896) (lf 118756383326216)))) (node (node (node (node (lf 1204357) (lf 8707745983091911983112) (lf 1204357) (lf 1204357)) (lf 1548467) (lf 7852679221) (lf 774711504548495376)) (node (node (lf 7526974222789667537028) (lf 15570108464) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 44535120453641) (lf 3522869) (lf 864774695634190360)) (node (node (lf 14564139161) (lf 936849886153408568) (lf 14564139161) (lf 14564139161)) (lf 102762974726248130400632900) (lf 3391869) (lf 94569274982444)) (node (lf 846771849111306380) (lf 14832738461) (lf 810742501865848876) (lf 918833285130944564))) (node (node (node (lf 9463472261) (lf 81373255860236) (lf 9463472261) (lf 9463472261)) (lf 12953559213) (lf 134155989614776) (lf 918813493921431568)) (node (node (lf 114908697043081) (lf 114362497499206) (lf 114908697043081) (lf 114908697043081)) (lf 1679437) (lf 3522881) (lf 954846689523990552)) (node (node (lf 1351843) (lf 972886379753832518) (lf 1351843) (lf 1351843)) (lf 1540282755513507922) (lf 954842291477438480) (lf 954868685393788992)) (node (lf 12148170899) (lf 15101296856) (lf 864790088998453300) (lf 1008911876090413120))) (node (node (node (lf 92918464454789) (lf 1062926486464200716) (lf 92918464454789) (lf 92918464454789)) (lf 12953551032) (lf 3293449) (lf 79170609152016)) (node (node (lf 99516071190675) (lf 16375611508) (lf 99516071190675) (lf 99516071190675)) (lf 8707800064226900869260) (lf 3424597) (lf 774704903586414620)) (node (lf 125906229436549) (lf 123709622493337) (lf 83568655622168) (lf 7527136367765052981292)) (node (lf 6936804533563976614036) (lf 6778560549) (lf 105558888177728) (lf 108860241657883))) (node (node (node (lf 42333143932933) (lf 8560181044298291658772) (lf 42333143932933) (lf 42333143932933)) (lf 1026937276964839618) (lf 3195173) (lf 8264843990133075312664)) (node (node (lf 7822230218758660702340) (lf 972886377069330480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 53331750395977) (lf 3375457) (lf 7822284264148849655836)) (node (lf 1044936279962468488) (lf 1810525) (lf 85767678877724) (lf 954868679756480558)) (node (lf 106115288703129) (lf 15638241449) (lf 1008918477656555596) (lf 9127854088)))) (node (node (node (node (lf 1335435) (lf 8560181037701221892104) (lf 1335435) (lf 1335435)) (lf 1548349) (lf 16443547829) (lf 92368640999440)) (node (node (lf 1179786) (lf 107764488110136) (lf 1179786) (lf 1179786)) (lf 48933703852101) (lf 3473719) (lf 1008889885857529880)) (node (node (lf 1286173) (lf 8560181070686570725444) (lf 1286173) (lf 1286173)) (lf 119311307530389) (lf 3506557) (lf 11274879022)) (node (lf 8707709974640019669132) (lf 778327) (lf 94568939323436) (lf 918833285802065972))) (node (node (node (lf 10000375941) (lf 114358605185036) (lf 10000375941) (lf 10000375941)) (lf 12684992669) (lf 1711438234930348092) (lf 7084360451406527102992)) (node (node (lf 1466515) (lf 134153707094086) (lf 1466515) (lf 1466515)) (lf 59928820162573) (lf 3375433) (lf 8265060162915189489688)) (node (node (lf 1351717) (lf 1098987169320435782) (lf 1351717) (lf 1351717)) (lf 1777753) (lf 702645109250031640) (lf 123156577386568)) (node (lf 29140480991253) (lf 942183) (lf 918833290969448500) (lf 1008922871206674504))) (node (node (node (lf 83572548509828) (lf 108861583835156) (lf 83572548509828) (lf 83572548509828)) (lf 565315) (lf 3195157) (lf 8265060158517142978576)) (node (node (lf 86321931657349) (lf 882795695508586532) (lf 86321931657349) (lf 86321931657349)) (lf 1504253957957566534) (lf 3408215) (lf 85766739181596)) (node (lf 8412526037914533249156) (lf 778333) (lf 92369916755996) (lf 954857684640268332)) (node (lf 9002857884217955877012) (lf 15906676933) (lf 1008913531800387648) (lf 7969660047360073564168))) (node (node (node (lf 112709673787531) (lf 107763145932836) (lf 112709673787531) (lf 112709673787531)) (lf 8412670172895966150788) (lf 3457325) (lf 864783497632940056)) (node (node (lf 1245330) (lf 108860241657904) (lf 1245330) (lf 1245330)) (lf 123709085556881) (lf 3539297) (lf 954848888547246108)) (node (lf 11611234443) (lf 6510321693) (lf 1008913529384468508) (lf 5771952174)) (node (lf 12416622745) (lf 7315693645) (lf 116561319477332) (lf 882780298319101960)))) (node (node (node (node (lf 873787397950750852) (lf 7969930263337716285448) (lf 873787397950750852) (lf 873787397950750852)) (lf 532541) (lf 2007257) (lf 6641602564839673528336)) (node (node (lf 44533509398541) (lf 12349079608) (lf 44533509398541) (lf 44533509398541)) (lf 48933166948361) (lf 3473723) (lf 810731501582188568)) (node (node (lf 121508719730837) (lf 8560262135479863541828) (lf 121508719730837) (lf 121508719730837)) (lf 9003002018649834406084) (lf 702640711203520528) (lf 123156577386542)) (node (lf 1360121175547961386) (lf 106390194929471084095537232) (lf 1008900880973979692) (lf 954868679756546112))) (node (node (node (lf 13221798021) (lf 9396289548) (lf 13221798021) (lf 13221798021)) (lf 516143) (lf 211114890362944) (lf 8264952072126085890064)) (node (node (lf 29139004465171) (lf 13959692368) (lf 29139004465171) (lf 29139004465171)) (lf 100344827939109294114947084) (lf 3539277) (lf 810740302372831260)) (node (node (lf 10773348927598900822020) (lf 1099008060041363564) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 53332287348809) (lf 864774695634100248) (lf 810742494416715820)) (node (lf 64325255864341) (lf 1876163) (lf 1008905283517022260) (lf 9932333076))) (node (node (node (lf 1155211) (lf 129752305074196) (lf 1155211) (lf 1155211)) (lf 1614019) (lf 3490073) (lf 756690509505986584)) (node (node (lf 117108257235077) (lf 972867688056160292) (lf 117108257235077) (lf 117108257235077)) (lf 183624750678086) (lf 3539287) (lf 1008892084880785436)) (node (lf 11275657378) (lf 680011) (lf 864780749122306076) (lf 918828887755554860)) (node (lf 170428060811302) (lf 15369543845) (lf 116561319460936) (lf 101164197019656))) (node (node (node (lf 112709673787525) (lf 134151425392676) (lf 112709673787525) (lf 112709673787525)) (lf 5839052807) (lf 3408175) (lf 6641602569237720039448)) (node (node (lf 1261056277933662228) (lf 7305793459875714990136) (lf 1261056277933662228) (lf 1261056277933662228)) (lf 5839167571) (lf 3285391) (lf 918820091662532636)) (node (lf 26941055082509) (lf 761933) (lf 105564391891008) (lf 1008918473160097838)) (node (lf 864792845361676440) (lf 15906480301) (lf 123158389325910) (lf 1062924286098276360))))) (node (node (node (node (node (lf 548883) (lf 7674728314962298044424) (lf 548883) (lf 548883)) (lf 417819) (lf 15839592656) (lf 702640711539064848)) (node (node (lf 112710479093893) (lf 13288128560) (lf 112710479093893) (lf 112710479093893)) (lf 40136939708425) (lf 3391797) (lf 774702704563159064)) (node (node (lf 14563877013) (lf 8560181064089500958776) (lf 14563877013) (lf 14563877013)) (lf 48933972254741) (lf 3449251) (lf 810742502201393196)) (node (lf 90673421238059478307651596) (lf 15101304989) (lf 13087604822) (lf 7527136372163099492404))) (node (node (node (lf 2483200005) (lf 9002983960264349253640) (lf 2483200005) (lf 2483200005)) (lf 499757) (lf 16443580633) (lf 8264916043329066860560)) (node (node (lf 9731940489) (lf 129755526299716) (lf 9731940489) (lf 9731940489)) (lf 99135164195684672269221896) (lf 3440961) (lf 864774697110732824)) (node (node (lf 990895282651824268) (lf 8560262136579375169606) (lf 990895282651824268) (lf 990895282651824268)) (lf 9003002018649834291348) (lf 79169669586960) (lf 1008905283852566580)) (node (lf 1466419) (lf 12987084341976316444752) (lf 123151745310766) (lf 8265060184905422045248))) (node (node (node (lf 9740205138888510980100) (lf 882782501369053196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11806492703664705601592) (lf 3514795) (lf 8265006115321614434320)) (node (node (lf 83417800140907063963435012) (lf 15570305128) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 130305886822541) (lf 3539279) (lf 774704902646890524)) (node (lf 125906229469349) (lf 48933972287513) (lf 918823944382414872) (lf 7822230229749414133804)) (node (lf 103916265447573) (lf 7047258149) (lf 918839888039215168) (lf 1048603))) (node (node (node (lf 24740957921293) (lf 7305739396888977145876) (lf 24740957921293) (lf 24740957921293)) (lf 97926681079912863791333380) (lf 3473693) (lf 702645109585575960)) (node (node (lf 6641530511650192507012) (lf 1044942872669356080) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 6510223433) (lf 3490139) (lf 8264952078723155656732)) (node (lf 1044936279962468516) (lf 1810635) (lf 918841536836894748) (lf 864790088797028398)) (node (lf 4362543129) (lf 197919140266084) (lf 954875276826345539) (lf 127552476479496)))) (node (node (node (node (lf 1335429) (lf 882780302345797640) (lf 1335429) (lf 1335429)) (lf 1548459) (lf 7852433461) (lf 92368640786448)) (node (node (lf 7527046280383705464964) (lf 15838576688) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 57730333745223) (lf 3359031) (lf 83567715926040)) (node (node (lf 119307280490633) (lf 8707908139066776682552) (lf 119307280490633) (lf 119307280490633)) (lf 102762089264516544363790356) (lf 3416479) (lf 1008900885806055468)) (node (lf 1062952877763674276) (lf 1008927826794610844) (lf 810742495423397932) (lf 954862082686779444))) (node (node (node (lf 10000343173) (lf 90169349013516) (lf 10000343173) (lf 10000343173)) (lf 12953559197) (lf 8658002029) (lf 954842291477266448)) (node (node (lf 114358941221000) (lf 118760544075846) (lf 114358941221000) (lf 114358941221000)) (lf 59928551710733) (lf 3547567) (lf 1008889885857742872)) (node (node (lf 1368227) (lf 8707908146763358076998) (lf 1368227) (lf 1368227)) (lf 1540279456911474758) (lf 79170609111056) (lf 105564391260224)) (node (lf 98968060313746) (lf 15101296848) (lf 98966985834548) (lf 954875276826345544))) (node (node (node (lf 92919001325701) (lf 90169885884436) (lf 92919001325701) (lf 92919001325701)) (lf 12953551032) (lf 3408145) (lf 1008885487811231760)) (node (node (lf 117108257235091) (lf 747687706687225892) (lf 117108257235091) (lf 117108257235091)) (lf 8707854109071898083468) (lf 3490133) (lf 8264916049926136627228)) (node (lf 6641602578041397330052) (lf 14564368537) (lf 1008895936929988632) (lf 7822284272944942678060)) (node (lf 9002857885867424759972) (lf 15906709733) (lf 107215269314624) (lf 76974940848136))) (node (node (node (lf 42334217805837) (lf 891794098670321684) (lf 42334217805837) (lf 42334217805837)) (lf 954875284410613892) (lf 3260709) (lf 774711505085366296)) (node (node (lf 7822230220957683957892) (lf 1044943972181000240) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 44535388905489) (lf 3408225) (lf 864776896133988380)) (node (lf 1044936279962452104) (lf 6510321749) (lf 107212853395484) (lf 105558888153134)) (node (lf 12953526453) (lf 1908905) (lf 1008918473160097859) (lf 7305649318299359805448)))) (node (node (node (node (lf 1597579) (lf 8707754990291166740488) (lf 1597579) (lf 1597579)) (lf 4362575925) (lf 16443416757) (lf 92368641114128)) (node (node (lf 1187857) (lf 108863999754296) (lf 1187857) (lf 1187857)) (lf 57729796874309) (lf 3506487) (lf 7084360455804573614104)) (node (node (lf 10478164998020038606868) (lf 891820486949388356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 121510599237781) (lf 3539325) (lf 112161460944942)) (node (lf 1062952877763625100) (lf 1843297) (lf 107213927022636) (lf 8265060178308352278580))) (node (node (node (lf 13221601413) (lf 118756651761676) (lf 13221601413) (lf 13221601413)) (lf 864795044384964764) (lf 1711438234393477180) (lf 810727102596153360)) (node (node (lf 1728659) (lf 13288603718) (lf 1728659) (lf 1728659)) (lf 59928551661581) (lf 3375437) (lf 954846689658306584)) (node (node (lf 55528894341157) (lf 972891877311971408) (lf 55528894341157) (lf 55528894341157)) (lf 53332287348821) (lf 774708756306296856) (lf 1008918477992099916)) (node (lf 64324987412517) (lf 843843) (lf 954862082686738484) (lf 123151745466440))) (node (node (node (lf 92368641532036) (lf 114359142055956) (lf 92368641532036) (lf 92368641532036)) (lf 581699) (lf 3293461) (lf 954842291611795472)) (node (node (lf 99516339658901) (lf 7969885242734605287460) (lf 99516339658901) (lf 99516339658901)) (lf 183623811153990) (lf 3424599) (lf 918820090991198236)) (node (lf 8412526040113556504708) (lf 761931) (lf 774708756574732316) (lf 94563771940908)) (node (lf 9002857885867424645268) (lf 15906676901) (lf 112155286896707) (lf 8559955857719852957704))) (node (node (node (lf 112710479093899) (lf 108862657576996) (lf 112710479093899) (lf 112710479093899)) (lf 1630279) (lf 3506477) (lf 92369177870360)) (node (node (lf 1253401) (lf 1044953867785797680) (lf 1253401) (lf 1253401)) (lf 14027432081) (lf 3309923) (lf 85767678918684)) (node (lf 94569476931722) (lf 6241820749) (lf 94569275613228) (lf 123151745351726)) (node (lf 12953526441) (lf 7315497005) (lf 1008922871206674499) (lf 891787497708060680)))) (node (node (node (node (lf 2483101701) (lf 8560226073697495678984) (lf 2483101701) (lf 2483101701)) (lf 4094074925) (lf 2007225) (lf 7084324422609508073488)) (node (node (lf 44533509398537) (lf 108864805060676) (lf 44533509398537) (lf 44533509398537)) (lf 57729259970569) (lf 3506491) (lf 8264952076524132401176)) (node (node (lf 103364630315148) (lf 972885280242204740) (lf 103364630315148) (lf 103364630315148)) (lf 8117540287063797563540) (lf 92369916657680) (lf 864790095776448564)) (node (lf 35737416622125) (lf 12986944728738600517712) (lf 1008913530458210348) (lf 105558888218688))) (node (node (node (lf 2617319431) (lf 9002749775282748817420) (lf 2617319431) (lf 2617319431)) (lf 1581121) (lf 3293443) (lf 864770298124697616)) (node (node (lf 29139004497941) (lf 127557845188696) (lf 29139004497941) (lf 29139004497941)) (lf 100344827939107644646129676) (lf 3359055) (lf 864783497901375516)) (node (lf 88255274414894044026257412) (lf 53332287348761) (lf 864780748853870616) (lf 954857684640055340)) (node (lf 64324987297813) (lf 15302410402) (lf 1008913530995081268) (lf 393243))) (node (node (node (lf 1400971) (lf 134150351650836) (lf 1400971) (lf 1400971)) (lf 1630403) (lf 3522841) (lf 6346382606463792283672)) (node (node (lf 117110136316053) (lf 7969885243834116915238) (lf 117110136316053) (lf 117110136316053)) (lf 1712209) (lf 3359067) (lf 7084360458003596869660)) (node (lf 1368226) (lf 679963) (lf 864776894858919964) (lf 8265060173910305767468)) (node (lf 170428463513638) (lf 9003074085041038983332) (lf 5771952195) (lf 107761266884616))) (node (node (node (lf 95118293082253) (lf 11006902308) (lf 95118293082253) (lf 95118293082253)) (lf 1630402) (lf 3457327) (lf 7084324427007554584600)) (node (node (lf 1261056277933662216) (lf 7674728341350577111096) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 7718232147) (lf 3482023) (lf 8265060165114212745244)) (node (lf 59926672416805) (lf 6241755165) (lf 107215269986368) (lf 116554004594734)) (node (lf 499755) (lf 130307430383788) (lf 684626313969074192) (lf 1098953083654111240))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7969876220142187741192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 352283) (lf 7852679251) (lf 7526974222785304559632)) (node (node (lf 112711552966797) (lf 13959299120) (lf 112711552966797) (lf 112711552966797)) (lf 48933703852103) (lf 3424565) (lf 8264916047727113371672)) (node (node (lf 12416393353) (lf 891813889879621688) (lf 12416393353) (lf 12416393353)) (lf 64327403610133) (lf 3219847) (lf 864785697729937452)) (node (lf 90673421238057828838834188) (lf 14832804045) (lf 123156577935456) (lf 7822284277342989189172))) (node (node (node (lf 4630683653) (lf 972852294893371400) (lf 4630683653) (lf 4630683653)) (lf 499741) (lf 16443449529) (lf 810727101253926928)) (node (node (lf 14026940557) (lf 134153572876356) (lf 14026940557) (lf 14026940557)) (lf 630859) (lf 3473729) (lf 8265006119719660945432)) (node (node (lf 303139) (lf 8707836089169320017990) (lf 303139) (lf 303139)) (lf 12617996333166656897094) (lf 107212047974416) (lf 105564391145536)) (node (lf 434227) (lf 123709890961617) (lf 123158389325870) (lf 954868679890862144))) (node (node (node (lf 9740205143286557491204) (lf 8560181039900245147660) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 11806492703664705601584) (lf 3547567) (lf 918813493921644560)) (node (node (lf 83418980732527781374738436) (lf 134156257230956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707854109071898132676) (lf 3375445) (lf 7527046286976412385308)) (node (lf 125906229502117) (lf 53332287234073) (lf 918817891968114712) (lf 8264952087519248678956)) (node (lf 101716973625493) (lf 7852564549) (lf 954868679756505152) (lf 891813885987192859))) (node (node (node (lf 42333143965709) (lf 7674674278363839266836) (lf 42333143965709) (lf 42333143965709)) (lf 97926681115941660810297348) (lf 3490077) (lf 7526974227183351070744)) (node (node (lf 7822122132367603810436) (lf 1098986069003108400) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 5436416017) (lf 3539291) (lf 864776895194464284)) (node (lf 1044928033423917192) (lf 1728715) (lf 954848888547205148) (lf 1008905279020367918)) (node (lf 35737953542169) (lf 1621353597059760200) (lf 112155958018115) (lf 129751499767816)))) (node (node (node (node (lf 1597573) (lf 7674737322161552801800) (lf 1597573) (lf 1597573)) (lf 1466539) (lf 13724904574675183108148) (lf 810740301567524880)) (node (node (lf 7527046286980775231620) (lf 16375513136) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 48933166964745) (lf 3408183) (lf 918817891967942680)) (node (node (lf 972878684850651272) (lf 7674737355146901635140) (lf 972878684850651272) (lf 972878684850651272)) (lf 102762974726248130400632852) (lf 3441021) (lf 98967321215022)) (node (lf 1062944631225090188) (lf 6510338135) (lf 864785697394393132) (lf 1008905279020531764))) (node (node (node (lf 11074084997) (lf 9395634188) (lf 11074084997) (lf 11074084997)) (lf 12685058221) (lf 1711438234930479196) (lf 79170608939024)) (node (node (lf 1220755) (lf 127556637229126) (lf 1220755) (lf 1220755)) (lf 59928820162629) (lf 3195205) (lf 7822338305145354944536)) (node (node (lf 1400995) (lf 9003056051943247773766) (lf 1400995) (lf 1400995)) (lf 1540282755513507910) (lf 1008885487811190800) (lf 1008911880922333248)) (node (lf 1482805) (lf 15101264080) (lf 98960878886964) (lf 112155958018120))) (node (node (node (lf 92919001391241) (lf 9932505108) (lf 92919001391241) (lf 92919001391241)) (lf 1581244) (lf 3457297) (lf 7822338300747308433424)) (node (node (lf 99516339626131) (lf 972867685371478052) (lf 99516339626131) (lf 99516339626131)) (lf 6376005703) (lf 3539285) (lf 810733698323693596)) (node (lf 8412526040113757855906) (lf 15101272217) (lf 1008889885857701912) (lf 864785692227010604)) (node (lf 9002857885867424759956) (lf 15638241477) (lf 1008911880586788928) (lf 7305541231908302716936))) (node (node (node (lf 86321394720907) (lf 1098959681529741332) (lf 86321394720907) (lf 86321394720907)) (lf 1026932878448541828) (lf 3309861) (lf 92369177657368)) (node (node (lf 7822230220957885309060) (lf 1062958370958917680) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 53331750395921) (lf 3490145) (lf 8265006121918684200988)) (node (lf 1400875) (lf 6510321741) (lf 1008895937198424092) (lf 1008911876090232878)) (node (lf 101716973658265) (lf 1941613) (lf 1008918479804039244) (lf 7969732104954111623176)))) (node (node (node (node (lf 1335443) (lf 9002902895471056437256) (lf 1335443) (lf 1335443)) (lf 4362575917) (lf 134705476960436) (lf 1008898685172187152)) (node (node (lf 26939175837705) (lf 114361557975096) (lf 26939175837705) (lf 26939175837705)) (lf 44535120437257) (lf 3359035) (lf 810731500642664472)) (node (node (lf 10478164998020038606860) (lf 8560226106682844512324) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 134704738771093) (lf 3383707) (lf 116559507521582)) (node (lf 26941189349415) (lf 53332690018385) (lf 94563771899948) (lf 1008905279020646452))) (node (node (node (lf 11074183301) (lf 129751768203276) (lf 11074183301) (lf 11074183301)) (lf 532543) (lf 1711431637323710524) (lf 7822230214356251344912)) (node (node (lf 1220629) (lf 127557308317776) (lf 1220629) (lf 1220629)) (lf 100344827939109294114947140) (lf 3457357) (lf 1008889885857857560)) (node (node (lf 10773348927599370608674) (lf 8707908156658962727000) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 48934106603593) (lf 89620398587928) (lf 1008922876038611028)) (node (lf 31339638464533) (lf 942147) (lf 98966985949236) (lf 954875276960628812))) (node (node (node (lf 92369178402948) (lf 118757188632596) (lf 92369178402948) (lf 92369178402948)) (lf 614467) (lf 3408153) (lf 8265096187314162008080)) (node (node (lf 117108525703317) (lf 8560181053094384680996) (lf 117108525703317) (lf 117108525703317)) (lf 183624750727242) (lf 3473751) (lf 954848888547033116)) (node (lf 3154436103) (lf 778323) (lf 89620667023388) (lf 1008900880974020652)) (node (lf 3825623079) (lf 16443547845) (lf 112163272884296) (lf 9002677715489687502856))) (node (node (node (lf 86321394720901) (lf 127554355527716) (lf 86321394720901) (lf 86321394720901)) (lf 5839069255) (lf 3522861) (lf 1008898685709058072)) (node (node (lf 31337759285257) (lf 118755846455344) (lf 31337759285257) (lf 31337759285257)) (lf 15101206673) (lf 3211625) (lf 1008892084880998428)) (node (lf 1417261) (lf 761941) (lf 11275624494) (lf 954875276826345518)) (node (lf 12953526425) (lf 15906676941) (lf 1008922877850550356) (lf 972852292208689160)))) (node (node (node (node (lf 4630585349) (lf 936823497874341896) (lf 4630585349) (lf 4630585349)) (lf 4094074909) (lf 1908953) (lf 7527046280379342618640)) (node (node (lf 1225005488064790536) (lf 114362363281476) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 48933703852041) (lf 3522875) (lf 864774696171208728)) (node (node (lf 120956816359564) (lf 1062957272789778500) (lf 120956816359564) (lf 120956816359564)) (lf 9003002018649834406036) (lf 774698305241579536) (lf 98967321378868)) (node (lf 26941189365777) (lf 12987084341976450695256) (lf 112161125400622) (lf 1008911876090298432))) (node (node (node (lf 4764803079) (lf 1098955282677366796) (lf 4764803079) (lf 4764803079)) (lf 70922862534705) (lf 3318163) (lf 7527136352371890192400)) (node (node (lf 46731190542357) (lf 14496563288) (lf 46731190542357) (lf 46731190542357)) (lf 112713566560397) (lf 3408207) (lf 92369446305820)) (node (lf 99517413531813) (lf 48934106505241) (lf 864774695835664408) (lf 94563771727916)) (node (lf 93089501971846011145191444) (lf 1876069) (lf 105564055601216) (lf 13153894427))) (node (node (node (lf 1663115) (lf 9933160468) (lf 1663115) (lf 1663115)) (lf 1663171) (lf 3375389) (lf 702645107840745496)) (node (node (lf 99516339626117) (lf 891813885987192880) (lf 99516339626117) (lf 99516339626117)) (lf 5436448841) (lf 3391835) (lf 810733699665920028)) (node (lf 128104447385737) (lf 614427) (lf 85766739353628) (lf 954857684774584364)) (node (lf 1515577) (lf 7047274567) (lf 13086933064) (lf 108860778528776))) (node (node (node (lf 112710479126669) (lf 11141120038) (lf 112710479126669) (lf 112710479126669)) (lf 44535120453701) (lf 3506479) (lf 774702703623634968)) (node (node (lf 10330573028832560971784) (lf 8560172056890246201400) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 116562394103954) (lf 3195253) (lf 954848888681562140)) (node (lf 59926672416781) (lf 761885) (lf 13087604808) (lf 1008922871206674478)) (node (lf 499739) (lf 1941713) (lf 8264825971336519286800) (lf 74775381016584))))) (node (node (node (node (node (lf 1138821) (lf 8560172030501967134728) (lf 1138821) (lf 1138821)) (lf 11584834534455200006170) (lf 2007157) (lf 702640712478588944)) (node (node (lf 6346382602072256233604) (lf 14496235568) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 57729796874311) (lf 3506485) (lf 810731499300438040)) (node (node (lf 14563877001) (lf 8560226100085774745656) (lf 14563877001) (lf 14563877001)) (lf 64327135043605) (lf 3375485) (lf 954857690277511212)) (node (lf 130304812884109) (lf 14832803997) (lf 123158389915744) (lf 864790090273521716))) (node (node (node (lf 4630814725) (lf 8707908112678497615880) (lf 4630814725) (lf 4630814725)) (lf 12953559221) (lf 15638143161) (lf 79169669414928)) (node (node (lf 14026940553) (lf 13154385988) (lf 14026940553) (lf 14026940553)) (lf 112163810721930) (lf 3506497) (lf 918817891968155672)) (node (node (lf 319523) (lf 9002983994349209714758) (lf 319523) (lf 319523)) (lf 12617996333166656897094) (lf 918813493921603600) (lf 918839888374759488)) (node (lf 942131) (lf 123709823844560) (lf 864790095440904244) (lf 8265096213702441074752))) (node (node (node (lf 84122371432581) (lf 972854493916626956) (lf 84122371432581) (lf 84122371432581)) (lf 11806492703664705568816) (lf 3211529) (lf 954842291477479440)) (node (node (lf 86321931657363) (lf 15838740588) (lf 86321931657363) (lf 86321931657363)) (lf 8117504253868195217548) (lf 3391829) (lf 7822194192156302082076)) (node (lf 125905692565637) (lf 15101272277) (lf 954846689523949592) (lf 864785691287486508)) (node (lf 134702591025317) (lf 7852564517) (lf 954870336271843392) (lf 972886377069330459))) (node (node (node (lf 42334217707533) (lf 7969885233938512265236) (lf 42334217707533) (lf 42334217707533)) (lf 125908377247941) (lf 3522845) (lf 702645110525100056)) (node (node (lf 7822230220957885309074) (lf 107760730013744) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 6510223377) (lf 3318163) (lf 7527136358968959959068)) (node (lf 8560118005452542083208) (lf 14765670602) (lf 954870333855924252) (lf 918839882200645678)) (node (lf 106115288703145) (lf 1908965) (lf 112163272966220) (lf 134149546344456)))) (node (node (node (node (lf 1204363) (lf 7969885227341442498568) (lf 1204363) (lf 1204363)) (lf 12617924778) (lf 16443547861) (lf 864783497096069136)) (node (node (lf 1187979) (lf 1048624) (lf 1187979) (lf 1187979)) (lf 57729259986953) (lf 3424567) (lf 83568655450136)) (node (node (lf 237595) (lf 7969885260326791331908) (lf 237595) (lf 237595)) (lf 102762974726246480931749908) (lf 3473789) (lf 105564391079982)) (node (lf 1062952877763674252) (lf 794719) (lf 864785690951942188) (lf 7822338320538517733428))) (node (node (node (lf 13221568645) (lf 107761535320076) (lf 13221568645) (lf 13221568645)) (lf 12685058205) (lf 1711438234930479164) (lf 1008885487811018768)) (node (node (lf 12013707411) (lf 129755660517446) (lf 12013707411) (lf 12013707411)) (lf 44535388872717) (lf 3293509) (lf 918817892639277080)) (node (node (lf 1466531) (lf 1044943973791891526) (lf 1466531) (lf 1466531)) (lf 1540282755446358086) (lf 1008913528579162128) (lf 112161460944968)) (node (lf 31339638579221) (lf 827459) (lf 107214463893556) (lf 1008918473160097864))) (node (node (node (lf 756688309946753156) (lf 107762072190996) (lf 756688309946753156) (lf 756688309946753156)) (lf 1581240) (lf 3522833) (lf 918813494592765968)) (node (node (lf 117108525670547) (lf 1098968476816900132) (lf 117108525670547) (lf 117108525670547)) (lf 1504253957957566534) (lf 3359063) (lf 864776894657445916)) (node (lf 8412490009117514285188) (lf 123159866671256) (lf 1008913529116033048) (lf 8265006130714777223212)) (node (lf 9002839869819446395028) (lf 16443613413) (lf 1008911876090257472) (lf 7305577260705321746440))) (node (node (node (lf 95117487743115) (lf 11006246948) (lf 95117487743115) (lf 95117487743115)) (lf 1026937276495052932) (lf 3391789) (lf 810740302104395800)) (node (node (lf 1253523) (lf 1098987168514752560) (lf 1253523) (lf 1253523)) (lf 15101206733) (lf 3514795) (lf 918820090991411228)) (node (lf 3154485291) (lf 794717) (lf 1008892084880957468) (lf 116553870278702)) (node (lf 12416622761) (lf 7315742797) (lf 116554004594755) (lf 828737101985349640)))) (node (node (node (node (lf 1597587) (lf 891787501600555016) (lf 1597587) (lf 1597587)) (lf 4362575901) (lf 2007273) (lf 774698303832293392)) (node (node (lf 44531361882121) (lf 127555697705016) (lf 44531361882121) (lf 44531361882121)) (lf 57730333745221) (lf 3391803) (lf 7527082313574408159256)) (node (node (lf 85837127663780156267462668) (lf 936856483223175236) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 134704470204565) (lf 3211649) (lf 11274993710)) (node (lf 11142112670088899674150) (lf 70925010280529) (lf 1008900885470511148) (lf 918839882200711232))) (node (node (node (lf 13221666949) (lf 134149814779916) (lf 13221666949) (lf 13221666949)) (lf 4362592303) (lf 8657838145) (lf 810727103535677456)) (node (node (lf 15944596496403) (lf 129756331606096) (lf 15944596496403) (lf 15944596496403)) (lf 100344237589254090412032012) (lf 3490125) (lf 774711505353801756)) (node (node (lf 10773348923200854310916) (lf 1062968267906056280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 48934106603545) (lf 810737553325326360) (lf 123156577386582)) (node (lf 64325255864357) (lf 106994141370981130044981282) (lf 98961818411060) (lf 8265096220299510841420))) (node (node (node (lf 92369178460297) (lf 127553281785876) (lf 92369178460297) (lf 92369178460297)) (lf 680003) (lf 3424537) (lf 1008885487811346448)) (node (node (lf 99516071190661) (lf 891802894763343908) (lf 99516071190661) (lf 99516071190661)) (lf 183624750727238) (lf 3490135) (lf 85767678705692)) (node (lf 6912598055) (lf 778267) (lf 85766403637276) (lf 7822338316140471222316)) (node (lf 170428463513650) (lf 16443547813) (lf 116553870278723) (lf 9127198728))) (node (node (node (lf 95117487743109) (lf 129753378816036) (lf 95117487743109) (lf 95117487743109)) (lf 6912925767) (lf 3359023) (lf 774702701878804504)) (node (node (lf 48929945329673) (lf 129750962896944) (lf 48929945329673) (lf 48929945329673)) (lf 123159329734800) (lf 3309929) (lf 7822338307344378200092)) (node (lf 59926403964941) (lf 6241820701) (lf 98967322124340) (lf 112155958018094)) (node (lf 12416524441) (lf 15906676909) (lf 123151745466435) (lf 1044909887320358920)))) (node (node (node (node (lf 1409392645) (lf 8560262102494514708488) (lf 1409392645) (lf 1409392645)) (lf 499765) (lf 1908921) (lf 7822194185559232315408)) (node (node (lf 1225023082331250700) (lf 118760409858116) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 57729796874249) (lf 3375425) (lf 7527136356769936703512)) (node (node (lf 120958896808084) (lf 8560226107782356140102) (lf 120958896808084) (lf 120958896808084)) (lf 9002984002601856041108) (lf 89619861717008) (lf 918833291304992820)) (node (lf 35737416622097) (lf 12987084341976450695248) (lf 5771911214) (lf 7822338327135587500096))) (node (node (node (lf 1122313) (lf 8707691942095406694412) (lf 1122313) (lf 1122313)) (lf 11806208975238779568176) (lf 3449251) (lf 7822284257551779889168)) (node (node (lf 46732801155093) (lf 129757942218856) (lf 46732801155093) (lf 46732801155093)) (lf 114912724033677) (lf 3440975) (lf 918826693429919772)) (node (lf 95119098552453) (lf 53332287332425) (lf 83567716098072) (lf 1008900880973807660)) (node (lf 93091568025198314593337364) (lf 7852597349) (lf 105557948653632) (lf 15838576667))) (node (node (node (lf 1155085) (lf 1098959680723877908) (lf 1155085) (lf 1155085)) (lf 1728707) (lf 3391773) (lf 6641530511643681980440)) (node (node (lf 117108525670533) (lf 1044936275599491120) (lf 117108525670533) (lf 117108525670533)) (lf 6510223437) (lf 3440987) (lf 7527082315773431414812)) (node (lf 128105521160329) (lf 12765570287955020955674) (lf 107212853280796) (lf 8265096202707324796972)) (node (lf 4362543157) (lf 7047274535) (lf 123151745351747) (lf 114358336749576))) (node (node (node (lf 112711552868493) (lf 12348489776) (lf 112711552868493) (lf 112711552868493)) (lf 48933166964805) (lf 3522863) (lf 7527046284777389129752)) (node (node (lf 10268876937) (lf 882806690624864312) (lf 10268876937) (lf 10268876937)) (lf 1744981) (lf 3277173) (lf 1008892084881113116)) (node (lf 59926403915789) (lf 15101305045) (lf 112161461657676) (lf 123151745466414)) (node (lf 516147) (lf 1908945) (lf 756690508969115664) (lf 7969822176946659196936))))))
set_option maxRecDepth 524288 in
private def p15326 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x48a48ac22100c6045240dc91510360a0c48f430d85f20cdc186498586f226144ed49eb868e0eb24f4c0d3039d278e10a819b13c5279e1eb815293cb03540e144cb845e132a4c3c36d136e261a4f1c16f0305278617c84da93bf01f408e49dd881606fa4d3c1f50491132e069811a88ff066423f82d4836308844d3840b08ce144c4ed41178362045a243c2ef07020eaa240c47703310d6e0df8481090e0c8c265835b0619276e1f98379086927661bc898692d3102c4b4416b809a07dc1f5816a93af0a9415c49d58706274e17a83aa93a300141db49cf87ee0eea03bc21f081610c2037c07700dd27361a689be80df01bc00c49cb85ea02aa266c49b0a2111160df8445099927264aa8432856b266415a4969843e25a421849c787aa09b24e2c48905a90936114824c938707d412549c180f6046a4dfc2f5075926f615282d4937707d412749b988f612424dbc51109c20e624dac0bb022525a64b481be93670744106818a9363038408f49af83d6093a4d6c1a5064526ae0d981849353268415b49a784360dcc03580c1022d26961a389a386fe0ea223fc47f0985268625a8462933312dc288414d87ae05324c2c50f096a0ae24bac07b0241115622f8454829f00b40a740af815e06aa24bc19908f6125a1e2c30707890926115824884df0f64137431387920c4a268c4d1064900861e1802092a70f6401c827084df00e41374045806e01124a8c2b9096a137209bc10700a100860108179026d0576016815d03a511b6082805484cb0f2409b846d04c905461ec8150927f0f640a74515820a013a285c3c312e9140e23484f507c513ee017805289e7034c1178389023d0c4e013826502720bfc4a942cb891a075a164c2c906c60b2a007c00f01e1064e056819286230c4c18844ef89ea0f821e2c3c504c90c5e115811e808b0c5c02244ed85c61852273c06d003113961c1811c81db0dc407644af92ba12ba01ec28f0079138e21b8984826b088449f4113821e044a092c125026904ee092813a8273049409c4115821e045208bc10f022d12ae0ef895088cf12ac233445b8956116a227c4ab089d126e277849a89c313bc27644cb89de132a25bc4ef096d11662778458800b139c00244b589f612d2226c4fb0899121628184848933142c24c443b8a1610ea26dc51509b5122e28a848a876f13cc1db435f89ca0d7a26ec4e106bd136e26d835e8937138c1af449989ba0d7a103c49b040d125e24c82068877125c1034005887600124bec129133125e612c897c88a709642294173825a05ca153c25d054d054e094815282a304a40a8414d825205320a7c129029d09ae12c826a84e3096413841ab825e06aa17ec25f05f9052e094814a929f08944a7426d84b209b2134c25904d1250e12c894292ef03bc00c4193811e00620c6c18d0416064a232c465040e13bc24d4953835a03a24a6c0f109ef003c04844df8712254a263c50b098d134e4af823e895f0d9c05982fc84cb094413244ad864a12561af84d30a06137a188c31106cd0d861e2830708190c8e28a8495040d042e085802b00a10c7e18f8361064509be12c826e83870e1c08e41c183860704107415982560562224c977095d111e08089788413111c256404584b2253201ec3dd007a13dc02284e70891074e0838054839f074c10481ce933f232443d81bb10b9267605680e292a7003c039895288eb143c238c4fb08e10f96255847487bb0f741f2499b82de06624ccc3d902a5265e05680e881170164045499592c606ac107499381660d9a4c8c1f3049d127610384ab0939123e281848e931f09641ea8271070e0c5c08f41718316064c0b88088931b07cc124450580b2022227ec50509f9262e0968171003113fe23584f989f213fa223c505088d0c2618489898a1a132628184c8848308dc120426384a2098a09bc125026d039605680e4930326041ce497b846e25ea4c3c22307e610ca4c2c21906de0e344c1c39f130309144bfc4ed09de129a076c10f073a0c1408940e781ce0024076497d806e09aa22bc50308ad114e1e68268887b10f4229497b843209124bcc0ad01e125d64ba83e488a314142284977887a14024bac46909e9250e1ec803904d911a628284688cdf077c337413f827e006225dc3831285037e118893a81b312ec28a84e8819f037c06780188197032c06c801892770e1c49d427b84b609ea0adc12b02b525ce115824c8913145425d4445888a12224b8c5050959133e28a84ce8983117c275444188821302237c50b08dd25be28484ea89af13bc26b443f887e134a4b6c48f0a0612fa236c4af09ce11b24a2c389128925ae242850308c125a624285030a19259e221851092cb07a44a44963825a04bc1074951846a25424b0c9550485257e250845f8a16117a241c50b0905257612e825f06cd256e0d281be92b30be41944957821e0df408949558a1212824a9c121023a08bc0744201833208040eb4951834a075a4a7c37d086125361ea826e89531114254447f888a11fa23dc4fb08f511de28a8476929702b400c45098a1614224a4c2270491251e116818a928b02144a1c2310241250611b8217021e066c1228063094e0454221c44308c924fe0878063022a027e04f844b88be142c225493d871e0e7a49dc0d5023d0e8e0878371042e044a1d0c3a306a20e82123c235048d) (q (ReplayFast.packedGroup 6 0x6aa247c235091d1f5620580c10fa9287e0038090942b02c40d540838712034404149558432077c03b846f92aa0902041c083023910ee10c8432861b02fc186443582de086c21d442f843e10d20dfc3d314ad06ce0f081be830310bc237843b03660602504c1410319123e0ef848e82c705040b14a0183ee0fac0b4447983c2075a1abc229131906660cc847f08f20d5c21d42bd870a0d9c15e8320935b0fb40c6496b847226b2232c26504720694232444d843a02ec2268264896f087423d896b096d279e18f838a93bb067c52149d183ca29a4132495792ce298a4a4c4df14292506094812b02c5247e0a08414922b0a9417082d482ef05dc19145e982c617a40b447fb836a21fa050c0a108c1137e11284de8bd300b44f3416d82da10ea2b6c3ed0591137e22f850912ae06e44a7448f891e12aa25bc0c113b9123e247823e894b103c214447b843a0ddc060811288eb1284508444f81de06aa0a8c03902a1113623084850379112e20783ba841b0df411287fb03b507b6525872c832f08d411f418588ea0612031ca1f041a07b4031819703de024c5278a530ce90c4e18984f483db018c25b81ed0e5908360f58062832f29ac0f3818282cf085412240a188ae03e204ec5e90bda0062033c95d071217b2031c24f032e12dc50f818300c608bc049809d02b6019c1c48a2301420fa40a18167123e0142050c1831499019e033816f046e066410a847908f611bc2528a0908962802033c6910ef21dcc10682e100ce010425c844f0141112e0f186b0832f093c50f874f0eda018c04984730f4628bc26f418394421db40cf819d0e9d055e518818280c7024c4a480630dda12dc4a6406386fa112c0318a1f1442065c0ab8a35128210ac4464157889608ec04ec4b714ed018e25b8a1f14421cfc51d806308c611343488773008202720aac15702aa2742225ca1f049e28f21acc3910912133c16a83590651065e0cb84110ad9065e1278a7114ea29dc0ce8063021e2454225819714b61a9253bca1f01261d3c3428a210eaa0104048800700a21f5a53ac5a10b4a10441dd4a7392aa253a538ca1f096e28f63b6874f06fa067451e879c858b0e141624a6f8446276c23a8a0894db0fac20147fb88ce1fea535c719033a1c2a534c95f0485115622a80fc94cb0ddc5324a6786ee085c532c0bd0225136626c872c94c708940ea480d844a255a3fec28110191fee28984348ff31fec3fe842b0ff1298611680dd0102046a027c029009d297e17e83668897076c225809c94bb122c22e4a5b80821e7252cc00901e1295e0ad816292b30cdc4ac4a5586f20ac42194a5380821cc2528c23503c6090a527c0570fad293643f8a4b83c619d227fc4ff0819292610c843081b7104c06d81ce948f10440a181ce948b0fe40c64a4389a60752513c21703a912de0f884b68db3259c0ed41978432117422f844308ee12840cb44b7812628bc50f8a210db2024c5178235143e288425b856d144e289225bc093145e10441f38429096e040c0e744b782861c2c25b86c0943f024c50f4a418822073a51fc33512b11b6639f87730db20df451ec2e5026928ee39f89150db128e61be8432946f0df41128a37022526664ec89990419247e06e891e896f08e40b7819d096d28de4b3894e946b018c48a8a3393c628c62388462945f28b42654a1f9452287a2b6c5710ada0eea516c0590121287e1168091143e01640c8c22d07ee05140c84a2b87160d9a514c05b0121289e0b784b7896e245250bc95f048908361bc83f3142d082e106820b0395264e4c980f086c30d840124a258b2e166c1dd445988b2129a4ebc37906fa1bea0d4c1a9003112de240845c88e706740b7822306f20fcc0338a0908e612dc4eb49b18a1e12d44eb44df845e26c426f8090944708bc1c4896312ba0eea0e8c0d303a128860cf81a10e7d025e04b882c943f02444b180130775282e50581d0943b024402d8059031d286e0a2818c89b3067c38c445b88b6136250cc05b02e5285e03389d785c2275a504c3f3141128562548242942712a41224a11846a090a507c22f1361283606d831e922b0df448a4a0b841a0642504c067030527f60cc8477093d27ee117811e936b08644fd49a18442268226fc00709bd03861c380e0840f0e341034449878e1122132c21d1369009e0138264878b08844fe41db844a076a03bc37500ed009601283c493b7088c4ed4975846225d24d8c387136124ee115893a927f00e449f497d807225f24fec37b13f9281e1bd84d313f90d261a483a8940b0dec121895f13f9280e1ba80bd044a044a1d3c38105de0e9a500c215034208fa0eac37b03a903860708413063927ce03e89e486bf0e341b8839c840f0ccc4ac41ff854a0dcc1af41db86fa0452090c389024107560328114832f08d40cd816f047e081c0ea819683b3076c0ff81d88407080c26e41fd83fa13721e1c39105f200f64f983268037006c1e1803c862725c4234831293ff02b407f80f0889306ec09c436188920d82285c0ff009d098e1be822508650826274839a8043142c010404384c6082402149fd80d604524fac3f50775268616f836d00d604544d089f493f710dc1b789610865123e24784a293f30dc44da49f784b2097416249f586da275a4f9c2d113e3110426a49ef85ce0e3c1b8891513db13041cf491f8106) (ReplayFast.packedGroup 6 0x57c3fb82750b95057e2bd858302be093a2bdc5830fee0fac2bd458384b2096c2c1889a8b27035418d45838b060a5c412415f8a82057c2c947f79016164c3fb4843912208f4440482584b622b2405c5830a82096c3fb815f101609fc14b88ac9017096c12c88a10516226a3fbc7f70b06096c459825911b11ff61c183a88fef160c12d87f71126096413f88908fef08f412c87f704fe22023fbc25b1105164e006846d0a81160e2c183eb04b2227c2c982811175164e12d88aa8b07096c45582750b050a6600b800d04b2097c2c980e8838f071c14682a105322442390c27f0516201a2c9c319070e038a2a0c2590a82164c146827f0fb51b6614b88108b2715042c9825b04b20a6444d459384b61f722a0c25b04b2227c45582830fc113ee044825b04b213ec016854111362274450828f05161f6c44f8107001a029c028456d809a161a2a0c0890a4b1494140802d1185149612d88b289f7022412d8259114e09f4459446785361ff204ec017001a004c16e82e30139105e3fb83c4878301944d443a188c213241854301871e0e72166c52f00c616ea162c2b1114507fe112845f0a1229540ed4089811217840ff837d0602176416683c109d60e3c1cf82db058a0b7c2ea42cd83fe096c12c889f11560b34275845f0a12164c0ed8263070a2462166c0890bc20df41d082cd07390c0604485e103fe0df4088825905fe0c0444f841709d60e841ce82db0db20e2c4ae441788be14244068307129d0c0612c8301114d02260ff89bf011217541c082ef09f50aae20380b5146d022629281ff044a0444006825900260aa403281d50112119c289894f080e0aac2ec88430602211a155c25904be24e20ffc5dd0e42176417c82ab0662105c2ea856d069a176408785411406119c0ff4721868e0aaa2c9c25904be117c284880d129e02d420383208557177419884170baa15b41be810f0bc20e74275845f0a1220340ed83c5129e098c05a805f0556164c1f6849905f217641a584070a8209942d78a050af915b61c885dc882f105c36c87210ad91b6627d83810adb0e3c2f0441786fa15b416d84170e4217841ce89d70db213ac1c2845f0bb20c1c4064721874a257236cc37d04b2097c1ce89d709d6101c22f880d016a0c1c19085d88adb0df412c84fb070217842b6839c89f7097412c89f7058e0fb402f84ef8db2098a180c301060628da20bc259114d0b1612e825904be0e1418c82c5058e101c1f6805f04190f06284845f04b2253c4068407016a0c1418f85d886c71fcc1b1436186c2213c180885a86c30c1418188a4853b08944b08262804b0f04012836112e20ec427740ad815a040c07842918456046a142c0bd01422992076c4a1094e117c28484e101da253a136c4fb1016205a016c3eb083a09b4016802f07fe09ec139c273050a24a41448932850b0a3414e892084e7209440e8285102d00b620e802d04f609cc4908913052224a2016c26d122e00a4200802d031a105c20f802b039e107418f8a0704f623444738721036a06dc43647218e421c0c0bd891c91cf23d4478827f11cd245e20e84fb122e09ec405c913053224a2136c41d04da202c48d827b1251246e20e826d1016245c14e83ff04f6248248bc27b102d202e4058285051a0ffc40e480b904a0a241ff893289f713ec4128283123513ee13f828d101509b620e826d09f622f446cc27f114d09ce139891b04fa24ca139c273050a245a468c8d111b109b613684fb84f622ca24ac57903be15da136c49507fe107449983e704da0e9c17182750e6d125614283e704da13ec17988b8865f12541974a07883e226248bc91704fe24821d1ca17074524e61bf8318926f02d418f491d927224dc180891c91af2084412842b1045234646b827f11a12816116813d1415275e1be839912de253a2b6c4eb08be14240ed826300be15b2470c21d02251fce3f9829b051e2382224c36f13ad0d261bf83488047008c22449f9843a27e2491c221140d20c610b883091d71c9419c872a91c7088408a45f18be2177419985d881b707c406d45f186720cfc2f8483194d204523fbc96713b11fce471828311d51fc647e828312050f6e208814507b50d060e3834086cb085c4c14341900a0d0440f43638fee1fc414087f2863b0d941b1831c85670acc418480f8252203a48cc2b30ba9243e1108a04838f071c48c82831245203e096818a86830a0440741c7851e0a6c48740dd928609a44bc83d5039d026e04d86a106761e9204dc34106661a8a01cc0390135026611780dd0066046a04bc099012d0586094816080f301e400c414f87a6053a0e2c1c5038d1c463088711033e1c920b0c12b02c126ce11689b2948f0f4413447cb871a0e7204dc22d006600dc5054099813220c404a87de8133026404d87ca812f221404b87d694870f4c0e7470f899e290a30ec62903361872305c19d0ed51826304860a838f250c0e3831e8e0b08bc0d4c9630352083a305c70f0c161c12304c7010c11048603e81208c17067430746098c12182a380c1a1033e1c02521c38d064926161f98223130918260cd860892eb0e1c4ba4a39878a257c0b340cb8696032c08649ad844a117c28481db1472017c4d640278502009a51eca15041d28ee50c8994946b1c8c0ef872c946307bc523431b870e0c6a040c0811447034408d4a2189ee))) (q (q (ReplayFast.packedGroup 6 0x341a68540809b013450041b988be238a0afc2af055a20d2084c89d056622da04ec22102fa0452044c219130101561b8809c805b0a3c4014017846a138a009c0170025009653280bd08a9005e2b68025002e00b41a5815f0abe10dc044402d804a005c21b802d05e6096c27d855f0ad60b8c13a8920805b005c21b802504b6096427d855f0ad6159c2b1827504c2244a012c01704b6079c2b680550be20dbc14c8437037224a401681090832041c081802485330dbc21b85f103720e3c17182750732179c27482a5138906e61c785d50bba0b7c1ac84e90731009612d8259086e244c4988905125e205c435829b0372009212fc4f1095221b212ec275059d06de1b78437149105ae4bf824282a70e3c09ac2df073d04ce24482ce824710841274017802e048c0f9842102be15f2091c24f002f15ec00b834b0ad9005e2e385cb071e005c10384d50b821104085c27505ad03d61b8813481d310640e740138026024204ec39b098227e200bc09d002e03864dd80f0813b0b8c2e0406788260d2c506405581aa0d2c18d400d8b0e003416685bb013a174412d825907d6178402a816b009a04f41b1859b0336169202ac0e100ce02742e8800d0b760fac2a7812300aa283c2b8880d08c2115c0f180e881c302742e8834f0245019e00683eb013a17442dd81ef077216940cd8a25004f04f452b400d813a174410c805504b2097c01383eb00ce03842a781e5047e1284251845f0906115c4068571001a0e1c0748319080e256a074c05504b6096419880fd0fe61782006c1ad00aa0ee400b800d0bea1054074840b10bd019e11b85a4804f04cc0ba81ad013a174402a8017001a0fac07080f505fe042c01380e312ea054c033402784b60964428884f004e215a0a9c231070e047c18a81238fee1782085c09d0ba2048c297819f0b49019e02a825b04b2042c428884f00ce215a085c52f0a9e096c12c82990216178402087dd0fb60a043f140f5835a01541dc8017001a17d420a80e90816216a070c1ad013a174402a83b901c203d42fa84150816040c42d4123835a02742e883b90246013407a85e10bea105420587e6824704cc0d6809d0ba2153c0f281230ae20df40d2844c8247005c0068231024504ce0d6809d0ba20ee412d800d04b2166c0a981b7034214bc1f5816b026621cc438806710e904ce04e85d10b36068429780550772096c00b800d04b204cc0bd8179057a101c106857103ce0fec45788a310b2097445f42bd835a01541dc8017001a097c163840b0bea0c1c071885910520af41fd43078772096c12c81e707f622bc4518067117d0b1e1dc8017001a216c41b88c501c601f41fd41b7835a00341dc815300aa213443781b710fe096444083c904b6220c00b800d07d607dc444825d85020c4c1ee41b7835a02742e883b903ca06dc2a7888d01ea10520f3c25d04b20e24179807d058d048e03d897501d2046a07ac34b01c1027612781f30b0d0156183854f00aa15c405d85bb0b0e0e142e8830700aa15c42a780bb03ce16ea033c2810bc1015607a8067070e17d42f08261060e153c05f85bb045e0b341c48055016a0ee412d8259013a046c44d889d00f60a3c054884707f6202207ac3070a9e02d42d780b504b2097c18d84190641015602a800d060e014407a405581ea0c1c0068055060e153c05a85e102be048c2dd80bb017e15c42fa8387062e17440f2825f04b20e1c19083b90a4a25d42f683fb108e1094211890a8247048c0f385d08247178405a83850ae208bc09185ed141e17d4130811b0bda0ee412c807b07f6211c4514385860e153c05a83b9001a096412f801302221f2c0f784130642073c1c2813d0bda02341fd859b108e01ac0f1883e81eb03d42b883070a9e02ec2dd858709f6096c12c81e70ba207bc1f585e11186210a0f3c1e7049d03d605a85f90a5e0c1c2a785830bea02fc2dd822f024603d408d85ed077201ec42383fb0fc916be2fa80bf0b5d048e1c4807d0245160e05a825f04b20e1c190831b11a203d6183854f016a096412f80f50b0622442fa838706421784211825b04b210943f848918b0e0c1c2a780bf0b7603d412d82590bc207bc1f587f08bf302d404985f90636225a2fcc093060e153c44883070a9e02d412d825904be0e1c19085e10bf2108c02082751021234621187e2912f0c1c2a788918bea02fc166431b84b2097c18d45af93f616ea2b6c01701e114961c489de860f22442b685e10bf2096c12c830704ea226a183c5af11a217841a585f51376174412d8259060e1f9c2118525112e08f41b1489791261f64147889691a304242d748c3915a0a0e14187e28fcf096c12c87e7118622c2448c5af021216bc083889091870a0c45248918bc226ec2e8825b04b20b340ef87d911220a0c449486d84322942423c3f30b3520961c782df130d1f2e2fa80bd0a9d176648a848908b916be0af80e1137617022c9c3f3134103862a0815f0b26038421b85e08b27164c0af85ae8b2715040af825904be178421b84fb0abe164c1b787cb0bb2202e275850900ed038607084fb02be157a070c1f1001a097c07080d31016209420389e9021a13cc26580a3011604f4029482582be0dbc524851109c21f2e2ee85f10f95202e2a0858382be17822bdc15f0b81150600989bf0121057e0af8541137600344c8805482bf) (ReplayFast.packedGroup 6 0xc06164833104ae094c210827b060214c4087839105590c0612b825304aa078c1c887c50959074617581d085d3264c00782a685930d34163c9d512990a8e128825300820a8a08fc3430589002e1c182310976002c08f42c584a2095c1bb80bd0742299a161c2e103a10b060cf8240855b063c26842ab8a1e12d415d425b898e0c2a0fdc383075507461288255144e0dec1e041cb88820b3a01dc23705ce0e3c01d8983027e07ec24084e88393099452e83de831f095412b849882bf063c0af41bf87ba1e320dcc1a512d1064e1a683a8830306040c9866301821aa20c9c0bb017e1bc20c0c6dd0d2a02f43c54139837613fc09c400b80160c82006c00b001901e6005807882ff002c1564071801601c2065c00b019505860058314825b002c189412980160c1a070c00b0601033e00580ce80df002c03740878016064a00cc00b058d005600c800b801600542a080f0801703842bc81d1010e146c005888e810f07440708579025a04a40e58575046e021c2a881610ae606fc0b781670f76128428489d90afe048403e822f089606042bb408781c215e42ba823703a203842bc812906fa021c0e485850ae606fc0b3886f030e12840bf81b883a303842bc8437010e16120e5c12d0252085410b857302c21542005c1a10015072610c812902ea002c021824507da128440789ad046215420dfc5730af2066c2ba41af845e04820afc15f105d06560358a330789063e084815f058906261b789b700ed061e1b78437008500d649f8035063d05ee1f384a482a305441644179842e2602074c2e701d105ae146872082ab0a4c233412f8056142a095c2390401049e09381548153084c2474085879606fa028ca2d13c900ee11b835106a60b5423f84c303f6284a00ec16b0739004603f8a44801700442af8011025a04a4005880f128e08c400e803b0af2072c273403b8252063440782310ab204b44a3807f0b860df424a85cd135a13ac0e4401d8152007409481788017004400583ed025a04a401d8161003a13bc02f8189045a05e4054403b87da0fe40288963046200ea028c12f025a1674028820f0462155201dc237003a085c08783ed025604a4131829d0a0e14440ee84430076203405481af036a0c8c0ca88ca80a3147c03284ee80170fb4008817b00be061c27780850ab2170c03d800b0a7601442904187830e017c1f684ef010a15642e1807b06f2063c29041cb8a5e11e20bdc3ed002204b40948189046208b42ac85a7135a0df413184eb0a22110c132853b07f2170c0bd8521139a17340e4c5bd05d224f20c7c9b1025e04a4219842d043e101c0e885a682f70de410882310866255c2ac408580be0214277855880a315e4028812b0252059420085bd00820bac40e4179842e153a0b0c23104b500462b980e10022163207ac217074503a60ce80f48153169c043801d0b7202a421b82171422129c27085ab0b6a038e19c835e8153077427d403b845a00ea051c42101d1021e2a989cd09c500ee097812903960aac0e4401d89c615042a840118a82002c008803b003a058404381ef002a002c071812910f6223c42e84c11071007601d812b001600540948011012602a4071887b10fa223c42e845502f205ec41c88c7011a0b0416182a91172229c1e4801d01461fa207dc44d089620d201dc03b015307bc23c403b8076139a01fc36f0acd00ee01d84950b72152c0f285970ad606942b685a1046a28443dd818e807715ac1b7803b007e14cc054843b0a2612a407d8503048503ee11b8534815304a41f9844b00fa150a01fc12b025207941f58165007e08d412189b50946115c0548591068a03ea054c3ed0252112c05484028897112c415817b105900ee2b585370b120fac0958129128205940ee803f0b5608d41a289b500760fcc05a85250b6115c653982428adb165c0cd85a08ad7084c10a858889cf04ac005812907d6139a2b3c4a709c204fa0bec56702fe05f44674567907605ec41e40e1802a03822b1c2f30155025e20080968abf04b40978229041d154e0088090892b1254271c01501e112562a0834d092a1ff42a844958a8212544dd8578892b15042bb823b134a125427185808a9f077c23a454183ee11e2297c1f703ea15e2281c1dd08f111d64d6847489f711e42bb44e780a20592271c1a5096d13060bc845488f30fac4a04459843a274222ac5890a6602ec2a9444d889621dc0bc888a889705fc0be886e82c3002c0288160884b0ffc04b43df834a11e21eec0630c950eee39088008773019c4a180da873308dc0cd8a3883ab17640ea410b87220b940854385833609021a7c34d0ff90c6e19d839c81fb0e3418d404384322724122403b81fa1164121401d803a0a5401d804286430164018800c86370dac1ce42f187020bc41d5400d801a252a065c00d019506a600681a8863300343824315801a112a189c00d12ed0c1e00689ce860300344fa40cf801a033a037c00d00dd064e0068192859b00344c542c7801a0eea00cc00d00310af625482b383be28420c7c4350941062e1ef8502827f0b9c49e4079801a063c0c58059027d01c6006807100f10ab6006807509cd0a7e04d87a70f520cdc352429985ce260a12fc36f04be0c02044c36f0111096e03d818883d307a44f4425985ce0e7a0f3c287053e2002009c27505ba2432006c56d0026)) (q (ReplayFast.packedGroup 6 0x142421d83ed1439036e31680d50c42251406140d581a6190410c836f01a9034e4b980c2818b0dbc06240c38c5a034c06d8641018608dc303822506de0e7c27584f1135a12a43098243027a137c31b40db849a034e310860704420dbc31680d30c82035611b819b0186260a069c23902de181c110836f0c0e034c061839e81a7043c27484eb0646117c28481a3034a20344a78637016a101c0f58227039903164ec896f0269030e1718648806b052c0a68034813b0df422e8507013a098a04cc36d0269020e4d2865280eb0d341d6801907fe01d40ee81df0852104431b4075869a0eb4048800704f60ea41c0864f0ffa181c4d2865307fe19241358261038e01d44218105088e106c0f887d50c6d01d6136810511fd01ce0bf8a2280cf0524520402188ba13a428381db14aa0e7a000c021071e00040108371021e094c12a818f097a0b6201ec06701b60f6400c4021807a17dc1c8800106fa043c12b825304aa0cba001c50913b5000601e8001000617cc08f85f7066a177a001c03d000215bc1288255070e000c18b85cf004214b44ba811d0a4a166402f85eb00ea0fcc15d84b907ca278c2d14021807a00042b780210a9a27940498a2c8043000401e8021023d000e01e80010bee00f4000856f01aa1534001811e804317dc001c33d0bbd000608f80010ad20ce42ae4001823e000400182a30a91000e1a2833b0bb50006010811f0106283c069809900e60aa4079836f0002254c0f481cf0b8a077410c84371422129c2708152800306b41da8251000600041d7884f114a031421e85010819026608f80210106132c02f8a0f045e01cc1548251080e02643de80c3036e25942e240c386de094412b82550a0e143c26d84b5072a0ada041c0730552020c20380c3134e171421b827081870dbc128825501be24ec4f2805f0186143c25a82bb056e0fcc1768306818706dc4ed858e810701cc19880c301be24ec06a89e5063e017c4be808306de10dc15583f3133e162a061c2a904a216cc4d385c5086e229c4a98979133d008608f82ff004204ca04cc033131d008608f833f06de10dc01080b501a616b41288257081601dc4c4830e8043047c039843704320cfc17f82a901e60dbc12880030002095c1d982550276141c286850f0a26132425a84a905a60c3c04c80c304e21f04452830509b6254c1ca8879056e06d4010824684e309c41ea826884e30944453409984a20ecc1d7845109ea0f8418288a707aa09c404c8414860b0944452845311810b4e19f836f04a2095c12a840b060a1ee426d8395056e017c26585ac82770bfc154800107660ebc4ec843100ee101c182836112a6212c09d846909ea0f84229885680e701cc16985ef0672175a169c33f0666176a099c9a7026501ce49d80730107172419c85be80e710dc17f807305a627cc29583390a4501ce04989e501be0c240418072861309440458033114d0c1e06f89e500da1472169c5e3058a149a151c3390a7d04ce2e483330b89048611889c0823f0b4c08f812112e61722090c03d060e17dc12b825304aa0dbc21b812104f60e3c16f87c90545048621b836f0bca14ac09981210bdd0c1e18384370b3e00ee0cf803a860f00f42fb430193b2066c23742d3823e15a2155c25104aa0aac21d42c580da279203ac03d06de0de42f5406d80ea01b409642c385be0e6a12dc5250106031e0638249811e00520e8c08313ca01ce039812c8387023c067c0cf0385047e12b825304aa0e4419284d508820b6201ec11f03a200f42b4825b0842092212dc1d10ffa15a20e8c11f058a0bfc01e85db03a20cc416183a912ca270c1c085b7045217940d8859483a300f416982c506ee094412b825b03a10b4e08f82c5017a03042a489650b6d07460e884bd04a60954169403d823e0b1401e8301066e26ec29f403d858a074419a803c86030744162825304aa0f0a164c16f08fd074616283750592176c16d83ad06620eac1c1855d021e0742164c2db07560e0c1c082c905b60eb419881d105ba1792164c10f05ba158208fc11f059214f416285c90b7e0cd4129830104f60d343e34301858a0dd408f85c90b7e0cd40e842c9823e1724164855b021e0b141bb80bd04a216fc19a82570616131412a839109b50b2616482c5023e17242df833504a2095c1298375061613142678391064d0b261c182c5023e02d405f89fb0b510b1608f82c50b8a0d1c162811f13461712162c9a5058900f612b825304aa0e4401e42c59376175c16182ad0aca0df408785ef03a30e440e842ad84561ff4210824a8547072c26e41d184ae094c1564133811e033c292411f8266273409989d505460bc40e885d30ac2269408f85e2854704cc0e882f10a8904860908301045e16da099c1d105460cc424385d30a4e0d341a385450bca178c1628561026607ea151c2a3074e07442e985450bca064c1bf85e3066a0b22151c1d1074e17940e883a70a4e174c1d6813385b60e441298255067a0a8c09984b08593094c13d88aa85870b0c1a1833d0bdd0b0e2a383350a91074618382c90ffa09ec4df830904ae094c12a82c303a214a428c8373066a0e4408784ac83a3094c0e885650aae0cd40cf88e88587148c161855c861314ac2ed81d10ad10c1e16489a28603094412b807708160c22164c34d05920cc41a38379060217bc2a482c50ad1) (ReplayFast.packedGroup 6 0x97a09cc9af003f253400f8255013625cc09c838d067609b40f18235035509b63c1836f0e921d9c0d28239028a087c0b784f10f86127209cc7910f421d643bb819b0151007e1b7809b05460e3419d814509d213ac27884cf08be12a400f886d04d9007e1268991117a023c52c80ad12b20ca40a58419011a217417d887b119220e400f83c702710a8e04d86f90f2202ec42e8a59010d02f605e86df017e1bda05ec0bb017a1e3a0dbc1b708b909b613686e685070d143d6409b813210dc04d427986b213a20dbc4cf12b1028605d80a081372534125836d001e296415382830072264c0b98249070e0c64058809b041e08440db838d04a209e20dbc76b0e9a1e1c3d2823902de06da141c24b06da095c141838d06760b0c27484eb099e117c19682750e8e0f1437242838dd6164c3a642578062069c12b838d06760a0c1cd42578dd61e1c12b879a84970a8c4a64157844a0fcc0b78156845308a412542a392e601561c9824d135e093c047814114b2021c4c9841b011a0e2c4c880190842107c0a5831f07a2100c16d80fb071e1adc38487030676015214dc40b06190336118807b019909e627482c2828b0e3418d4039846201ec14d4031803210441fb83e707b600e40a28031010e26ca13bc0931299001613c82770009094e129839c85372964043811a84ab01ec118897514b20952141c4eb08be13a4267848b06760e34196828304ea1e02141c9f907be08e436740cd94c2046c066824884e30e3c062416793b21cf204ec49f013a059a136c2650f05020e0f0808281330e3c129809884c701d404c414d85da0532010c22506da00820abc3c500d6055a106c22307e60f14035845d08c6083419184711355095e1a2838f00a90126024816484ab265c08d425389d2094624481b0848f0fdc50d41b5871e0262039c2e703690026004807283630b7c0d841a3843a068a07ec33301f908b610b857081db0894076420b86e20e6a0d5c36f0355076e0f1820a834f0b7c17187968003069c000400583b6098c034806107de0fc40024187846e066c1f98186845719dc20b865c844f08dc0cd816684430404366420b842e28420f5c0bd0f0907a610a8384839b086418041b7881607840d280bf06b506d616f863c8357086400e40ff835603fa0d9ca1f0a0906c61c789bc82c70fa40b141a3834a02ec0d9419187d607dc0b1418f88220f9c2144171871e0a9416f82d0827f0dc403a813e82bf0b8c319415382a6057c140828282bf22b414d87dc82a7226c450828f0fb5051e0ef860c82830174153413b828a082c0c8402d90360554016890c823f051c0c6410184260aca07fc2cd041d02ce1c782df0311020e05f80f880f302cc17e407589e2016e10982bc804f01d44a6800b004e26ec04180fe804f25344dd800b00ea253402d807903ee0d341f5842902c2009a03cc72b033e1c5a013c1f707d6009c214891f14ad016e0a48075129a002c02d808300f203fe39e819f0e9901e609d819f0dae1dfc38b843700f1025e00c81f707d6056c0b1407986de04fc27589ad0282006202dc94d00ea002c0418079033e1cf402d871680f3002c03a8083129a1d34395805b846228b404880ef0236056c02d8079020203fc04b8168813f17a4214407580ea253408f800b0122001c2438349069a00641d6826b07ce0b6c440809f110e222403282970f59047e03a894d00160d3c36b834d074e1be408f8091069200641d68a2d000e016c37e83fd03221bcc135818d0dc209841eb840b11c904ce133831e80eb04cc03a800b00c602a43ca413380ea002c11a8132810308c40404133886e086401f8244800b0014099414d86de0e7c4b789d880eb01d40a4c9bb129901d603a894d00161ea43b5838f05ce04ec3a6822301d205bc37584f30f0e08e40d2847f027b0d7424b413b8032056c09d81f70e5504ee1f381630e5501d64a689bb0f421ea4005876b08e61d3409d80750dd504ee176812680eb08c404880ef00ea016c4ca413587f229b2093c065013d00060008126826700041db40058002001208fc4730d9104260af8108823b0dd4205842e813f027c0ed40e186fa099206ac23907bd030e21b803a81070684305407594c2132c02c812c8017020c0618641001601d416340838106035431b40838186190400581df034a181c25b808281ab03540188018804f0fac0134031845a0f9c208814507ee06344d983db080600c415f817081ab188430380c30c82002c316819b046a006403a83e70bf6078c491864f05de034e07084028187002c06182ad0c0d030e06183570c25030e310800b090e26944d7864f0ca606c431b400b8cae002c21b86410186093431040c38cae002c21b864101a6181c112810f06de0064316823902de030c31b81a506461174132847b0bf6194c0fa834b02f5030e11380c281a708ac061c98d0c25002e06986410186002c08e86068017002c06140d3818625cc303824d01a5030e061838f0cad030e061865701aa181c005c9730c82002c3108383090e0eac316864f07fa066c1f988f681ab030c32b80d50c82047608e862106fa01d42fd862d046e116431b8225003205140f18474823b18b406fc237033605bc4fe897a81b70d1c1d340d5849a030c32b80d38c42105c243864e8187034c320836f018618b406a86210462036c327813509d6)))) (q (q (ReplayFast.packedGroup 6 0x40600f80fd043a043c06281010eba1dec3d281a5047202760ef809c820303f4062808f025a011c080811780e2045a080c01f00e204041c6817104c61d5a0b8c237071a0dc40cd839906ca0b8c3d541018e76072c3ba40fd818a1b1c0e786d5003e05ac03886f6818b023c0968047003e0e4c062847b08be128427580fd020201c40da8184818b0dac047812d008e0e3c03881710d92031437c41cf93761ba20e5c23503be243a0e3c80b01f906a61c681790c79045e0ce83930196007c087874b0ed205bc11c8116833b0e4c065879e830b032c3d04171871e05c40bc839301961b9a0b8c17102f30ccc1294171803e1b4c0a286c482d7077c0e6415f937618fa0a8c2e7031105160cd895482870a9c5154005800a05c209dc74b06661d3209cc4370d45022604486ae824328640d4411b86e20db433240ed8682092c0e3816b0db103a60d6801e81a7108c0e7409987260b9c27686108113199c20b868280ff06744cd407383561a8a008c07f0021007e00f8099011201cc00a80d280e7007c04c808900e6034e4dd876280e726bc09d8072811302644a68089135e25cc127868701a60152044c94d0132007c3b180890d11032e077897303ea032c0a0838b14bd026607680e90132007c03889bb0f0e1e0c1c681b10f0212fc19c827504a903b607480ed013225cc12680f500aa197c33c85930d2d03d612780d385e6107c06940ed803e0264076813501d103b6349809b0f0501f6179807c81d3026400f80e9129a093400c815b03221c6a057c081046203bc51682cd023602bc10740e981d2253404c801f137618c2074c94d0132007c074894d134e253404c801f0e82030c239878281d326ec3a080e90db5026604c8015013204ec04c8965003e0264039c1f100320f9c208818f04f6040c0838a31039e182449f80728133007c4a689af0112006412b86708113051409a805480e70d8c392403186660ce43cc401f8062007c044807302b601343864073803e00c434380ed00e501f603e8525010e00ac055401f8062022400f815b086e0262063c233050902660388099009a1c7a038c08f025a011c07780710ac5019e0908081018d007e018808901da10dc00f86970d320e3416f82a501ea019c32f40f5846e00e433c819b0591019e1c680210912065434a403180ce022407680150062051402a865c8063044402a868d086e105c018867681db04d40444067811210dc0338031819a00c2033c0ed002b023c00a812d003207c403340ed826a04e41c782370032051412b81cb0cb2086412284a101ea02d409c836f1302260c19882db028607fc07686ac8287006412b827b08220c7452c83e702860c4405183d30805050e0c781dd0486129c270846d073e09cc16f86a6826b0bcc00c83e707ea100a036c06d0995042e1b7813513020854300408b943e022a061c0ef07120744048805d14bd02264a680c30112042c39c801902b60644386410b8186253404486250342009c1738016811304ec21b8089007a009c31580fd06660be431384e904ea1c3a044c1f10032009c1f3818f071a0cc408582350111042e0a18700818725340858151018600640ad81910c1905464a6810b027707c400c8411145a04ea085c23701860864085861906de10dc0cd838f02be260a085c437129a07c411b823b00320f9c013818f071a0cc404481430c11036606c810a826b0dc40bc407f85e604d2008c2f300fe0fe40a88010822f0df410d806b030a276428385110646110c08b4177834a08e421a82ca813b0df404e829d02ee20c20c2c3f300d606144ec4285943228f2141c3cf07f509e652c899c84db26e425542658df60b7437a425f83361c6206bc337050903264b681d6802b032406b801484bb1d3c03586ec84ab10fc196420d854a08342834241848204ae24f8477091604aa106c39113c106561c882a505ba0972094c181101902360468195129a048c4df408d929a065404682f5021304a4072c0e508050236046894c81e30a94170839108fd02360ca82f513aa274c4df837f011e0cc4046869f0cfe1a3435786ad046e066c1c880b185f2266c19484d708f9023650c8019084210640788a59015a02c4135808d041e042452182328397066c3354195832a072c1ab8674839706540e589af0d35072e342869102de065435889730cd2043c11c820c832b1a943588691032a1a140e5869b00c617f40a2803083970a9435a839100320fdc1f3840305b61aac2558275039612420cac19b07e6065433484730bfa0514054869a84970d040e383ba8183198435080c10d25028647f8841055e2422041c38305d101ce12580550356026c132808304da05141b7833b086e01ca041c1ab0136099402a8083014205ce1c382e880e70e34039825e81070cec103845b010503961f38018814310dc3cf405580aa06ac04d80a1086e1b9a050c1ab086e026c0d5805506e2099419d80a104da05cc12a8a5901c9095e1f381c183de050e0a18a5682e7026c0d5805506e2099419d80a104da006412b800f02e60a9c12a81c10622063a136c4370f05099621b87a080ab01544a6425f84f20e6a050c1e1014209920d5c94d0273007c09c81458072003c52c8a19063104e60d5836f0272051427884a909d6117c00f809b10da1b9c40680b504ab00645188726835704e404d87a10506) (q (ReplayFast.packedGroup 6 0x188c0cd862e802300143ce864b033e1dca001c027069e00140018011013618bc00dc00500c500465178003000a18e4061801b0f2611cc3a24003869e001400189a70eda06b4317801b0e7e00443be89e503a2022a008c0050342102c1ba80c30ef229bc4ed82050419000e0028003002206b406180ef145a05044f282fd00360d9c1b4801d0f6e11cc3af401d846e0be400e826d00fd0076002819f046e1d6c255839101e20a9424982050935000e0088237000a06b40618651145a06940ef89e5003619540eb86230816000c2464011800a269c0d68643000a269c06187a308e6006c3a740098ffa0244081805909c9001600f8011000a01cc4a64005800a004400480cb0032056c10f819100a200ec09f8011004e071c1b7838d035a08d40a380b310620074121822d136a0e7c07182b106621284203845f11c202d432281330c8d00ee0088027038e06b42ff803b069605ec0ee803f0582088201dc01100761b52028c019002200240ad8191000a01c40658027071a0dbc35d81c700ea0144394834b081e045c22f88e1016a0c7c133872680eb004403880cb001200640ad81910c1d0016008807500fa001203ac94d035a0044057800880e3004403a894d0022093400440118022007a00dc231010203bc07f4011803600440a4401b803600444a64055827a066200dc01b02b607dc1f58055020e05a202ac01902c60fac0d6809e80370044013838d003610dc04c86bb0c1e23ac39280d90415006e0088027035a006c1cb833314520244516844f000e279410782310c12052c44283fd01f61c1a018c213032d006e00880f3035a006413d83e71452024451680ef089e001c02e89e505fa083c1b38231023218240a5886f109a1fec28a842111e61fd4474801b1199005e0a083668023004407a8017002225cc02a8011072626bc4b9824d017226440624017937600460188017027210dc03880e90f42004403e80888063005c0ad804d086e1caa00bc0e90062093400b4031802e264400b89bb006202fc1798055018b0ff40528a59029603ec33540bf8726005c01880b99376006407a824f028209e420d80e50842264c1e889e6813b03040f58021817602fc3744017886e00c4074801700410226119801105090086018808900420dc402a869f013a1a72010c6610042015204ec2df071a0ce4104848903290226018801f00de01de0d680c6806301f403b897302e610dc0184077886e25cc1628031834e0e3401884d5088206c416b82750f2d00c6018838d065a081c13a879880e701cc03ac0f5000901ce002807d000a0086074801785e604240634005800a25cc00280cb003e03a4126824f14b209e420d899f1322052a002c01f000a032c0b980d0800b032c04e8077003e0014044838d00e602e411b802100ea043c1cf82df002e19fa05cc22b0d1901ce34f867b082e1982010c665030e196a002c0cb0042001416d8108800b01dc1c7821f013a0e7c06484e909d6122422f8509022602e4062853900e6253c20480050d3d008603b838f0d1a1974128802081a3032c03b803901a21a0c34786a3028a1aca068c0cb007201dc06880fd0d5a1a7c0a2867e81fb032c03b838f07260b7c07e829f066605ac34040fd8312261c34040d180ee1a341388676819301dc33280770cc208dc0d881df034a0322065c06f0011031611b80b3843a13ac4a484f080df006404783f701de04b4037811e81070d3c041403980ce00e2055c3750535027602a811a8137007c3b2407781e606aa038c2a901350156079805480a30bb44f68a62802f085c04e40098012005c1a581f5008d005e00b800900a2005c074823309ee28ea023c17b0031005e047812d008e002416280e9072601c406580c6801302ac0628009018601dc013838d12e6005c06880b3043e077c0e6861f033e0902068c13b0c55005e32682e7002d02ce31f810b0299005e32687570f3e068400b40ab801201dc06280c301d20402004c077018a030c077824902fe007c068829100121e9407e875c80130314077824901a205fc1488047003e01dc055800902a20cc419c810d03ee02cc3cc41518012031403b801f01de0924068817f052202ac0ad804d01660536412874a8167077c0e68706801303140618077003e03bc1248009042202ac023808f0eae057c0ce40ab818a03bc12480d1008e030c03b873b0eea2094198810d03ee1c5203bc077004e02ac199838d02a2007a055c0c500ee009c4b980c306660e3400f836b035202ac0bc861d12a902ae30b88250c5101de06280c3003e25cc055814d01de09240688047071e01dc28984a902ce043419880b303120b8c3d6416783ba07dc39581e90e11057e0ef819b048105361b587770ed61cf40ef81b902ce0a9416f83f301660c0c15a40ab818a03bc124804702fe007c199838d03120b6c05540c384b6030a09dc73b029a1dd2085c9990275040631a874313321e3a07ec77b02d61ed2062c0c501fa0e3401340fd818a03f400f810102be042c3a586c703ea0dc444c84df022f13ac12c410b818a03f4080815f13de03f40e78101803e084c07e80c5004e0e34080861f0d8e1cec1b88237033e0a62080c10113de1b5401f822682030e3431582370336042c19c864681fb007c06281c7004d02760d2809c818b031407e81010476023c0968047022d) (ReplayFast.packedGroup 6 0x25e412780930122016400c80070c120ffc1fe83db01d50166049809102b601642128168812b1f8404a8832803b26ec049801d012e0552095c1f502531ca4093c19f0e29048e02080e4823f03a408381570101035e03583f30571005e03c80168023004445688bb01ae2282008c11f01ce004444d411f9156036c44f4011852e004208ec2eb00210466149801082070cf400840fb866a004207ac28f002103b6146801081cf0a2c00840e1850e004206dc2810021035e13f801081ab09f400840cd85420042060c0e701d1008601080c08187024c00140b18cde19c2018c141006102b60a580ca81570d0c008404180820042054c2e50021026617c809881170684393408784ea0042010c0f3004101fe0f180cc80eb018c072407382a60042016c02d002101c6076801080cf006c005405584c2004201fc32d06aa0caa005c00b00062532008c011007e1e6c008803f0206019c02a822500e618ec03a89cd06fe1a743cc839100e101ce039806700aa08940a34075802200fc08189d30c7501ce0398011007e1e5c0818381032501ce008803f0f2e1a74008803f0722019c02a8225020601c406d879880e306dc532403f935e01c401f89bb00ce015403980b1068e01d44f589af00ce01540388a630f120bbc01f4075935e00fc4df863280e701cc038806701c20152039c9af13761a544dd806700aa01c423d86a9011a036c01f407180e226bc4c8871c80e301c401f8461090a01d44d2807280eb00fc4dd806700aa102c08e81a307da023433982ef14d901ce01f84870f5501c60338055034a26ec154808d03c212dc4dd82a9011a00fc22e848b134a03543b7400993aa0022033c06700122754033c011020600fe4c8808a802300fc008823500ce015410b807100e602340f18075068e009c05686470ede27743d5407580e200fc0338073011a078c02a8217046a08ec00c8075031e07bc388823f0942117c3088a270e5d01d6038803f00ce01cc046802700aa085c11a807500fe051c3c4407f807e01c40338073011a015411a837d039101d6322863306f20722039c055047601cc00c815b1452113c107823303221c443088011069a0eb405482db024e1e22039c011069a07c40c7801880e3121c00840678022121c0418010807f00444d28067002208d44e689d500aa086401f82f1011900fe0f1803f047e04ac3b740678022273403389d513d6015410c80710d161dbc056877080e300444ea821900aa019c4f589cd0336042433e8751015a1d4a033c2f50021014e0fc87d88093287c0294011847601240a28011015101260248015009201d411d811900760b1412d8067025a01fc038837505f2102c1c883f301321efc14187c08093046403980fb0432078c00c815b07ce030c03a81a501aa123424184c7015604b40b0808b010a108406b804902ca029c0a6808681af04c41ec8937037902160ad808502d2029c20140c380320f9c0e0808a8013002416340ad83c6035a031c01f03ca036202ac0c300aa198c03186dd043e1bcc4d286f1030206940f080ab08161112031c063135e1b92031c0630c06015433182190da2067c11b81e3047e127c23b848b0401015602a80c280c7030c17a823b02b626fc0918019015a1af40b18a31018d01563688349090e1bcc37882390dde0e4417c8373054a0d344df80f50c06018c25e844108e6126410181fd0d86081402a824d033e1b9207ac9bf074e180c48a86ee816304440944099854a13344ed400b801625340ad801903220262005c94d027608e40058391003203d40a881f1007a25940c7811f003a0cc40584151850a0544119411d88f6259c08e414787220752090c147020d03360628107082e03a2007c22f129a033452c800f0241059e10c822301d102ee510820e813b02ec0804021813a008436d4155827a0262018c099003e02bc06c80b3027a11ec4af8030824710841d6402d824600b40aa81e682bf078c3934123805a048c14a827d1021048e40382891221046e0528848817702ec0918071067a046a043c087063d048e05d8331137e269405d8027066e0cf43a840e785ea186a05dc0bb024601da05dc013017606b4079885501ce26940d680c701932644065401382be03244d2801282bf03241a486c70d920d340c983ad07020b6c36282a507220b5425f86c3087e28fa009c6c70192121c36286c304c21b2413d894d14b20bd4135801282a3264404c414d879a0f442014005800a09920a5c00504bd0236002808c828f001412e4145800a06fa0a0c005146904fe00281ec827b001426c413b800a18ba09cc0050e7d04ce0028438825b00143d8411f800a195208dc0050ec1046600287b2822f001437f410b800a1ea2083c0050f45040e002879c820300143a240ff800a1e4a07ec0050cd103ee00286aa81eb001431140f1800a1d6a074c0050e9d0396002867481c7001439b40d9800a1c8a068c0050e31032e002870a8193001436540c5800a1bb2061c0050de902fe00286fa8173001437140b3800a1cd2057c0050d81027e00287328133001430a408b800a1cc2044c0050ef10206002876c80ff00143d74075800a1e32039c0050ee501c6002875480c7018c30182dd0c09018e17082e50ddd01461fb8a08807f085c2698a66807701bc063401d803a00140c1401f800a1cb200ec0050c86))) (q (q (ReplayFast.packedGroup 6 0x354440401f803e035408c8902803f23f407088f88037021c00d401d808a043200dc8af116610ac4584005890e001200cc9a50009005e2728004802b0bbc0024013875a0012006c3a50009002e1a6800480130d1c002c00d0016002400a8a0f000a08944d78001082600f40848019026a09ec1f3814d0382100c016813f007e053c08f8235047e128422f880d016a028c18f4009801a002c00483eb0002006413d8085029a1084008400980120034005800102110026004800d0016005c01d8012802f26ec009c0d9001200141be8225021e032c06880e502de1192006c00d137609da006c00d0026007a006c2350036004c049800d003a050410c823f0942117c0048019000a25342078a27101a0d2c05a831f04ce027a009c277001a0d2c0fb804680030bd40128005021e0bcc224802b0026059c00082db001a0bfc00b80e9020e0484099808102160a941f980590a2e05bc1c88019130a254425984fd12d60ef4202840c802f005c00980250056031a00bc2f3006202340f182f5004a00140098235001a112401581670826005c089846108be115c250823f015a07bc1f58429066203e200bc2f505e600940028013046a00ac2248167016a005c08a845f094208fc0568a310031005e17a800d08260bcc018808d04f6017c053801907fe0ff400b80bf00a61fe421080f701ea23ca018c02500260bd4018800c804b0bd400680a50385004e4dd89af05e6023413d897305ea0034000802b014e093c04e899108360ffc1fe80a5084200d403b842b02f9000600982f5005600e402080010202069404980c103be04e411b8167014a023c50a80cf03ae0014119848d021e05b4107400180260bd401582f30072010404980c1027208dc0788379141e00141dc808d00fe076c14e8831093e12841f783f100d20184245845f101a02dc0ec800103ad004e17a804100720bcc16d8013020e0a941bc83f313b2143c25a80590572017c0e1401385ea08d401c82f30056037c044801306f20fcc4ec80050086144c507805b0049010617a802b01920bd402083f312e6022c03583fd023501064b982f50116043c179802b01e202244d780ff049e07740bb403985ea0032015c0a7005500c601e803a80570ffc179827b07fa02940c6894300e5003e13d8070801b00544a6800f002a002c03380c3000a02445148a2d00f201740288367001a0e2a00ac00f02b600ac0248015009a002401d402b811e01e401580f3001201f413d801907d6021452c8421012900ae09a8142804b026c0cd8100802f070412380ac801f052409a89730716005a006c09307f200344dd8229031a09bc13d841f06ae108402b8070801b044404980670096024c01840098012003400781af00cd003e006800912e6003c03a89450055003e12d80c300150036243800980120d3c00480b900720024061800b058a01b43dd80d9013e02cc06580e307220dcc20580988013003c0468009001a0104049804f12e600743eb400d92e6002400e8025011900260468009001900960318024801b25cc0fc809710fd0026006800900150036006807b018a00e605680ba801b020c4b9800d0016007417b80a9110900360468973001a00e4031802b817602b4012400d89ca023c006802b1395031605281fa817f23743f780f511bd013e097804f09c902ee4b9801e817300e400140b187d60152057c42701a501de03b80af01ce03d441040af902603344924077904e24d4076892a80df229c45c80d51165015602a806f11420354456406f8232038444d403f815a007a009c417027100160578077002604d4037811701fa0e440438103007e02fc1528087000a0b3a057c0770026056c4a68019032202ba03bc17500320f9c03b80b9038202ba03bc0770117022c12740ab920e23ec06d8900811707cc057405986f2031415280d680ab22a444e80db116900fe4f8803e80a723bc476842b11e1014611980ba8093023409a894c804b07e443f401d803a0474024401d8116007402a808d00820144393805304321afc05580248093007402c804900aa023402087de80a7014c093408b827a01240fd4053803a024c02980eb00ce07e2029c059003a0154046804100a2014c1a38059003a0154046804100a2024c04580ef0ffd022e20981ad068e0bfc02a8093038a009c024801d00aa023402080590206206408e808b01f5012602c801d00aa03740248347016103ee41187ed078e0494235846909f213d420683b107c6107c40f4049803a03ac0fc8055011a010402c80fb0252048c0cf84210e26012452382690822235a091c055012604a407d82db004e1c9c1528087078503ee00e8055011a024c077c103004d03ae028801d00aa023402080590fb1037602a809305ed01560288059003a024c243812300ce014a028c051090e007402c8055016302340208093004e040c3f04055803a02340af804101d602c402881dd00b20d1c06e872900aa1f6a024c0ab009103ae00e819f0cda08f402c80410fd102c6058809783c602c40f0871a80b3024c00e805680a3007409f404980aa201200ec01d069a0122025c0510031012602c8049009600741d383eb04f600441a4826a812b09ac00840498126012402cc059003a030c049834d074e07dc1a4812b004e03ec0d9809480b30074061834d021a0eb41a480ef074e) (ReplayFast.packedGroup 3 0x162108005002a1074015400584f600140058001004e001c03984230802006a003c001026e001c153800d001212ba005c00b000a00b400b80b100ad005e01689ff005a002c0468005049e0024012801f02ba00a40578017006a008405e88930142210c06a8894806b219443080d510c500960168025110a0014127800b00120154429815d005201bc0578017006900960168005049e002c0048055004a0574014806f015e005c11e802110a20354427402980520fac0e9402d800a10740164035847a0082018c7d10fa6039c3e7402b80560016004800b14b20014135402b84f6015200fc01f0155009600088851106)) (q (ReplayFast.packedGroup 2 0x7403840038012003c00480070002009c001801504f6106c005801904d5002e4a181f703e200cc01b8159010e003400580cd124e234c43388db077e062c011400b8fd600c43e6800b1029003643488d5108a24b4005c1bb0e3e183403286b88013041400380150852002401789c6801309ec00840078026) (ReplayFast.packedGroup 0 0x1c00180011299000e002800707fe0024001842904f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15326 : (runProg 6 (evenMask 217) (s15326,get4 s15326 0) p15326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h39 h62 h63 h79 h80 h88 h91 h100 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u117 := (R u127 (R u120 (R u119 Z2815 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2822 119) 120) 127)
  have u59 := (R u123 Z2999 123)
  have u121 := (R u127 (R u124 (R u123 Z3026 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3031 123) 124) 127)
  have good : Claims4 f s15326 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z6839,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u29 Z1477 29),(R u120 Z2878 120),Z4753⟩,⟨⟨Z290,(R (R (R Z7424 u16 16) u80 80) u88 88),Z290,Z290⟩,Z1821,Z3563,Z4959⟩,⟨⟨(R u75 Z594 75),Z7697,(R u75 Z594 75),(R u75 Z594 75)⟩,Z2150,Z3848,(R (R Z5313 u20 20) u87 87)⟩,⟨Z1117,(R u109 Z2357 109),(R Z4286 u20 20),(R Z5598 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6864,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1508 29),(R u124 (R u123 Z3088 123) 124),(R Z4807 u107 107)⟩,⟨⟨(R Z379 u16 16),(R (R Z7447 u16 16) u80 80),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1838,Z3615,Z5005⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z7775 u128 128),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z2187,Z4006,(R Z5345 u20 20)⟩,⟨Z1215,(R Z2460 u16 16),(R Z4402 u87 87),(R Z5719 u107 107)⟩⟩,⟨⟨⟨Z159,(R Z6991 u128 128),Z159,Z159⟩,Z1628,Z3335,(R Z4853 u107 107)⟩,⟨⟨Z478,(R (R Z7476 u16 16) u80 80),Z478,Z478⟩,Z1966,Z3684,(R Z5083 u20 20)⟩,⟨Z922,Z2255,(R Z4084 u100 100),Z5432⟩,⟨Z1336,(R u49 Z2525 49),(R Z4516 u100 100),(R (R Z6337 u16 16) u80 80)⟩⟩,⟨⟨⟨Z256,Z7238,Z256,Z256⟩,Z1723,Z3454,Z4910⟩,⟨⟨Z504,(R Z7643 u88 88),Z504,Z504⟩,(R u39 Z2034 39),Z3738,(R Z5121 u107 107)⟩,⟨(R Z1036 u88 88),(R u109 Z2314 109),Z4155,(R Z5494 u107 107)⟩,⟨(R u27 Z1416 27),(R (R Z2649 u56 56) u60 60),(R Z4572 u100 100),(R (R Z6786 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6843,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1485 93),(R u62 Z2953 62),(R Z4784 u20 20)⟩,⟨⟨Z295,(R (R (R Z7428 u16 16) u80 80) u88 88),Z295,Z295⟩,Z1825,Z3570,(R Z4968 u87 87)⟩,⟨⟨(R u75 Z601 75),(R Z7711 u128 128),(R u75 Z601 75),(R u75 Z601 75)⟩,Z2157,Z3874,(R (R Z5321 u20 20) u107 107)⟩,⟨(R Z1142 u88 88),(R u109 Z2364 109),Z4318,(R Z5608 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6902 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1528 93),(R (R u124 Z3104 124) u128 128),(R Z4817 u87 87)⟩,⟨⟨Z392,(R (R Z7453 u16 16) u80 80),Z392,Z392⟩,Z1924,Z3619,(R Z5014 u100 100)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7781 u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z2212 u11 11) u59 59),Z4023,(R Z5366 u20 20)⟩,⟨(R u93 Z1286 93),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4427,(R Z5738 u107 107)⟩⟩,⟨⟨⟨Z179,(R Z7030 u128 128),Z179,Z179⟩,(R (R (R Z1653 u80 80) u88 88) u95 95),Z3357,(R (R Z4862 u100 100) u107 107)⟩,⟨⟨Z488,(R (R (R Z7487 u16 16) u80 80) u128 128),Z488,Z488⟩,Z1973,Z3710,(R Z5096 u107 107)⟩,⟨Z929,Z2281,(R Z4099 u107 107),Z5455⟩,⟨Z1354,(R u49 Z2532 49),(R Z4531 u107 107),(R Z6597 u128 128)⟩⟩,⟨⟨⟨Z265,Z7259,Z265,Z265⟩,(R Z1759 u100 100),Z3489,Z4916⟩,⟨⟨Z509,(R Z7653 u88 88),Z509,Z509⟩,Z2041,Z3758,Z5141⟩,⟨(R Z1040 u88 88),Z2329,(R Z4167 u107 107),(R Z5535 u87 87)⟩,⟨Z1451,(R u120 Z2667 120),Z4602,(R (R (R Z6792 u16 16) u80 80) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6850,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1500,(R u124 Z2987 124),(R (R Z4789 u20 20) u100 100)⟩,⟨⟨(R (R (R u71 (R Z349 u67 67) 71) u87 87) u103 103),(R (R Z7434 u16 16) u80 80),(R (R (R u71 (R Z349 u67 67) 71) u87 87) u103 103),(R (R (R u71 (R Z349 u67 67) 71) u87 87) u103 103)⟩,Z1829,Z3577,(R Z4974 u87 87)⟩,⟨⟨Z671,Z7735,Z671,Z671⟩,Z2166,Z3878,(R (R (R Z5330 u20 20) u87 87) u100 100)⟩,⟨Z1146,(R u45 (R u39 Z2393 39) 45),(R Z4330 u100 100),(R Z5619 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6938 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1534 93),(R u62 (R Z3181 u61 61) 62),Z4827⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R (R Z7458 u16 16) u80 80),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1940,Z3652,Z5024⟩,⟨⟨Z883,(R Z7795 u128 128),Z883,Z883⟩,Z2242,Z4051,(R (R Z5377 u20 20) u100 100)⟩,⟨Z1315,(R u49 Z2496 49),Z4434,(R Z5769 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z7193 u16 16) u80 80),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u49 (R u1 Z1669 1) 49),Z3413,Z4871⟩,⟨⟨Z496,(R Z7530 u128 128),Z496,Z496⟩,(R u39 (R Z1999 u7 7) 39),Z3718,(R (R Z5105 u87 87) u100 100)⟩,⟨Z933,(R u45 Z2297 45),(R Z4126 u20 20),(R Z5466 u100 100)⟩,⟨Z1358,(R u113 Z2554 113),Z4536,Z6757⟩⟩,⟨⟨⟨Z277,(R (R Z7401 u16 16) u80 80),Z277,Z277⟩,Z1763,Z3531,(R Z4941 u20 20)⟩,⟨⟨(R (R (R u75 (R Z562 u67 67) 75) u91 91) u107 107),(R (R Z7659 u88 88) u128 128),(R (R (R u75 (R Z562 u67 67) 75) u91 91) u107 107),(R (R (R u75 (R Z562 u67 67) 75) u91 91) u107 107)⟩,Z2071,Z3764,(R Z5150 u100 100)⟩,⟨(R u93 Z1076 93),(R u45 Z2333 45),Z4172,(R (R (R Z5545 u87 87) u100 100) u107 107)⟩,⟨(R u124 Z1455 124),(R u62 Z2751 62),(R Z4652 u107 107),(R Z6819 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z6856,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R u62 (R u29 Z1504 29) 62),(R u124 (R u123 Z3081 123) 124),Z4800⟩,⟨⟨Z369,(R (R (R Z7443 u16 16) u80 80) u128 128),Z369,Z369⟩,Z1833,Z3594,(R Z4985 u107 107)⟩,⟨⟨Z716,Z7748,Z716,Z716⟩,Z2183,Z3979,(R (R Z5335 u20 20) u87 87)⟩,⟨(R (R Z1172 u7 7) u55 55),Z2456,Z4351,(R Z5710 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 (R u27 Z1564 27) 29),(R (R (R Z3289 u56 56) u60 60) u63 63),Z4833⟩,⟨⟨Z465,(R (R (R Z7467 u16 16) u80 80) u128 128),Z465,Z465⟩,Z1948,Z3679,(R Z5075 u20 20)⟩,⟨⟨(R Z907 u20 20),(R Z7847 u128 128),(R Z907 u20 20),(R Z907 u20 20)⟩,Z2247,Z4077,(R Z5418 u87 87)⟩,⟨Z1323,(R u113 Z2509 113),Z4450,(R (R Z6173 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7197 u16 16) u80 80),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u113 (R u65 Z1695 65) 113),Z3437,(R Z4905 u20 20)⟩,⟨⟨Z500,(R Z7551 u128 128),Z500,Z500⟩,(R (R u39 (R Z2003 u7 7) 39) u55 55),Z3724,(R Z5110 u87 87)⟩,⟨(R (R (R Z986 u67 67) u91 91) u115 115),(R u45 Z2306 45),Z4146,(R Z5475 u107 107)⟩,⟨(R (R u27 (R Z1384 u11 11) 27) u59 59),(R u113 Z2558 113),(R Z4564 u100 100),(R (R Z6782 u16 16) u80 80)⟩⟩,⟨⟨⟨Z286,(R (R Z7408 u16 16) u80 80),Z286,Z286⟩,(R u39 Z1783 39),Z3538,Z4953⟩,⟨⟨(R (R Z588 u11 11) u16 16),Z7688,(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,(R u45 Z2084 45),Z3823,(R Z5159 u107 107)⟩,⟨Z1107,(R u62 (R u45 Z2337 45) 62),(R Z4270 u20 20),(R Z5554 u87 87)⟩,⟨(R Z1460 u91 91),(R u120 Z2776 120),(R Z4676 u107 107),(R Z6824 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6840,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u29 Z1478 29),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z4758 u100 100)⟩,⟨⟨Z291,(R (R (R Z7425 u16 16) u80 80) u88 88),Z291,Z291⟩,Z1822,Z3564,(R Z4960 u107 107)⟩,⟨⟨(R u75 Z595 75),Z7699,(R u75 Z595 75),(R u75 Z595 75)⟩,Z2151,Z3861,(R Z5314 u20 20)⟩,⟨Z1119,(R u109 Z2359 109),(R (R Z4292 u20 20) u107 107),Z5599⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6866,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u62 (R u29 Z1509 29) 62),(R u124 Z3092 124),Z4808⟩,⟨⟨(R u71 Z380 71),(R (R Z7448 u16 16) u80 80),(R u71 Z380 71),(R u71 Z380 71)⟩,Z1840,Z3616,(R Z5006 u107 107)⟩,⟨⟨(R Z722 u77 77),Z7776,(R Z722 u77 77),(R Z722 u77 77)⟩,Z2188,(R Z4011 u100 100),(R Z5347 u20 20)⟩,⟨Z1254,(R Z2461 u16 16),(R Z4403 u87 87),Z5720⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z7000 u128 128),(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1629 u16 16),Z3337,Z4854⟩,⟨⟨Z480,(R (R (R Z7478 u16 16) u80 80) u128 128),Z480,Z480⟩,Z1969,Z3688,(R Z5092 u100 100)⟩,⟨Z924,Z2257,Z4086,Z5436⟩,⟨Z1345,(R u49 Z2526 49),Z4518,(R (R (R Z6345 u16 16) u80 80) u128 128)⟩⟩,⟨⟨⟨Z261,Z7239,Z261,Z261⟩,Z1735,Z3455,(R Z4911 u100 100)⟩,⟨⟨Z506,(R Z7646 u88 88),Z506,Z506⟩,(R u39 Z2035 39),Z3739,Z5122⟩,⟨(R Z1037 u88 88),(R u109 Z2315 109),Z4156,(R Z5510 u87 87)⟩,⟨(R u27 Z1419 27),(R (R (R Z2650 u20 20) u56 56) u60 60),Z4595,(R (R Z6787 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6847 u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1486 93),(R u62 Z2965 62),(R (R Z4785 u20 20) u87 87)⟩,⟨⟨Z296,(R (R (R Z7429 u16 16) u80 80) u88 88),Z296,Z296⟩,Z1826,Z3572,(R (R Z4969 u87 87) u100 100)⟩,⟨⟨Z606,Z7718,Z606,Z606⟩,Z2158,Z3875,(R Z5322 u20 20)⟩,⟨(R Z1143 u88 88),(R Z2381 u126 126),Z4319,(R Z5610 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6932 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1529 93),(R u62 Z3169 62),(R Z4819 u87 87)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z7454 u16 16) u80 80),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,Z1934,Z3620,(R Z5016 u100 100)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7782,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z2213 u11 11) u59 59),(R Z4027 u107 107),(R (R Z5367 u20 20) u107 107)⟩,⟨(R (R Z1304 u91 91) u121 121),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4430 u100 100),(R Z5754 u100 100)⟩⟩,⟨⟨⟨Z181,(R (R Z7188 u16 16) u80 80),Z181,Z181⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3393,(R Z4863 u100 100)⟩,⟨⟨Z489,(R Z7500 u128 128),Z489,Z489⟩,Z1976,Z3713,Z5097⟩,⟨Z930,(R u124 Z2284 124),Z4102,Z5457⟩,⟨Z1355,(R u113 Z2549 113),(R Z4532 u107 107),(R (R Z6716 u16 16) u80 80)⟩⟩,⟨⟨⟨Z267,(R Z7264 u128 128),Z267,Z267⟩,(R Z1760 u100 100),Z3493,(R Z4937 u20 20)⟩,⟨⟨Z510,(R Z7654 u88 88),Z510,Z510⟩,Z2043,Z3759,(R Z5142 u107 107)⟩,⟨(R Z1041 u88 88),(R u45 Z2330 45),(R Z4168 u107 107),(R (R Z5536 u87 87) u107 107)⟩,⟨(R u124 Z1452 124),(R u124 (R u120 Z2672 120) 124),Z4603,Z6797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6851,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u29 Z1501 29),(R u124 Z2988 124),(R (R Z4793 u20 20) u107 107)⟩,⟨⟨Z353,(R (R Z7435 u16 16) u80 80),Z353,Z353⟩,Z1830,Z3578,Z4980⟩,⟨⟨(R Z694 u16 16),(R Z7740 u128 128),(R Z694 u16 16),(R Z694 u16 16)⟩,Z2175,Z3879,(R (R Z5331 u20 20) u87 87)⟩,⟨(R Z1147 u88 88),Z2435,(R Z4332 u100 100),Z5620⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6939 u16 16) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1552 u126 126),(R u62 (R Z3182 u61 61) 62),(R Z4828 u100 100)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1943,Z3671,(R Z5036 u107 107)⟩,⟨⟨Z901,(R Z7802 u128 128),Z901,Z901⟩,Z2243,Z4062,(R Z5385 u20 20)⟩,⟨Z1316,(R u49 Z2497 49),Z4443,(R (R Z5774 u100 100) u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z7194 u16 16) u80 80),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,(R u49 (R u1 Z1675 1) 49),Z3418,(R Z4883 u107 107)⟩,⟨⟨Z497,Z7532,Z497,Z497⟩,(R (R u39 (R Z2000 u7 7) 39) u55 55),Z3719,(R Z5106 u87 87)⟩,⟨Z934,(R u45 Z2299 45),Z4130,(R (R Z5467 u100 100) u107 107)⟩,⟨Z1359,(R u113 Z2555 113),(R Z4555 u100 100),Z6758⟩⟩,⟨⟨⟨Z282,(R (R Z7402 u16 16) u80 80),Z282,Z282⟩,Z1765,Z3533,(R (R Z4942 u20 20) u100 100)⟩,⟨⟨Z565,(R Z7667 u88 88),Z565,Z565⟩,(R u120 Z2072 120),Z3773,(R (R Z5151 u100 100) u107 107)⟩,⟨(R (R Z1091 u87 87) u117 117),(R u45 Z2334 45),(R Z4254 u20 20),(R (R Z5546 u87 87) u100 100)⟩,⟨(R u124 Z1457 124),(R u62 Z2754 62),Z4655,(R Z6820 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6857,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1505 29),(R u124 (R u123 Z3082 123) 124),Z4802⟩,⟨⟨Z372,(R (R Z7444 u16 16) u80 80),Z372,Z372⟩,Z1834,Z3595,Z4986⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z7753 u128 128),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z2184,(R Z3986 u20 20),(R Z5341 u20 20)⟩,⟨Z1203,(R Z2457 u16 16),Z4352,(R (R Z5711 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6956,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1606,Z3325,(R Z4849 u100 100)⟩,⟨⟨Z471,(R (R Z7468 u16 16) u80 80),Z471,Z471⟩,Z1949,Z3680,(R Z5077 u20 20)⟩,⟨Z908,Z2249,Z4078,(R Z5424 u87 87)⟩,⟨Z1327,(R (R (R (R u113 Z2521 113) u115 115) u117 117) u121 121),Z4452,(R (R (R Z6301 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7199 u16 16) u80 80),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u113 (R u65 Z1701 65) 113),Z3439,Z4906⟩,⟨⟨Z501,Z7598,Z501,Z501⟩,Z2030,Z3733,Z5116⟩,⟨(R (R (R (R Z988 u67 67) u87 87) u91 91) u115 115),(R u45 Z2308 45),Z4147,Z5476⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u59 59),Z2574,(R (R Z4567 u100 100) u107 107),(R (R Z6783 u16 16) u80 80)⟩⟩,⟨⟨⟨Z287,(R (R (R Z7410 u16 16) u80 80) u128 128),Z287,Z287⟩,(R (R (R (R Z1817 u67 67) u103 103) u107 107) u115 115),Z3540,Z4955⟩,⟨⟨(R (R Z590 u11 11) u16 16),Z7689,(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,(R u45 Z2095 45),Z3830,Z5160⟩,⟨Z1108,(R u45 Z2338 45),(R Z4272 u20 20),(R (R Z5566 u87 87) u107 107)⟩,⟨(R u29 Z1470 29),(R (R Z2785 u117 117) u126 126),(R Z4745 u107 107),(R Z6826 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6841,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u29 Z1480 29),(R u49 Z2901 49),Z4759⟩,⟨⟨Z293,(R (R (R Z7426 u16 16) u80 80) u88 88),Z293,Z293⟩,Z1823,Z3566,Z4961⟩,⟨⟨(R u75 Z599 75),(R Z7704 u128 128),(R u75 Z599 75),(R u75 Z599 75)⟩,Z2152,Z3868,(R Z5316 u20 20)⟩,⟨Z1120,(R u109 Z2360 109),(R Z4294 u20 20),Z5601⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6868 u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u62 (R u29 Z1510 29) 62),(R u124 Z3094 124),(R Z4813 u87 87)⟩,⟨⟨(R u71 Z383 71),(R (R Z7450 u16 16) u80 80),(R u71 Z383 71),(R u71 Z383 71)⟩,(R u45 (R u39 Z1873 39) 45),Z3617,Z5007⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7777,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2210 u59 59),(R Z4012 u100 100),(R (R Z5363 u20 20) u100 100)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z2472,(R Z4404 u87 87),(R Z5732 u107 107)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z7003,(R Z165 u20 20),(R Z165 u20 20)⟩,(R Z1630 u16 16),Z3339,(R Z4859 u100 100)⟩,⟨⟨Z481,(R (R Z7480 u16 16) u80 80),Z481,Z481⟩,Z1971,Z3707,Z5093⟩,⟨Z927,Z2260,Z4087,Z5438⟩,⟨Z1347,(R u49 Z2530 49),Z4527,Z6497⟩⟩,⟨⟨⟨Z262,Z7240,Z262,Z262⟩,Z1736,Z3456,Z4912⟩,⟨⟨Z507,(R Z7649 u88 88),Z507,Z507⟩,(R u39 Z2037 39),Z3741,(R Z5138 u100 100)⟩,⟨(R Z1038 u88 88),(R u109 Z2322 109),Z4163,(R Z5516 u87 87)⟩,⟨Z1425,(R (R Z2652 u20 20) u60 60),(R Z4599 u107 107),(R (R Z6788 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6848,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1493 93),(R Z2970 u60 60),(R Z4786 u20 20)⟩,⟨⟨Z298,(R (R (R Z7431 u16 16) u80 80) u88 88),Z298,Z298⟩,Z1827,Z3574,(R Z4970 u87 87)⟩,⟨⟨(R Z617 u80 80),Z7733,(R Z617 u80 80),(R Z617 u80 80)⟩,Z2159,Z3876,(R (R Z5327 u20 20) u87 87)⟩,⟨(R Z1144 u88 88),(R u45 Z2383 45),Z4326,(R Z5612 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1531 93),(R u62 (R Z3179 u61 61) 62),(R (R Z4820 u87 87) u107 107)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R (R Z7455 u16 16) u80 80),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1936,Z3633,Z5022⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7784,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z2214 u11 11) u59 59),Z4031,(R Z5368 u20 20)⟩,⟨Z1307,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4431 u100 100),(R (R Z5755 u100 100) u107 107)⟩⟩,⟨⟨⟨Z184,(R (R (R Z7190 u16 16) u80 80) u88 88),Z184,Z184⟩,(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),Z3395,Z4869⟩,⟨⟨Z491,(R Z7505 u88 88),Z491,Z491⟩,(R u39 Z1982 39),Z3715,(R Z5102 u87 87)⟩,⟨Z931,(R u124 Z2287 124),Z4103,(R Z5458 u107 107)⟩,⟨Z1356,(R u113 Z2551 113),Z4534,Z6722⟩⟩,⟨⟨⟨Z275,(R Z7291 u128 128),Z275,Z275⟩,(R Z1761 u100 100),Z3495,(R (R Z4938 u20 20) u87 87)⟩,⟨⟨Z511,(R Z7655 u88 88),Z511,Z511⟩,Z2045,Z3762,Z5143⟩,⟨Z1042,(R u45 Z2331 45),Z4170,(R Z5537 u87 87)⟩,⟨Z1453,Z2734,Z4604,Z6799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6853,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 Z1502 29),(R (R Z2997 u121 121) u126 126),(R Z4794 u20 20)⟩,⟨⟨Z365,(R (R Z7436 u16 16) u80 80),Z365,Z365⟩,Z1831,Z3589,(R Z4981 u100 100)⟩,⟨⟨(R Z695 u16 16),Z7742,(R Z695 u16 16),(R Z695 u16 16)⟩,Z2178,Z3881,(R (R Z5333 u20 20) u87 87)⟩,⟨Z1149,Z2440,(R Z4347 u107 107),(R Z5638 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6941 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 (R u27 Z1554 27) 29),(R u62 (R Z3183 u61 61) 62),Z4831⟩,⟨⟨Z459,(R (R Z7462 u16 16) u80 80),Z459,Z459⟩,Z1945,Z3675,(R Z5042 u107 107)⟩,⟨⟨(R Z905 u20 20),Z7818,(R Z905 u20 20),(R Z905 u20 20)⟩,Z2244,(R Z4066 u87 87),(R Z5398 u20 20)⟩,⟨Z1321,(R u49 Z2502 49),(R Z4446 u107 107),(R Z5796 u107 107)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R (R Z7195 u16 16) u80 80),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,(R u49 (R u1 Z1678 1) 49),Z3433,Z4884⟩,⟨⟨Z498,Z7533,Z498,Z498⟩,(R (R u39 (R Z2001 u7 7) 39) u55 55),Z3721,(R Z5108 u87 87)⟩,⟨(R u27 Z953 27),(R u45 Z2302 45),(R Z4134 u87 87),(R Z5468 u100 100)⟩,⟨(R u27 Z1362 27),(R u113 Z2556 113),(R Z4556 u100 100),Z6761⟩⟩,⟨⟨⟨Z284,(R (R Z7405 u16 16) u80 80),Z284,Z284⟩,(R u39 Z1770 39),Z3534,(R Z4947 u20 20)⟩,⟨⟨Z579,(R (R Z7672 u88 88) u128 128),Z579,Z579⟩,(R u120 Z2076 120),Z3794,(R Z5152 u100 100)⟩,⟨Z1095,(R u62 (R u45 Z2335 45) 62),(R (R Z4258 u20 20) u87 87),(R Z5552 u87 87)⟩,⟨(R u124 Z1458 124),(R u120 Z2772 120),Z4656,(R Z6822 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6862 u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1506 29),(R u124 (R u123 Z3086 123) 124),Z4804⟩,⟨⟨(R (R Z374 u7 7) u16 16),(R (R Z7445 u16 16) u80 80),(R (R Z374 u7 7) u16 16),(R (R Z374 u7 7) u16 16)⟩,Z1836,Z3596,(R Z5002 u100 100)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z7762 u128 128),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z2185,Z3991,(R (R Z5342 u20 20) u100 100)⟩,⟨Z1204,(R Z2458 u16 16),(R Z4386 u87 87),(R Z5712 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6979 u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1624,Z3326,Z4850⟩,⟨⟨Z472,(R (R (R Z7473 u16 16) u80 80) u128 128),Z472,Z472⟩,Z1957,Z3682,(R (R Z5078 u20 20) u100 100)⟩,⟨Z920,Z2251,Z4079,(R (R Z5425 u87 87) u107 107)⟩,⟨Z1328,Z2522,(R Z4514 u100 100),(R (R Z6309 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u113 (R u65 Z1704 65) 113),Z3451,(R Z4907 u87 87)⟩,⟨⟨Z502,(R Z7634 u88 88),Z502,Z502⟩,(R u39 Z2031 39),Z3735,(R Z5117 u100 100)⟩,⟨Z1031,(R u45 Z2310 45),(R Z4151 u100 100),(R Z5488 u107 107)⟩,⟨Z1413,(R u49 Z2578 49),(R (R Z4568 u100 100) u107 107),(R (R Z6784 u16 16) u80 80)⟩⟩,⟨⟨⟨Z288,(R (R (R Z7422 u16 16) u80 80) u128 128),Z288,Z288⟩,Z1819,Z3542,(R Z4956 u100 100)⟩,⟨⟨(R Z591 u16 16),Z7691,(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R Z2133 u107 107) u121 121),Z3843,(R Z5172 u107 107)⟩,⟨Z1111,(R u62 (R u45 Z2339 45) 62),(R (R Z4276 u20 20) u100 100),(R Z5567 u87 87)⟩,⟨(R u29 Z1471 29),(R u120 (R u119 Z2869 119) 120),Z4746,(R (R Z6828 u88 88) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6842,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R u29 Z1483 29) u61 61),Z2946,(R Z4762 u107 107)⟩,⟨⟨Z294,(R (R (R Z7427 u16 16) u80 80) u88 88),Z294,Z294⟩,Z1824,Z3569,(R Z4966 u87 87)⟩,⟨⟨(R u75 Z600 75),Z7706,(R u75 Z600 75),(R u75 Z600 75)⟩,Z2156,Z3873,(R Z5320 u20 20)⟩,⟨Z1141,(R u109 Z2362 109),(R Z4296 u20 20),(R Z5602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6869,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1527 93),(R u124 Z3098 124),(R (R Z4816 u87 87) u100 100)⟩,⟨⟨(R u71 Z386 71),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u71 Z386 71),(R u71 Z386 71)⟩,(R (R Z1920 u103 103) u117 117),Z3618,(R Z5012 u100 100)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7779,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2211 u11 11),Z4015,(R Z5364 u20 20)⟩,⟨(R u29 (R u27 Z1267 27) 29),(R (R Z2482 u111 111) u128 128),Z4426,Z5733⟩⟩,⟨⟨⟨Z178,(R Z7021 u128 128),Z178,Z178⟩,(R Z1631 u16 16),Z3352,(R Z4861 u100 100)⟩,⟨⟨Z486,(R (R (R Z7482 u16 16) u80 80) u128 128),Z486,Z486⟩,Z1972,Z3708,Z5095⟩,⟨Z928,(R u124 Z2280 124),Z4095,(R Z5454 u100 100)⟩,⟨Z1348,(R u49 Z2531 49),Z4528,Z6573⟩⟩,⟨⟨⟨Z263,Z7258,Z263,Z263⟩,Z1755,Z3458,(R Z4915 u107 107)⟩,⟨⟨Z508,(R (R Z7651 u88 88) u128 128),Z508,Z508⟩,(R u39 Z2039 39),Z3756,Z5139⟩,⟨Z1039,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z4164,(R Z5533 u87 87)⟩,⟨Z1450,(R u124 (R u120 Z2665 120) 124),(R Z4600 u107 107),(R (R Z6790 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6849,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R u124 Z2986 124),(R Z4788 u20 20)⟩,⟨⟨(R u79 (R u71 Z328 71) 79),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,Z1828,Z3575,(R (R Z4973 u87 87) u107 107)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z7734,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z2161,Z3877,(R (R Z5329 u20 20) u87 87)⟩,⟨(R Z1145 u88 88),(R u45 (R u39 Z2384 39) 45),Z4327,Z5618⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6936 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1532 93),(R u62 (R Z3180 u61 61) 62),(R Z4821 u87 87)⟩,⟨⟨(R u65 Z440 65),(R (R Z7456 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1937,Z3639,(R Z5023 u107 107)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7786 u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z2215 u11 11) u59 59),Z4032,(R (R Z5373 u20 20) u100 100)⟩,⟨Z1310,(R u49 Z2493 49),(R Z4432 u100 100),(R Z5756 u100 100)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z7192 u16 16) u80 80),(R Z188 u67 67),(R Z188 u67 67)⟩,(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),Z3399,(R Z4870 u107 107)⟩,⟨⟨Z492,(R Z7509 u88 88),Z492,Z492⟩,(R (R u39 Z1998 39) u55 55),Z3716,(R Z5104 u87 87)⟩,⟨Z932,(R (R Z2290 u100 100) u107 107),Z4104,Z5459⟩,⟨Z1357,(R u113 Z2553 113),Z4535,Z6755⟩⟩,⟨⟨⟨Z276,(R (R (R Z7399 u16 16) u80 80) u88 88),Z276,Z276⟩,(R Z1762 u100 100),Z3528,(R Z4939 u20 20)⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R Z7657 u88 88),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,(R u120 Z2070 120),Z3763,(R Z5148 u100 100)⟩,⟨(R u29 Z1044 29),(R u62 (R u45 Z2332 45) 62),Z4171,(R (R Z5544 u87 87) u100 100)⟩,⟨(R u124 Z1454 124),(R u62 Z2742 62),(R Z4651 u107 107),(R Z6818 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6855 u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u29 Z1503 29),(R u124 (R u123 Z3080 123) 124),(R Z4799 u87 87)⟩,⟨⟨Z366,(R (R Z7438 u16 16) u80 80),Z366,Z366⟩,Z1832,Z3591,Z4982⟩,⟨⟨Z696,(R Z7747 u128 128),Z696,Z696⟩,Z2182,Z3888,(R (R (R Z5334 u20 20) u87 87) u107 107)⟩,⟨(R Z1169 u7 7),Z2452,Z4350,(R Z5708 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6943 u16 16) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u29 Z1555 29),(R u62 Z3280 62),(R Z4832 u107 107)⟩,⟨⟨Z460,(R (R Z7463 u16 16) u80 80),Z460,Z460⟩,Z1946,Z3677,(R Z5073 u20 20)⟩,⟨⟨(R Z906 u20 20),(R Z7826 u128 128),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2246,Z4070,(R (R Z5403 u20 20) u107 107)⟩,⟨Z1322,(R u49 Z2505 49),(R Z4447 u107 107),Z5797⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R (R Z7196 u16 16) u80 80),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,(R u49 (R u1 Z1679 1) 49),Z3434,(R Z4889 u107 107)⟩,⟨⟨Z499,(R Z7538 u128 128),Z499,Z499⟩,(R (R u39 (R Z2002 u7 7) 39) u55 55),Z3722,(R (R Z5109 u87 87) u107 107)⟩,⟨(R u27 Z954 27),(R u45 Z2305 45),(R Z4135 u87 87),Z5474⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u59 59),(R u113 Z2557 113),(R Z4563 u100 100),(R (R (R Z6781 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨Z285,(R (R Z7406 u16 16) u80 80),Z285,Z285⟩,(R u39 Z1782 39),Z3536,(R Z4952 u87 87)⟩,⟨⟨Z580,(R (R Z7681 u88 88) u128 128),Z580,Z580⟩,(R (R Z2078 u100 100) u103 103),Z3799,Z5158⟩,⟨Z1105,(R u45 Z2336 45),(R Z4262 u20 20),(R (R Z5553 u87 87) u107 107)⟩,⟨(R u124 Z1459 124),(R u120 Z2773 120),(R Z4675 u107 107),(R Z6823 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6863,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u62 (R u29 Z1507 29) 62),(R u124 (R u123 Z3087 123) 124),Z4806⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R (R Z7446 u16 16) u80 80),(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,Z1837,Z3614,Z5003⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z7770,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z2186,(R Z3994 u87 87),(R Z5343 u20 20)⟩,⟨Z1209,(R Z2459 u16 16),(R (R Z4399 u87 87) u107 107),Z5718⟩⟩,⟨⟨⟨Z141,Z6987,Z141,Z141⟩,(R Z1627 u16 16),Z3333,Z4852⟩,⟨⟨Z475,(R (R Z7474 u16 16) u80 80),Z475,Z475⟩,Z1963,Z3683,(R Z5079 u20 20)⟩,⟨Z921,Z2253,(R Z4083 u100 100),(R Z5426 u87 87)⟩,⟨Z1330,(R u49 Z2524 49),(R Z4515 u100 100),(R (R Z6329 u16 16) u80 80)⟩⟩,⟨⟨⟨Z247,(R Z7235 u88 88),Z247,Z247⟩,(R u113 (R u65 Z1705 65) 113),Z3452,Z4908⟩,⟨⟨Z503,(R Z7637 u88 88),Z503,Z503⟩,(R u39 Z2032 39),Z3737,Z5118⟩,⟨Z1035,(R (R u45 Z2312 45) u61 61),(R Z4152 u100 100),Z5489⟩,⟨(R u27 Z1414 27),(R u49 Z2579 49),(R Z4571 u100 100),(R (R Z6785 u16 16) u80 80)⟩⟩,⟨⟨⟨Z289,(R (R (R Z7423 u16 16) u80 80) u88 88),Z289,Z289⟩,Z1820,Z3543,Z4957⟩,⟨⟨(R u75 Z593 75),(R Z7696 u128 128),(R u75 Z593 75),(R u75 Z593 75)⟩,Z2136,Z3847,(R Z5178 u107 107)⟩,⟨Z1114,(R u109 Z2356 109),(R Z4278 u20 20),(R (R Z5572 u87 87) u107 107)⟩,⟨(R u29 Z1473 29),(R u120 (R u119 Z2872 119) 120),(R Z4752 u20 20),Z6832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15326 ok15326)
