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
private def s37444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 138001997692998) (lf 57349)) (node (lf 11745468587) (lf 954873085252239432) (lf 7674593222366639472676) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 7822203208151649861676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 9371900862525073948744) (lf 17114718439) (lf 17114718439))) (node (node (lf 1188989884648439812) (lf 92369916772382) (lf 1152999579059339272) (lf 1188989884648439812)) (node (lf 64325255864341) (lf 139654621061246) (lf 134148204068920) (lf 64325255864341)) (node (lf 52232775721031) (lf 9372080991117006307372) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204444672243) (lf 698136016694919176) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7748434236364146507923) (lf 16644374691) (lf 1062926485121859596) (lf 7748434236364146507923)) (node (lf 2056347) (lf 1116998271307874334) (lf 2056347) (lf 2056347)) (node (lf 138553499295956) (lf 9372080992216517935150) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304359002337) (lf 1130485979371716622) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1843359) (lf 954862082686738484) (lf 81370840236052) (lf 1843359)) (node (lf 954873085387358340) (lf 98967321411636) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564549) (lf 954863182198456374) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 1130512369127571492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3162467) (lf 138002668781648) (lf 1335435)) (node (lf 95119232770189) (lf 16643620931) (lf 8781587017975575740452) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 9371756731943835041836) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986913395) (lf 1008922871206674508) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476787339) (lf 900827138461597726) (lf 1153035862943596552) (lf 11476787339)) (node (lf 1098977826827436180) (lf 1008898686111711262) (lf 1071964470836396100) (lf 1098977826827436180)) (node (lf 999917328870719638) (lf 7896026214343152943150) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372063017957968363734) (lf 936833943771676680) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30238650327059) (lf 107213927055404) (lf 7305649321597894688782) (lf 30238650327059)) (node (lf 12685058221) (lf 1144001175227039774) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 7896107282434980642868) (lf 14967038111) (lf 14967038111)) (node (lf 17248821441) (lf 1130533258372415502) (lf 17248821441) (lf 17248821441))) (node (node (lf 10773348923200854310916) (lf 100066497495094) (lf 1071938082557329428) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 105564391178304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 900825483691229248) (lf 7449927751) (lf 7449927751)) (node (lf 3424565) (lf 1130511269750145062) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3211631) (lf 17181139032) (lf 10000343173)) (node (lf 61026049777679) (lf 138546787237955) (lf 882796793409601574) (lf 61026049777679)) (node (lf 14430150867) (lf 9371810775139363586092) (lf 14430150867) (lf 14430150867)) (node (lf 136905641320661) (lf 1144030862041055310) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1171471) (lf 136350045593630) (lf 666609716570521612) (lf 1171471)) (node (lf 135802505322663) (lf 6641611579735509680158) (lf 1062958370959065158) (lf 135802505322663)) (node (lf 778315) (lf 7822320302841473335342) (lf 778315) (lf 778315)) (node (lf 1007731) (lf 140746616168456) (lf 1007731) (lf 1007731))) (node (node (lf 14429642887) (lf 1144008874291871788) (lf 1153029266276384782) (lf 14429642887)) (node (lf 12953575599) (lf 9298167906335885885470) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 1144013269854961716) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3547567) (lf 1130517865612050452) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 900825489529700416) (lf 747680007421476886) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 11274928204) (lf 57730333745221) (lf 57730333745221)) (node (lf 197919140249672) (lf 963875879145553984) (lf 197919140249672) (lf 197919140249672)) (node (lf 3522881) (lf 138002668585016) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 1130537662861443182) (lf 4764852231)) (node (lf 1466419) (lf 136353804476502) (lf 1062957271447273528) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 136350985207852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618513076) (lf 1144050659022061652) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1006739465) (lf 109962438402120) (lf 7674728317161321299980) (lf 1006739465)) (node (lf 1007679) (lf 1116991674238009374) (lf 1098992666073170000) (lf 1007679)) (node (lf 1663131) (lf 136351119425582) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 1130517865075179532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269899) (lf 954870335063883822) (lf 7305586274501646270484) (lf 1269899)) (node (lf 680003) (lf 1135001675372658732) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1116998272918487094) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 1130512368188047382) (lf 3277079) (lf 3277079))) (node (node (lf 6715398561535624495238) (lf 1008911876090257472) (lf 891795196571336726) (lf 6715398561535624495238)) (node (lf 114362699776136) (lf 1144030864859971668) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726061) (lf 9371954901322555981888) (lf 15906726061) (lf 15906726061)) (node (lf 3391821) (lf 138001863475268) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 1130534361642156102) (lf 548871)) (node (lf 15772016811) (lf 1135017070347386952) (lf 936838887815708708) (lf 15772016811)) (node (lf 61028331806795) (lf 9297942734051098345516) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773452463) (lf 9371909869724328706120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13490004101) (lf 774706001822973982) (lf 936823494652919816) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 1144052852273938499) (lf 891820485338775620) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 810743595539005486) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 698140414741495816) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3556941829) (lf 139649252048931) (lf 140746884448268) (lf 3556941829)) (node (lf 4362575917) (lf 900806792127774750) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 9297978767246163886132) (lf 8523620447) (lf 8523620447)) (node (lf 141304358969537) (lf 85221681070094) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1335331) (lf 1008905279020490804) (lf 882786896731209748) (lf 1335331)) (node (lf 1630279) (lf 136351522816052) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1144014369366589494) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 90170356203556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 1130534362313244752) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 138551552344140) (lf 90166933520420) (lf 846771849111306380)) (node (lf 5436465229) (lf 819749695416352812) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 1008923970718318668) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 89620801503262) (lf 5534662810227242549260) (lf 1155085)) (node (lf 65424767508531) (lf 6420241643651337650206) (lf 1062957271447568452) (lf 65424767508531)) (node (lf 9076798001593970114710) (lf 9371765740242601426990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957162926262) (lf 137997836812296) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10256632915856606773254) (lf 954857689941966892) (lf 8781388847497343172622) (lf 10256632915856606773254)) (node (lf 1564735) (lf 136350045683742) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 9371846808334429126708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 1130538755930636302) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 100060793167926) (lf 1098959680724336660) (lf 125905692598437)) (node (lf 48933166964805) (lf 1008911880922333248) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 8265042170506912530496) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 1130517866820010022) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 138004547862632) (lf 11074117765)) (node (lf 131403384938639) (lf 963886874261880899) (lf 936839987864404006) (lf 131403384938639)) (node (lf 14430134419) (lf 8265042159511796252716) (lf 14430134419) (lf 14430134419)) (node (lf 134706483601589) (lf 1144031961552699470) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3154370575) (lf 1144003926154002462) (lf 6125057699778824273932) (lf 3154370575)) (node (lf 1107989974220161174) (lf 7822203200455068467230) (lf 1062958370959196230) (lf 1107989974220161174)) (node (lf 1810643) (lf 9298059828740921819182) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 666609718919331852) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145171) (lf 819750800632234030) (lf 936826793724870670) (lf 118209782145171)) (node (lf 12819292319) (lf 9372080983420424912926) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 9298122882434240004148) (lf 843843) (lf 843843)) (node (lf 3260681) (lf 137998642249748) (lf 3260681) (lf 3260681))) (node (node (lf 10847144907794593103878) (lf 105558217089088) (lf 891795194289520662) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 16644374604) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 1144019866924728384) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 138004682096696) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 7674476113383164837896) (lf 9597689991)) (node (lf 12282405043) (lf 1144031961552699459) (lf 1062958370958917688) (lf 12282405043)) (node (lf 121510330671253) (lf 1117009267363840044) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040562678857908) (lf 9371954913417183887446) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 663567) (lf 13087604812) (lf 1153029266142167052) (lf 663567)) (node (lf 1548459) (lf 819741998700740638) (lf 130849266532440) (lf 1548459)) (node (lf 6510321741) (lf 1117009267498057774) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 85221547245580) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279072875734794252) (lf 136351119163427) (lf 7305649324896429572116) (lf 1279072875734794252)) (node (lf 1728707) (lf 864786797241565230) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 7896107283534492270646) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 1062934734277804054) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707295297670) (lf 136352529645632) (lf 9076734915458884042774) (lf 8486322024707295297670)) (node (lf 15772246155) (lf 1144031964371599446) (lf 15772246155) (lf 15772246155)) (node (lf 16980484269) (lf 109956397891656) (lf 16980484269) (lf 16980484269)) (node (lf 3408207) (lf 1130534361507938372) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1130538759688732742) (lf 1204357)) (node (lf 3020251173) (lf 116559171977292) (lf 882795693897973796) (lf 3020251173)) (node (lf 61028197556295) (lf 7379508371979579588652) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248936145) (lf 1135043458961997896) (lf 17248936145) (lf 17248936145))) (node (node (lf 1006739467) (lf 810737553727979550) (lf 882780300735184904) (lf 1006739467)) (node (lf 134702322573461) (lf 810740302507048990) (lf 1153030369411907652) (lf 134702322573461)) (node (lf 103367511432038389123694614) (lf 1116991675311751214) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775308983) (lf 747682759421771784) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295408787) (lf 810742501865848876) (lf 7305577264003856629774) (lf 14295408787)) (node (lf 499765) (lf 9298059819944828796958) (lf 499765) (lf 499765)) (node (lf 6376054815) (lf 7822284277342989189172) (lf 6376054815) (lf 6376054815)) (node (lf 17249050873) (lf 891790799799894030) (lf 17249050873) (lf 17249050873))) (node (node (lf 417827) (lf 1135006073083625524) (lf 9002902902068126203924) (lf 417827)) (node (lf 98531217821732469624815622) (lf 900819992307105846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 8265105215404137693238) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 1130534359360454692) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3260777) (lf 140754334384208) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 116553870327875) (lf 1062939679261524004) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 7379562415175108132908) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 136354475016268) (lf 2007157) (lf 2007157))) (node (node (lf 630797) (lf 954849988058832926) (lf 7305550241306580729868) (lf 630797)) (node (lf 65424633258007) (lf 774706002426953758) (lf 1153055658179723332) (lf 65424633258007)) (node (lf 53332287332425) (lf 7822284274044454305838) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754200477940) (lf 1130533257969762312) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 84023517546408279781031942) (lf 963864884029186092) (lf 1153012773601722382) (lf 84023517546408279781031942)) (node (lf 8523358271) (lf 1117009266424315934) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401323098192) (lf 136351522062388) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293443) (lf 738675560972320788) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499013) (lf 963870381587324982) (lf 7305649325995941199894) (lf 99517413499013)) (node (lf 57729796874311) (lf 109962437689416) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 105558351380544) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 1062940781927301158) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3162487) (lf 135250333057128) (lf 13221798021)) (node (lf 1071961176664260750) (lf 136353670258772) (lf 1071947978161979430) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 963864884029259820) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 138555109113934) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 96217938911371) (lf 107213927809068) (lf 1153011673955860492) (lf 96217938911371)) (node (lf 35737953558581) (lf 9297942726354516951070) (lf 9076897071433748742214) (lf 35737953558581)) (node (lf 1827027) (lf 963865983540887598) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347516) (lf 1130493675819008012) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7896026205551422750854) (lf 900827139535339566) (lf 1062927584633487374) (lf 7896026205551422750854)) (node (lf 17114325151) (lf 864785697729937452) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 1135043457619820596) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 1130534358286712852) (lf 3408145) (lf 3408145))) (node (node (lf 96218610196615) (lf 107215269249088) (lf 1107967979624529942) (lf 96218610196615)) (node (lf 110514274869385) (lf 123156577386574) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 9298113881832055013440) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 891820488761327684) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 5534662808028219293704) (lf 10134610055)) (node (lf 16308953267) (lf 1135030262339436640) (lf 114356189265976) (lf 16308953267)) (node (lf 1098999269653364884) (lf 1117010366875484204) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 65428660084791) (lf 1135043460572610656) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 663561) (lf 116559507521571) (lf 8707754992490189996044) (lf 663561)) (node (lf 1564843) (lf 1116992773749653534) (lf 1108019656671527000) (lf 1564843)) (node (lf 8389369941) (lf 1117010367009701934) (lf 8389369941) (lf 8389369941)) (node (lf 141304358953199) (lf 1071941932861472780) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1288081174635470862) (lf 1135014320159031342) (lf 7305658332095684329492) (lf 1288081174635470862)) (node (lf 46734412128261) (lf 963865989043896366) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 9371846809433940754486) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 1107970730551590934) (lf 3522845) (lf 3522845))) (node (node (lf 92919873962120) (lf 1144019869408149568) (lf 1071939182068957206) (lf 92919873962120)) (node (lf 59928551710733) (lf 138555109474428) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438324303) (lf 1135017065582264392) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391829) (lf 140750642700356) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 114359611883600) (lf 1204359)) (node (lf 3020201997) (lf 117660831105100) (lf 9002902910864219226148) (lf 3020201997)) (node (lf 100949364644900102929465414) (lf 7896017206044386557996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15973843152) (lf 117653516173388) (lf 15973843152) (lf 15973843152))) (node (node (lf 5033517067) (lf 864780749256523806) (lf 891787499989942280) (lf 5033517067)) (node (lf 134702322458773) (lf 92369580556318) (lf 9002947964452679057476) (lf 134702322458773)) (node (lf 135804653068487) (lf 7379517380278345973806) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323415) (lf 882790748243132424) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14295670933) (lf 900814488306475052) (lf 675618015336906766) (lf 14295670933)) (node (lf 1024061) (lf 963857187447865374) (lf 1024061) (lf 1024061)) (node (lf 15101321431) (lf 9298023803242437673012) (lf 15101321431) (lf 15101321431)) (node (lf 17249050817) (lf 137998239465486) (lf 17249050817) (lf 17249050817))) (node (node (lf 1466531) (lf 1144021519816441908) (lf 9002947938064399990804) (lf 1466531)) (node (lf 127007083520135) (lf 136351657033782) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986815079) (lf 9298167919530025418806) (lf 7986815079) (lf 7986815079)) (node (lf 3211569) (lf 140748495216676) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 138004547862616) (lf 2483200005)) (node (lf 3154436111) (lf 123151745400899) (lf 91265371144230) (lf 3154436111)) (node (lf 15034097864) (lf 7896071249239915102252) (lf 15034097864) (lf 15034097864)) (node (lf 68727329300533) (lf 139654620758092) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 94567463469188) (lf 963877533244899358) (lf 8707502790911056789516) (lf 94567463469188)) (node (lf 93696104730989123407855638) (lf 8264916051025648255006) (lf 9002947965552190685254) (lf 93696104730989123407855638)) (node (lf 1549291054346977352) (lf 9298023799943902789678) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 17181909236) (lf 1130537656016338952) (lf 17181909236) (lf 17181909236))) (node (node (lf 10671546503) (lf 136350984929315) (lf 7305793436785970806798) (lf 10671546503)) (node (lf 4228243487) (lf 1117010365935960094) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474257) (lf 963869282075787316) (lf 141302345474257) (lf 141302345474257)) (node (lf 3416479) (lf 882790749048438804) (lf 3416479) (lf 3416479))) (node (node (lf 6641602578041397330052) (lf 1135007172595253302) (lf 9002749780780306956310) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 1008916278968844360) (lf 57729259986953) (lf 57729259986953)) (node (lf 197919140266084) (lf 136352327368768) (lf 197919140266084) (lf 197919140266084)) (node (lf 3375425) (lf 1130538757541249062) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3309943) (lf 1130534364192292972) (lf 2617319431)) (node (lf 385069) (lf 1144030862041055299) (lf 891820483057057848) (lf 385069)) (node (lf 64327403610133) (lf 1144008871808434220) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461493) (lf 9298122900026426048596) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95667109314694) (lf 100066833752118) (lf 8707610877302113878028) (lf 95667109314694)) (node (lf 171528109367350) (lf 810734799445983262) (lf 1071971067906162768) (lf 171528109367350)) (node (lf 1728715) (lf 1144009971320061998) (lf 1728715) (lf 1728715)) (node (lf 141304224719085) (lf 1130511268005314572) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220745) (lf 95668451000366) (lf 1153056754067488782) (lf 1220745)) (node (lf 140750441922748) (lf 954857690277511212) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876131) (lf 864791189114060854) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 1130493676490096662) (lf 3277077) (lf 3277077))) (node (node (lf 127004935774343) (lf 963875884313002048) (lf 882787997316579350) (lf 127004935774343)) (node (lf 936859236700815496) (lf 963886879764824148) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792429645) (lf 9298122889031309770816) (lf 68726792429645) (lf 68726792429645)) (node (lf 3342663) (lf 107762542116932) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 7305550239107557474312) (lf 13355901063)) (node (lf 64324987412517) (lf 1144037459110920259) (lf 130849266401336) (lf 64324987412517)) (node (lf 1761367) (lf 9298167914032467279916) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 85221681618958) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10134659219) (lf 117659019165731) (lf 8707800028486463782924) (lf 10134659219)) (node (lf 1466523) (lf 864777994974527518) (lf 1466523) (lf 1466523)) (node (lf 1024093) (lf 9298167915131978907694) (lf 1024093) (lf 1024093)) (node (lf 9445881521099197104318) (lf 140747891376140) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966579343) (lf 878307492533633076) (lf 882786895388934164) (lf 14966579343)) (node (lf 97926681115943859833552900) (lf 1144009974139043886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1008906378532192310) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 137999715598372) (lf 3473695) (lf 3473695))) (node (node (lf 1400875) (lf 109964249628744) (lf 1098960780235964438) (lf 1400875)) (node (lf 59929625468997) (lf 6715398563727063498796) (lf 59929625468997) (lf 59929625468997)) (node (lf 13503584176538450182222) (lf 1135017065582280776) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3408215) (lf 108862053744710) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3293529) (lf 1062958374113345606) (lf 155653)) (node (lf 11611234443) (lf 963880284506996808) (lf 747687704002871332) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 7895990184446622285868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 8265105225299742343240) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342520455) (lf 92369580482590) (lf 7674521149379438624776) (lf 11342520455)) (node (lf 64324987297813) (lf 139654620758083) (lf 17180721208) (lf 64324987297813)) (node (lf 65426915254343) (lf 6715425586424339398702) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775538391) (lf 1130481580922486792) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1220629) (lf 16644595880) (lf 1098955282677694476) (lf 1220629)) (node (lf 9224227824150015983770) (lf 9298023791147809767454) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 7379517383576880857140) (lf 1826911) (lf 1826911)) (node (lf 141304359002305) (lf 738675560569667598) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15101075615) (lf 963869282075697204) (lf 1098959680723943444) (lf 15101075615)) (node (lf 1026930679425286276) (lf 98967321428020) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 1008906378532208694) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 936838890701586468) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3195235) (lf 1062963871671484496) (lf 1597579)) (node (lf 130303739125925) (lf 16644595788) (lf 9002947946860493013028) (lf 130303739125925)) (node (lf 1712209) (lf 7084369473998944649260) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 136353669611596) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 89620801486878) (lf 74773770731528) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 136350717427742) (lf 1098986069003272260) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 8264961095818015064110) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968363702) (lf 1130517864806744072) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47830836371475) (lf 94568939372588) (lf 7674584203072756809742) (lf 47830836371475)) (node (lf 16980091061) (lf 954849988058923038) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 8265042163909842763828) (lf 17114587295) (lf 17114587295)) (node (lf 9482770506747171569856) (lf 1071941932995690510) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10773348927598900822020) (lf 100060658950198) (lf 1098959680724205588) (lf 10773348927598900822020)) (node (lf 1035945575395639430) (lf 105564391194688) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 900825483825446976) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 891803996086911014) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 17180876888) (lf 11074084997)) (node (lf 96218744414351) (lf 138551552344142) (lf 891803991590617126) (lf 96218744414351)) (node (lf 16309199059) (lf 900814488574951468) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320629) (lf 1008923970718318670) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2080497675) (lf 1134996726899245086) (lf 666609717644263436) (lf 2080497675)) (node (lf 135801968320663) (lf 7084333437505344225310) (lf 1071965570348023878) (lf 135801968320663)) (node (lf 680011) (lf 7896107279136445759534) (lf 680011) (lf 680011)) (node (lf 1007723) (lf 140754333794312) (lf 1007723) (lf 1007723))) (node (node (lf 14429905047) (lf 1144008871808360492) (lf 7674737325460087685134) (lf 14429905047)) (node (lf 12953575583) (lf 9371954882630858309662) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1117009267900710964) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 85222083985428) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 900825483422752832) (lf 747680008495218710) (lf 1368103)) (node (lf 48933166948361) (lf 116559507521612) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 1008911876090347584) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 16845045816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 140754334679156) (lf 2617434119)) (node (lf 3691421747) (lf 1135024764781297750) (lf 1098986069003108408) (lf 3691421747)) (node (lf 134704470319301) (lf 1135001672419491884) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618382004) (lf 9372081013107238862932) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 122893) (lf 109962437656643) (lf 882782498684698636) (lf 122893)) (node (lf 11585104751533025017898) (lf 9297969747952281223198) (lf 140751447851088) (lf 11585104751533025017898)) (node (lf 9224371956932425629850) (lf 1135002771931119662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 85221547114508) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 156136825323532) (lf 963877534318641198) (lf 675621313871790100) (lf 156136825323532)) (node (lf 1614019) (lf 1144008874627416108) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 9298023804341949300790) (lf 1990891) (lf 1990891)) (node (lf 3293463) (lf 1130517865746268182) (lf 3293463) (lf 3293463))) (node (node (lf 8486322024707362447522) (lf 1008913531800387648) (lf 8707754997987748134934) (lf 8486322024707362447522)) (node (lf 1663051) (lf 1008923975550238806) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 1135043458425126976) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457357) (lf 1062957274601717828) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 1130537660177088582) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 1144024269602144328) (lf 90166933258276) (lf 15771984011)) (node (lf 61028331806791) (lf 9371729710346070769708) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144045712696983726) (lf 1117015866312753224) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13490266249) (lf 878296495940796446) (lf 7305793433487435923464) (lf 13490266249)) (node (lf 93091568025196665124454420) (lf 1144052856904466556) (lf 8707755023276515573828) (lf 93091568025196665124454420)) (node (lf 65426780905495) (lf 810743595673223214) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672183) (lf 1130485978969063432) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5704687637) (lf 139649252352126) (lf 1153051256375050252) (lf 5704687637)) (node (lf 532541) (lf 7822320294045380313118) (lf 532541) (lf 532541)) (node (lf 6510338079) (lf 7379562419573154644020) (lf 6510338079) (lf 6510338079)) (node (lf 17249067233) (lf 882790748645785614) (lf 17249067233) (lf 17249067233))) (node (node (lf 303139) (lf 1008913530995081268) (lf 882786897804951572) (lf 303139)) (node (lf 47834058006599) (lf 1135006073419169844) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 1117009268034928694) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 137999715991588) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3178857) (lf 1130537660848177232) (lf 1089541)) (node (lf 1062952877763674276) (lf 139648916504652) (lf 1062939679261392932) (lf 1062952877763674276)) (node (lf 5436465225) (lf 7822239236948668891180) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 136353803845708) (lf 16577880243) (lf 16577880243))) (node (node (lf 106507) (lf 86866653634590) (lf 6051171644292049518604) (lf 106507)) (node (lf 31339772698647) (lf 6641602572536254922782) (lf 1071964470836527172) (lf 31339772698647)) (node (lf 53332287348821) (lf 7379562416274619760686) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372058511608756486326) (lf 85221278810120) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10256777044239291965458) (lf 954857684640227372) (lf 9076536752677232869390) (lf 10256777044239291965458)) (node (lf 4362592311) (lf 1134993975838097438) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 98961281613876) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3219847) (lf 140747891392526) (lf 3219847) (lf 3219847))) (node (node (lf 99517145063557) (lf 954863187500105782) (lf 140747421319188) (lf 99517145063557)) (node (lf 57729259987013) (lf 136352328122432) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 1117002671636152384) (lf 16577847527) (lf 16577847527)) (node (lf 3277113) (lf 137999850078246) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 130852286480488) (lf 13221601413)) (node (lf 855780147877691534) (lf 963886881576763476) (lf 936839988938145830) (lf 855780147877691534)) (node (lf 16309182611) (lf 9298059827641410191404) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028069) (lf 136354475016270) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301854223) (lf 1144001175226966046) (lf 7674584201973245181964) (lf 5301854223)) (node (lf 1107986125593821334) (lf 7895990176750040891422) (lf 1071965570348154950) (lf 1107986125593821334)) (node (lf 1810635) (lf 9371846805035894243374) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 1130484879725854732) (lf 2056427) (lf 2056427))) (node (node (lf 100615985488007) (lf 864786796906020910) (lf 936826794798612494) (lf 100615985488007)) (node (lf 17114325175) (lf 783720904437121068) (lf 17114325175) (lf 17114325175)) (node (lf 843811) (lf 1117015864970575924) (lf 843811) (lf 843811)) (node (lf 3293449) (lf 1062934734143586324) (lf 3293449) (lf 3293449))) (node (node (lf 10847144912192639614982) (lf 107215269232704) (lf 82469278122006) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 138549740404812) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 7896161332227578953792) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 138005084799032) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 630578720528236552) (lf 10134560903)) (node (lf 12148170899) (lf 1144031966183538774) (lf 1098987168514752568) (lf 12148170899)) (node (lf 134704470204565) (lf 9298113870836938735660) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1135043459901522006) (lf 2023543) (lf 2023543))) (node (node (lf 106505) (lf 11274928163) (lf 7674737324360576057356) (lf 106505)) (node (lf 1548443) (lf 819741998834958366) (lf 134148204068952) (lf 1548443)) (node (lf 8389402717) (lf 9298113871936450363438) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902398014) (lf 137998105378828) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302559) (lf 136351120121902) (lf 7674584206371291693076) (lf 1302559)) (node (lf 1613893) (lf 900815594260594734) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 8265042165009354391606) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 1130533258909286422) (lf 3440925) (lf 3440925))) (node (node (lf 92919941079177) (lf 1135012670153392192) (lf 1153035863883120662) (lf 92919941079177)) (node (lf 128656485138570) (lf 136354475606112) (lf 128656485138570) (lf 128656485138570)) (node (lf 139104127590573) (lf 954873077803089992) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457359) (lf 1130537660042870852) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 140750777180230) (lf 1335429)) (node (lf 7315234859) (lf 116553870311491) (lf 7674737337554715590692) (lf 7315234859)) (node (lf 61028197556239) (lf 810742496027377708) (lf 61028197556239) (lf 61028197556239)) (node (lf 17248919761) (lf 1144050658216755272) (lf 17248919761) (lf 17248919761))) (node (node (lf 2885787659) (lf 810734798842003486) (lf 1153029265873731592) (lf 2885787659)) (node (lf 103915996881045) (lf 819747501761806366) (lf 936856480538820676) (lf 103915996881045)) (node (lf 135804116164807) (lf 9297969756748374245422) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421719) (lf 1130494775062216712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136283283) (lf 819749701120606252) (lf 666610816082149390) (lf 117110136283283)) (node (lf 8389107765) (lf 9371846796239801221150) (lf 8389107765) (lf 8389107765)) (node (lf 8523604047) (lf 7896071253637961613364) (lf 8523604047) (lf 8523604047)) (node (lf 141304224751841) (lf 1130512367651176462) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1351843) (lf 1135006070465912884) (lf 1153030366190682132) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 100066833055798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820014244) (lf 1117010367546572854) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326247) (lf 1130537657895387172) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 10402725976) (lf 1409392645)) (node (lf 1062952877763625100) (lf 117658683621454) (lf 1153055656032239652) (lf 1062952877763625100)) (node (lf 6510223433) (lf 864785691555921964) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415253) (lf 1135030259721961548) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5167751181) (lf 954870333990141982) (lf 7674485122781442850828) (lf 5167751181)) (node (lf 65424633159703) (lf 774706002561171486) (lf 936857580050448454) (lf 65424633159703)) (node (lf 12691792317210438565960) (lf 7896071250339426730030) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140754200477940) (lf 1071941932593037320) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10671546515) (lf 963877534184423468) (lf 882783596854050830) (lf 10671546515)) (node (lf 4228309039) (lf 9298113863140357341214) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 1135006070465986612) (lf 141302345490641) (lf 141302345490641)) (node (lf 3318163) (lf 1130493676355878932) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 1008906383028650038) (lf 7674584207470803320854) (lf 125906229502117)) (node (lf 44535120453641) (lf 109962437705800) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 954868679756578880) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 1130533259983028262) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3228023) (lf 138005219033192) (lf 1105927)) (node (lf 1071961176664227982) (lf 1135023665269669972) (lf 140748629147686) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 1008900880974053420) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205941) (lf 139654620758094) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 96217938911367) (lf 95668787241006) (lf 7231871351402665394188) (lf 96217938911367)) (node (lf 1405158271937331252) (lf 9371729702649489375262) (lf 1153055658313941062) (lf 1405158271937331252)) (node (lf 1827019) (lf 1008901980485681198) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675216444) (lf 747682759690207244) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1237141) (lf 95668450983982) (lf 1098956382189322254) (lf 1237141)) (node (lf 1581121) (lf 900814494748966956) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1144050656874577972) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 1130537656821645332) (lf 3457297) (lf 3457297))) (node (node (lf 127005338443943) (lf 954868685058244672) (lf 140747555143702) (lf 127005338443943)) (node (lf 114912455614601) (lf 16644374606) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 9371900858127027437632) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 1130512371275055172) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 6124958618387998687240) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 1135030259721961539) (lf 1098992666072973368) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 9298122878036193493036) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975162455) (lf 1144050659827368032) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1225023080049508360) (lf 116559508168788) (lf 1153030365653811212) (lf 1225023080049508360)) (node (lf 1564827) (lf 9297978755151535980574) (lf 140753863868504) (lf 1564827)) (node (lf 761941) (lf 9298122879135705120814) (lf 761941) (lf 761941)) (node (lf 9445881521099734106334) (lf 1130534357749841932) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671546511) (lf 1144009973803499566) (lf 747678907909849108) (lf 10671546511)) (node (lf 97926681115943860034904130) (lf 1008901985317683246) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 100060793241654) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 1130538756467507222) (lf 3359007) (lf 3359007))) (node (node (lf 92919873962120) (lf 1144019866924638272) (lf 1098960780235833366) (lf 92919873962120)) (node (lf 59928820162629) (lf 139654621102206) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 1144024264971223112) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424597) (lf 140754334285892) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 114357464399952) (lf 1335431)) (node (lf 7315234853) (lf 123156241842252) (lf 9076689887159191650340) (lf 7315234853)) (node (lf 100948774286038799349235726) (lf 8264952087519248678956) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753462198480) (lf 16643637324) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 9597722763) (lf 864777994370547742) (lf 1153030365385375752) (lf 9597722763)) (node (lf 846776247694688404) (lf 92369580572702) (lf 1153035866970128452) (lf 846776247694688404)) (node (lf 122609976533143) (lf 819750794793762862) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310323383) (lf 1130511267736879112) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117110136283269) (lf 900827139401121836) (lf 6125057700878335901710) (lf 117110136283269)) (node (lf 12953559221) (lf 1008893184392658974) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 9371810779537410097204) (lf 17114603743) (lf 17114603743)) (node (lf 141304224555201) (lf 85221681463310) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1351717) (lf 864791194952532022) (lf 1153035863748902932) (lf 1351717)) (node (lf 1035945575462789314) (lf 1135007172930797622) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 9371954895824997842998) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 140754334023716) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 138004682096728) (lf 4630683653)) (node (lf 7449468967) (lf 123158389325902) (lf 91266444886054) (lf 7449468967)) (node (lf 1728595) (lf 8265006130714777223212) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1144052852273938508) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11543879818) (lf 1008895937332641822) (lf 1152999579327774732) (lf 11543879818)) (node (lf 93696104730988573316399126) (lf 1116987276191432734) (lf 9076734941847163109446) (lf 93696104730988573316399126)) (node (lf 1549291054346960968) (lf 9371810776238875213870) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2056315) (lf 1107970729612066824) (lf 2056315) (lf 2056315))) (node (node (lf 12282224791) (lf 136350985904172) (lf 7674728318260832927758) (lf 12282224791)) (node (lf 8523341871) (lf 9298122870339612098590) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 1008905279020580916) (lf 15101305041) (lf 15101305041)) (node (lf 3449251) (lf 1130511268542185492) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113757855906) (lf 1135007169977540662) (lf 9076536757075279380502) (lf 8412526040113757855906)) (node (lf 48933703852101) (lf 136352864993352) (lf 48933703852101) (lf 48933703852101)) (node (lf 1621353597059760200) (lf 1135012667535753280) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408193) (lf 140754334040102) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3342711) (lf 1130537662727225452) (lf 4764803079)) (node (lf 532527) (lf 1144030866671910996) (lf 936856480001851448) (lf 532527)) (node (lf 64327135043605) (lf 954857684640317484) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 1117015867118059604) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 95668115988618) (lf 105564391891008) (lf 1153012773467504652) (lf 95668115988618)) (node (lf 171528109367348) (lf 810734799580200990) (lf 1098992666073038928) (lf 171528109367348)) (node (lf 2056403) (lf 954858784151945262) (lf 2056403) (lf 2056403)) (node (lf 139104664527037) (lf 891797947766325260) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10067542152) (lf 95662746656814) (lf 6051207677487115059220) (lf 10067542152)) (node (lf 565315) (lf 963864889532268588) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 864791189248278582) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 1130494776001740822) (lf 3293461) (lf 3293461))) (node (node (lf 100617059360903) (lf 963875879145463872) (lf 1153029266813255702) (lf 100617059360903)) (node (lf 936859236700815496) (lf 1008922876038611028) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792233005) (lf 9371909865326282195008) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195211) (lf 107760394633284) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 7674485120582419595272) (lf 13356032135)) (node (lf 64324987412501) (lf 138555109433468) (lf 134148203937848) (lf 64324987412501)) (node (lf 48934106587207) (lf 9371954890327439704108) (lf 48934106587207) (lf 48934106587207)) (node (lf 13798732086116386258998) (lf 129752774959212) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12013723795) (lf 117660831776854) (lf 9076734909961325903884) (lf 12013723795)) (node (lf 2056371) (lf 864777995108745246) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 9371954891426951331886) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 140746884603916) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966841503) (lf 900818886352863267) (lf 891794094777892884) (lf 14966841503)) (node (lf 125908377215173) (lf 819754099502661684) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 136351656280118) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 882795697320525860) (lf 3490079) (lf 3490079))) (node (node (lf 3154485291) (lf 109956397858883) (lf 9076897045045469675542) (lf 3154485291)) (node (lf 59928551661581) (lf 7084333445201925619756) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503516619794991923246) (lf 1144024264971239496) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3424599) (lf 108859906261062) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 1130533262130511942) (lf 286725)) (node (lf 15772000427) (lf 1008916280780783688) (lf 747687705076613156) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 8264925065921484406828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718383) (lf 1117010368754532424) (lf 17114718383) (lf 17114718383))) (node (node (lf 13490004103) (lf 107213659291678) (lf 7674584199774221926408) (lf 13490004103)) (node (lf 93089501971846011145191444) (lf 139654621323390) (lf 7674737355146901635140) (lf 93089501971846011145191444)) (node (lf 48934106488855) (lf 7084360467899201519662) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775538359) (lf 698139315229851656) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3556941843) (lf 138549740724348) (lf 140746884317196) (lf 3556941843)) (node (lf 1548349) (lf 9371810767442782191646) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 819754093328646196) (lf 6510338135) (lf 6510338135)) (node (lf 17249067257) (lf 747682759824424974) (lf 17249067257) (lf 17249067257))) (node (node (lf 1843393) (lf 963877534721294388) (lf 7305793440084505690132) (lf 1843393)) (node (lf 8412670170696942895236) (lf 954862088324022324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 136351656296502) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 90170356072484) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3228003) (lf 1130533262801600592) (lf 1335443)) (node (lf 130304812884133) (lf 138549404860492) (lf 9076734923155465437220) (lf 130304812884133)) (node (lf 44535523156041) (lf 7379517379178834346028) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662547) (lf 1135023662652096588) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 86866519416862) (lf 140746615881736) (lf 13624500363)) (node (lf 1098981675319459988) (lf 1134999475678314526) (lf 1107993268392230980) (lf 1098981675319459988)) (node (lf 1108003719927611542) (lf 1116992774823395374) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372063017957968232630) (lf 85221278679048) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47830836371463) (lf 94563235029036) (lf 738668410120208398) (lf 47830836371463)) (node (lf 16980091053) (lf 963857187447881758) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 1117002670830846004) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1130534357884059662) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 107214598144054) (lf 140747421188116) (lf 99517413531813)) (node (lf 1646665) (lf 954868685393788992) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 7822320312737077985344) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 1130512369261789222) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3260783) (lf 17181925464) (lf 13221568645)) (node (lf 131403384971407) (lf 139646433083459) (lf 891803992664358950) (lf 131403384971407)) (node (lf 14295916691) (lf 900814488709169196) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576213) (lf 136353803845710) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301723147) (lf 1134993975838007326) (lf 1153002877862707212) (lf 5301723147)) (node (lf 855784546461073558) (lf 7379481342685233922078) (lf 1098987168514900038) (lf 855784546461073558)) (node (lf 12765696389844770111562) (lf 8265042160611307880494) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2072827) (lf 698136016963354636) (lf 2072827) (lf 2072827))) (node (node (lf 100615985488019) (lf 1144021519279570988) (lf 891790797451083790) (lf 100615985488019)) (node (lf 17114341567) (lf 1135043456143425566) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 8265105214304626065460) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 137998642118676) (lf 3178761) (lf 3178761))) (node (node (lf 10846928735012479320070) (lf 900827140743299136) (lf 8707610882799672016918) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 117659019165772) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 136352327385152) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 16845176888) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 140754334695542) (lf 4764917767)) (node (lf 7717969971) (lf 1135024762163740739) (lf 108857557303352) (lf 7717969971)) (node (lf 117112149942421) (lf 1144008871808450604) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150688575524852891828) (lf 1117015867252277334) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5435940877) (lf 109964250382408) (lf 882782499758440460) (lf 5435940877)) (node (lf 1564861) (lf 9371756724247253647390) (lf 1153056758496673872) (lf 1564861)) (node (lf 1810525) (lf 1144009971320078382) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 76974069055500) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 156136825651220) (lf 1008901984982138926) (lf 675621314945531924) (lf 156136825651220)) (node (lf 1630403) (lf 810743601713020974) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 9371810780636921724982) (lf 1925315) (lf 1925315)) (node (lf 3326231) (lf 137998776336406) (lf 3326231) (lf 3326231))) (node (node (lf 8486285992611741450374) (lf 136352328081472) (lf 9002902903167637831702) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 136353804517462) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 1144050657679884352) (lf 16980484325) (lf 16980484325)) (node (lf 3539277) (lf 1130533261996294212) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 1107994370387132486) (lf 1106053)) (node (lf 8633859947400709554314) (lf 5235114051) (lf 7305793448880598712356) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 6715425585324827770924) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936173) (lf 9298167929425630068808) (lf 17248936173) (lf 17248936173))) (node (node (lf 900812293645844612) (lf 783715955963707422) (lf 7674728314962298044424) (lf 900812293645844612)) (node (lf 99517816152213) (lf 774711505488019486) (lf 8781541999571487998020) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 7822230230848925761582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775440087) (lf 738675560167014408) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10182981059645083369476) (lf 783720904101576748) (lf 6051198666989325418510) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 8265042151815214858270) (lf 8389140541) (lf 8389140541)) (node (lf 6376054863) (lf 864790089602433076) (lf 6376054863) (lf 6376054863)) (node (lf 17249067201) (lf 1130511268139532302) (lf 17249067201) (lf 17249067201))) (node (node (lf 319523) (lf 136351521865763) (lf 891794095985967124) (lf 319523)) (node (lf 98531217821735768226848834) (lf 1144013272673927220) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547845) (lf 9298113876334496874550) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 1062939682415673380) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1130538760359821392) (lf 1409359877)) (node (lf 1062944631225090188) (lf 139646433067075) (lf 1107975676206186532) (lf 1062944631225090188)) (node (lf 6510223439) (lf 1116992774689177644) (lf 6510223439) (lf 6510223439)) (node (lf 16309182643) (lf 1135024762163740748) (lf 16309182643) (lf 16309182643))) (node (node (lf 5167489029) (lf 107212987547678) (lf 639588116658765836) (lf 5167489029)) (node (lf 65424767508519) (lf 7084324430306089467934) (lf 1098986069003403332) (lf 65424767508519)) (node (lf 48934106603593) (lf 864786791067549742) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956300021) (lf 137997836943368) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10256777044238822162438) (lf 954870334929666092) (lf 747675609374965774) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 1144001175227056158) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 963869282075770932) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260675) (lf 140754333843470) (lf 3260675) (lf 3260675))) (node (node (lf 125906229469349) (lf 954863182198366262) (lf 1153055654958497812) (lf 125906229469349)) (node (lf 40136939708425) (lf 1135012670488936512) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 9298059838636526469184) (lf 16040911047) (lf 16040911047)) (node (lf 3309881) (lf 91269867831334) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 138004682096744) (lf 11074183301)) (node (lf 1071961176664260774) (lf 1008922871206674499) (lf 91266445148198) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 94563235102764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 1135030259721961550) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5301985295) (lf 1144021518340046878) (lf 738667310608580620) (lf 5301985295)) (node (lf 1107989974220062870) (lf 8264925058224903012382) (lf 1098987168515031110) (lf 1107989974220062870)) (node (lf 2056413) (lf 95662746730542) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 698140415009931276) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532423) (lf 864786790463569966) (lf 1153035863346249742) (lf 118208171532423)) (node (lf 12819226783) (lf 810742502201393196) (lf 12819226783) (lf 12819226783)) (node (lf 942147) (lf 9298167918430513791028) (lf 942147) (lf 942147)) (node (lf 3326217) (lf 1130533258775068692) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952352403462) (lf 105564055650368) (lf 82470351863830) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 139649252048972) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 8265096213702441074752) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 138005219033144) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 630578721601978376) (lf 11208302727)) (node (lf 16308936883) (lf 136354475016259) (lf 1107994367903711288) (lf 16308936883)) (node (lf 1098999269653364932) (lf 9371900847131911159852) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975260759) (lf 1144050659156279382) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5435924489) (lf 11275624526) (lf 891789697939456012) (lf 5435924489)) (node (lf 2056381) (lf 7822239229252087496734) (lf 17180721240) (lf 2056381)) (node (lf 794717) (lf 9371900848231422787630) (lf 794717) (lf 794717)) (node (lf 14093884496544365527102) (lf 1062934733606715404) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1288081172555022350) (lf 1135002774548742190) (lf 738671708655091732) (lf 1288081172555022350)) (node (lf 46734412161093) (lf 95668786528302) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 1117002670965063734) (lf 1597603) (lf 1597603)) (node (lf 3473693) (lf 1130534358420930582) (lf 3473693) (lf 3473693))) (node (node (lf 92919873962120) (lf 1135012667535679552) (lf 82470352125974) (lf 92919873962120)) (node (lf 59928551710789) (lf 1135030262674980960) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598572) (lf 1008916274136842312) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3244369) (lf 1130538759554515012) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 140750776918086) (lf 1597573)) (node (lf 59926403964965) (lf 116561319460940) (lf 891802892078989348) (lf 59926403964965)) (node (lf 61029271330887) (lf 810742496161595436) (lf 61029271330887) (lf 61029271330887)) (node (lf 140753462198480) (lf 9372081006510169096264) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 5033271307) (lf 819744752982736926) (lf 7674737322161552801800) (lf 5033271307)) (node (lf 134702859460773) (lf 864783498035593246) (lf 936856481612562500) (lf 134702859460773)) (node (lf 118211661586583) (lf 9371756733043346669614) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421687) (lf 85221278416904) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12147925125) (lf 878307491996762156) (lf 666610817155891214) (lf 12147925125)) (node (lf 499757) (lf 86866653708318) (lf 499757) (lf 499757)) (node (lf 6375989279) (lf 8265006135112823734324) (lf 6375989279) (lf 6375989279)) (node (lf 141304224751809) (lf 936833944174329870) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1368227) (lf 1144013272338382900) (lf 936830092259754004) (lf 1368227)) (node (lf 127008023060679) (lf 963870387090407478) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 9298122883533751631926) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 1130538757407031332) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 16845176920) (lf 2483134469)) (node (lf 1433647) (lf 117653516173379) (lf 882796790993584166) (lf 1433647)) (node (lf 12396644407632502292552) (lf 864785691690139692) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 68727329415221) (lf 1144037459110920268) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 94567463469188) (lf 963859941058854942) (lf 639588118806249484) (lf 94567463469188)) (node (lf 93694038668630720082395158) (lf 7822194193255813709854) (lf 936857581124190278) (lf 93694038668630720082395158)) (node (lf 12691792317210438565960) (lf 8265006131814288850990) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16712122612) (lf 1130534357481406472) (lf 16712122612) (lf 16712122612))) (node (node (lf 12282159251) (lf 1008900885470511148) (lf 936826793187803150) (lf 12282159251)) (node (lf 4228309023) (lf 9371900839435329765406) (lf 4228309023) (lf 4228309023)) (node (lf 15101321425) (lf 1144013269854945332) (lf 15101321425) (lf 15101321425)) (node (lf 3326211) (lf 1130494775867523092) (lf 3326211) (lf 3326211))) (node (node (lf 125905692565637) (lf 1008906378532118582) (lf 738672808166719510) (lf 125905692565637)) (node (lf 57730333745223) (lf 954873083440300104) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 963875879145537600) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 1071947981182058534) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 17181925480) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 1135023662652096579) (lf 1071947978162110502) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 136350985191468) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641074869) (lf 1144052852273938510) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 783713206178758790) (lf 107214062026798) (lf 7305658327697637818380) (lf 783713206178758790)) (node (lf 1405158271937331252) (lf 7084360459103108497438) (lf 114356189331536) (lf 1405158271937331252)) (node (lf 2056415) (lf 136351119409198) (lf 2056415) (lf 2056415)) (node (lf 14020088513050138345532) (lf 85221546852364) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10134659209) (lf 95662612439086) (lf 140747018534926) (lf 10134659209)) (node (lf 1441187619047702584) (lf 94569274900524) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 9372080995515052818484) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 1130538756333289492) (lf 3522833) (lf 3522833))) (node (node (lf 100616656707719) (lf 954868679756505152) (lf 7305793441184017317910) (lf 100616656707719)) (node (lf 114912455598217) (lf 138549740404814) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478797) (lf 8265105220901695832128) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260743) (lf 936856485035114564) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 639585917635510280) (lf 13355835527)) (node (lf 1482805) (lf 1135030264486920288) (lf 6980042808) (lf 1482805)) (node (lf 9003002017000365523092) (lf 9371909854331165917228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975162423) (lf 9372081019704308629600) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1204243) (lf 116559507521603) (lf 936825694213242892) (lf 1204243)) (node (lf 2056383) (lf 9371765731446508404766) (lf 140753863868520) (lf 2056383)) (node (lf 8389369933) (lf 9371909855430677545006) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106302) (lf 1130537656284774412) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966579351) (lf 878301994975412276) (lf 747678908983590932) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 136351120162862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 954863182198439990) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 140754333909014) (lf 3408159) (lf 3408159))) (node (node (lf 11342758024) (lf 1144021520621748288) (lf 140747555405846) (lf 11342758024)) (node (lf 44535388872717) (lf 1144052855092527228) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 1008916274136858696) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539285) (lf 936857584546742342) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 138002668650576) (lf 1597575)) (node (lf 7315234829) (lf 123151745384515) (lf 936838888352776228) (lf 7315234829)) (node (lf 100949364644900102929465358) (lf 1116991675177533484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17181819088) (lf 138546787237964) (lf 17181819088) (lf 17181819088))) (node (node (lf 11476770955) (lf 878307491057238046) (lf 936823495189987336) (lf 11476770955)) (node (lf 1098981675319574692) (lf 954855490583167006) (lf 107759119564868) (lf 1098981675319574692)) (node (lf 135804116066455) (lf 819750794927980590) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 891797947497889800) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 954862087049461892) (lf 94568939356204) (lf 738668407972724750) (lf 954862087049461892)) (node (lf 12953559213) (lf 136350045667358) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 900818886621462580) (lf 15101321375) (lf 15101321375)) (node (lf 17249018081) (lf 137998239596558) (lf 17249018081) (lf 17249018081))) (node (node (lf 10773132750418740527108) (lf 864791188510081078) (lf 81370840498196) (lf 10773132750418740527108)) (node (lf 963880284776317062) (lf 1144014372185554998) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1144050657008795702) (lf 7047274535) (lf 7047274535)) (node (lf 3195187) (lf 137999849816102) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 138005084799064) (lf 4630814725)) (node (lf 7449468943) (lf 16643637315) (lf 7305793449980110340134) (lf 7449468943)) (node (lf 5839167571) (lf 1116998272247398444) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 136353669611598) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 94567463469188) (lf 1008893184392585246) (lf 6051198665889813790732) (lf 94567463469188)) (node (lf 135801968418983) (lf 9297933719155262193694) (lf 1153035867104346182) (lf 135801968418983)) (node (lf 778333) (lf 900815588086579246) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 1130538755527983112) (lf 1024123) (lf 1024123))) (node (node (lf 14429708439) (lf 1135001675037114412) (lf 882783598196326414) (lf 14429708439)) (node (lf 8523341855) (lf 9371909846634584522782) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 136351522078772) (lf 17248821469) (lf 17248821469)) (node (lf 3482023) (lf 891797948303196180) (lf 3482023) (lf 3482023))) (node (node (lf 8412490009117514285188) (lf 1144014371850010678) (lf 747680005273993238) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 1135017068535447624) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 1144019866924712000) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3440961) (lf 138001863180344) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 140753327054956) (lf 1543626759)) (node (lf 532525) (lf 1008923970718318659) (lf 107758045659192) (lf 532525)) (node (lf 102762974726248130400632900) (lf 963864884029276204) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705544077493) (lf 9298167936022699835476) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 95668115988614) (lf 107215269986368) (lf 882782497342423052) (lf 95668115988614)) (node (lf 516157) (lf 7822230222052832739358) (lf 1107999865461997648) (lf 516157)) (node (lf 1728667) (lf 963865983540903982) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131228) (lf 1130512367516958732) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302683) (lf 107214061289518) (lf 6124994653782087483412) (lf 1302683)) (node (lf 581699) (lf 1008900885806055468) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 7822284278442500816950) (lf 1990887) (lf 1990887)) (node (lf 3162391) (lf 137998776074262) (lf 3162391) (lf 3162391))) (node (node (lf 127005875364007) (lf 963877535526600768) (lf 7674737329858134196246) (lf 127005875364007)) (node (lf 110514207752328) (lf 136353670299732) (lf 110514207752328) (lf 110514207752328)) (node (lf 13429720636300764741676) (lf 1117015865775882304) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3293515) (lf 138001863344196) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 639585919782993928) (lf 7305658333200028598407)) (node (lf 31339638464533) (lf 138555109113923) (lf 135247849783352) (lf 31339638464533)) (node (lf 65426915254355) (lf 1135043457082949676) (lf 65426915254355) (lf 65426915254355)) (node (lf 13798700558169410289718) (lf 698134917183275016) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14161207443) (lf 123158389915744) (lf 1153035863212032012) (lf 14161207443)) (node (lf 1400987) (lf 7822284265248361283614) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1135043457217167406) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002361) (lf 698139315632504846) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8191210140077751713934) (lf 900827139937992756) (lf 936830091722686484) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 864790095776448564) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1135007169977614390) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 1130511269615927332) (lf 3522847) (lf 3522847))) (node (node (lf 7181017131) (lf 109964249645128) (lf 747687701855387684) (lf 7181017131)) (node (lf 100344827939109294114947140) (lf 783720898263105580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718443) (lf 1117009269242888264) (lf 17114718443) (lf 17114718443)) (node (lf 3178841) (lf 138001997561926) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 1071965573368102982) (lf 155655)) (node (lf 11745452171) (lf 136352865214536) (lf 891802890870915108) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 1116988376642601004) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 9298122893429356281928) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11342520453) (lf 774708756708950046) (lf 7674593206973476683784) (lf 11342520453)) (node (lf 93091568025198314593337380) (lf 1144052854756982908) (lf 891820484265033796) (lf 93091568025198314593337380)) (node (lf 65426915254295) (lf 7379508373079091216430) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204444672231) (lf 1130484879457419272) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5704425491) (lf 138551552704636) (lf 1107962482066784268) (lf 5704425491)) (node (lf 4362575925) (lf 900806791993557022) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 1116992775226048564) (lf 6510338127) (lf 6510338127)) (node (lf 141304358969569) (lf 1130494775464869902) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15033958558) (lf 1008905283517022260) (lf 7674728321559367811092) (lf 15033958558)) (node (lf 1026937276495052932) (lf 1008905283852566580) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 1135007169977630774) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 137999715860516) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3309923) (lf 1071971070926241872) (lf 1597587)) (node (lf 130303739076749) (lf 138546787221571) (lf 1153035864822644772) (lf 130303739076749)) (node (lf 53331750412365) (lf 819749695282135084) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 1144030862041055308) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 107212987531294) (lf 140746616012808) (lf 7453250302387237781643)) (node (lf 1499191) (lf 1144006674933071902) (lf 140750642413636) (lf 1499191)) (node (lf 1108007568553853078) (lf 9297978763947629002798) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 74775045799944) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47832447049751) (lf 107213927071788) (lf 738668411193950222) (lf 47832447049751)) (node (lf 1135012671898681516) (lf 1008893184392675358) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 12986944728738600517712) (lf 9298059832039456702516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 1130537656418992142) (lf 3187075) (lf 3187075))) (node (node (lf 95119098552453) (lf 100066497511478) (lf 1062930883168501780) (lf 95119098552453)) (node (lf 44535120453701) (lf 963875884648546368) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 7896107289032050409536) (lf 7986798631) (lf 7986798631)) (node (lf 3178809) (lf 936839992360697894) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 129752774836328) (lf 10000375941)) (node (lf 131404458746023) (lf 139651063988302) (lf 9002902911963730853926) (lf 131404458746023)) (node (lf 16309215443) (lf 7822320301741961707564) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 1135024762163740750) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080497671) (lf 1135014319085289502) (lf 675616916899020812) (lf 2080497671)) (node (lf 1107989974220161190) (lf 783713201681711134) (lf 140750776631366) (lf 1107989974220161190)) (node (lf 1827037) (lf 1117002670428192814) (lf 1827037) (lf 1827037)) (node (lf 2089211) (lf 698139315498287116) (lf 2089211) (lf 2089211))) (node (node (lf 118208171532435) (lf 810743601377476654) (lf 891790798524825614) (lf 118208171532435)) (node (lf 12819292335) (lf 1144050655398182942) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 1117010367412355124) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 85222084116500) (lf 3211529) (lf 3211529))) (node (node (lf 10847144912193109418018) (lf 105564055633984) (lf 882787994900561942) (lf 10847144912193109418018)) (node (lf 57730333810761) (lf 123156577386572) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960523) (lf 1135012667535769664) (lf 7449960523) (lf 7449960523)) (node (lf 3195205) (lf 138004547862584) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 5239505895649074839560) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 1135024766928781398) (lf 108858631045176) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 8265096202707324796972) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 9298167937122211463254) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 122889) (lf 11275624524) (lf 8707745985290935238668) (lf 122889)) (node (lf 1548467) (lf 7379517371482252951582) (lf 129749620686936) (lf 1548467)) (node (lf 6510321749) (lf 8265096203806836424750) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 137998105247756) (lf 2089087) (lf 2089087))) (node (node (lf 156136825651212) (lf 1008901980485607470) (lf 9002686729286012026900) (lf 156136825651212)) (node (lf 1663171) (lf 819750800967778350) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 900819986267308086) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 137998776467478) (lf 3375389) (lf 3375389))) (node (node (lf 8486322021408760414342) (lf 136352327295040) (lf 936831191771381782) (lf 8486322021408760414342)) (node (lf 99740291179273090748661770) (lf 1135024765116842070) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 9372081002112122585152) (lf 15906676909) (lf 15906676909)) (node (lf 3359055) (lf 1071964473856475204) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1107994368239648838) (lf 1138821)) (node (lf 1417261) (lf 13086867532) (lf 7674728330355460833316) (lf 1417261)) (node (lf 61028331806735) (lf 7084360466799689891884) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960209) (lf 9371954905720602493000) (lf 16040960209) (lf 16040960209))) (node (node (lf 1138699) (lf 783713201077731358) (lf 882780299661443080) (lf 1138699)) (node (lf 134702322573477) (lf 783718704742776862) (lf 9002902928456405270596) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 8264952088618760306734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775440055) (lf 1130493675550572552) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12147925139) (lf 878297596391964716) (lf 666610813934665742) (lf 12147925139)) (node (lf 4094074925) (lf 1117002669354450974) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 864790089736650804) (lf 8523604055) (lf 8523604055)) (node (lf 141304358772929) (lf 891797947900542990) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 352291) (lf 136351522775092) (lf 891794097059708948) (lf 352291)) (node (lf 98531217785703672605851654) (lf 864791195288076342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 9371900852629469298742) (lf 16443547813) (lf 16443547813)) (node (lf 3260711) (lf 1130533259848810532) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 140751448006736) (lf 2483101701)) (node (lf 1062952877763674252) (lf 139651063988300) (lf 140748494929956) (lf 1062952877763674252)) (node (lf 5436448841) (lf 9371765739143089799212) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 1144031961552699468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 368653) (lf 954852741804097566) (lf 7231763265011608305676) (lf 368653)) (node (lf 65424767508503) (lf 7379472335485979164702) (lf 140750642544708) (lf 65424767508503)) (node (lf 53332287348809) (lf 864786791201767470) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754200477940) (lf 1062934733338279944) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10256777044239291965446) (lf 963864884028997667) (lf 747675610448707598) (lf 10256777044239291965446)) (node (lf 4362592287) (lf 8265096195010743402526) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 1008905279020564532) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3285391) (lf 1130485979774369812) (lf 3285391) (lf 3285391))) (node (node (lf 125905424130181) (lf 954870335600754742) (lf 6125057705276382412822) (lf 125905424130181)) (node (lf 48933703852103) (lf 1144019869743693888) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 9371846814931498893376) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 137999850209318) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3195253) (lf 138005084799080) (lf 13221666949)) (node (lf 1071952929991475342) (lf 1008922877850550356) (lf 1062940778773020710) (lf 1071952929991475342)) (node (lf 1744981) (lf 954857684640301100) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 1144037459110920270) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43433863667727) (lf 94569275613228) (lf 8707601870102859120652) (lf 43433863667727)) (node (lf 9076653868811560468630) (lf 1116988375703076894) (lf 140750776762438) (lf 9076653868811560468630)) (node (lf 1810587) (lf 954858784151928878) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 738675560435449868) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118209782210711) (lf 878307492130979886) (lf 78072305614862) (lf 118209782210711)) (node (lf 17114325167) (lf 819749701456150572) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 9371954894725486215220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 1071941933398343700) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 105558351306816) (lf 1098960780235571222) (lf 100617059377319)) (node (lf 114912455614661) (lf 117659019165774) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 1117009268706017344) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 17181925432) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 1152998479547695112) (lf 13355786375)) (node (lf 12282388627) (lf 136354475827296) (lf 114355115524152) (lf 12282388627)) (node (lf 990909030104334484) (lf 8265105209906579554348) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975260727) (lf 9372081014206750490710) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 663565) (lf 13087604814) (lf 891789699013197836) (lf 663565)) (node (lf 1564851) (lf 8264961087021922041886) (lf 1071986461069115480) (lf 1564851)) (node (lf 6241820749) (lf 8265105211006091182126) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 1130533258238197772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1288081174635470870) (lf 1135002771931029550) (lf 738671709728833556) (lf 1288081174635470870)) (node (lf 55531042086981) (lf 95668786544686) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 9298059833138968330294) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 1130537656955863062) (lf 3490077) (lf 3490077))) (node (node (lf 11342758052) (lf 1135014321366990912) (lf 1062931982679998486) (lf 11342758052)) (node (lf 42336231399437) (lf 1144037461929738336) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 136352864239688) (lf 1957999) (lf 1957999)) (node (lf 3342673) (lf 140750642962500) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 140754334302278) (lf 1138823)) (node (lf 59926403964941) (lf 117653516156995) (lf 891802893152731172) (lf 59926403964941)) (node (lf 61028197523471) (lf 7822230229749414133804) (lf 61028197523471) (lf 61028197523471)) (node (lf 17181819116) (lf 116553870327884) (lf 17181819116) (lf 17181819116))) (node (node (lf 5033287691) (lf 819741998096760862) (lf 891787498916200456) (lf 5033287691)) (node (lf 134702859460757) (lf 900812295054622750) (lf 8707800059272789360708) (lf 134702859460757)) (node (lf 135804116164759) (lf 7084369475098456277038) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 137997836550152) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295408773) (lf 900814488306286627) (lf 6051207674188580175886) (lf 14295408773)) (node (lf 8389107757) (lf 954849988058906654) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 1116998272784269364) (lf 8523603999) (lf 8523603999)) (node (lf 17249050849) (lf 85221681332238) (lf 17249050849) (lf 17249050849))) (node (node (lf 1400995) (lf 1144013269854871604) (lf 936830093333495828) (lf 1400995)) (node (lf 118210990497927) (lf 1008906383364194358) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 1117015865104793654) (lf 7449944167) (lf 7449944167)) (node (lf 3326251) (lf 140748495478820) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 129752774836312) (lf 4630618117)) (node (lf 7449468971) (lf 117660831105102) (lf 891803990382542886) (lf 7449468971)) (node (lf 15101206729) (lf 7822284272944942678060) (lf 15101206729) (lf 15101206729)) (node (lf 68727329300565) (lf 138555109113932) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9463480452) (lf 963857187447791646) (lf 639588119879991308) (lf 9463480452)) (node (lf 93696104730989123407855654) (lf 7895981169550786134046) (lf 8707800060372300988486) (lf 93696104730989123407855654)) (node (lf 1549287205854937160) (lf 1116998272381616174) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 17181909238) (lf 1098963530357309448) (lf 17181909238) (lf 17181909238))) (node (node (lf 14429642899) (lf 1008900880973979692) (lf 78071231610894) (lf 14429642899)) (node (lf 8523341879) (lf 8265105202209998159902) (lf 8523341879) (lf 8523341879)) (node (lf 17248821471) (lf 954862082686828596) (lf 17248821471) (lf 17248821471)) (node (lf 3350935) (lf 137998641856532) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436549) (lf 136351656992822) (lf 738672809240461334) (lf 125906229436549)) (node (lf 48933166964745) (lf 963880282695057480) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353597059760200) (lf 1008911876090331200) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3350935) (lf 1130537658029604902) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3277175) (lf 1071986464089030764) (lf 1543577607)) (node (lf 4362461229) (lf 1144030864524427348) (lf 1098969576328986662) (lf 4362461229)) (node (lf 48933972254741) (lf 1135001672419475500) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461525) (lf 8265105231896812109908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86871016292486) (lf 98967322124340) (lf 747674509863337996) (lf 86871016292486)) (node (lf 171527639580724) (lf 7379508364282998194206) (lf 1062963868517204048) (lf 171527639580724)) (node (lf 1826971) (lf 1135002771931103278) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 882790748511567884) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237129) (lf 107214061273134) (lf 140747018665998) (lf 1237129)) (node (lf 17248559295) (lf 94569274916908) (lf 17248559295) (lf 17248559295)) (node (lf 1876163) (lf 7379562420672666271798) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 140754333892628) (lf 3195157) (lf 3195157))) (node (node (lf 127005875314855) (lf 954870336271843392) (lf 882787996242837526) (lf 127005875314855)) (node (lf 114362699792580) (lf 139649252048974) (lf 114362699792580) (lf 114362699792580)) (node (lf 68726792478765) (lf 1117010368217661504) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293511) (lf 1130517868833275972) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 7231763262812585050120) (lf 11208417415)) (node (lf 64325255864371) (lf 1144037461594194016) (lf 129749620555832) (lf 64325255864371)) (node (lf 1098999269653250196) (lf 1117015864433705004) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975031351) (lf 1144052860461236348) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675923) (lf 116561320149076) (lf 936825695286984716) (lf 1543675923)) (node (lf 1466539) (lf 7379562407478526738462) (lf 1153056760912593012) (lf 1466539)) (node (lf 761933) (lf 1117015864567922734) (lf 761933) (lf 761933)) (node (lf 9445881521099733975230) (lf 1130538755796418572) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12819095695) (lf 864790095440904244) (lf 9002758786880050085908) (lf 12819095695)) (node (lf 97926681115941660810297348) (lf 1135002774884286510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 963870381587398710) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 1130494776941264932) (lf 3440927) (lf 3440927))) (node (node (lf 11342741640) (lf 109956263641155) (lf 1062931982680129558) (lf 11342741640)) (node (lf 59928820162573) (lf 6641611587432091074604) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438094895) (lf 136352864256072) (lf 69826438094895) (lf 69826438094895)) (node (lf 3359063) (lf 1130517868967493702) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 114359612014672) (lf 1204363)) (node (lf 59926403915789) (lf 123158389325900) (lf 936838889426518052) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 9297969755648862617644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181802704) (lf 139646433083468) (lf 17181802704) (lf 17181802704))) (node (node (lf 13624254603) (lf 900809546275553310) (lf 936823496263729160) (lf 13624254603)) (node (lf 1098981675319574676) (lf 963862689837924382) (lf 1062957271447437380) (lf 1098981675319574676)) (node (lf 1108007568553951430) (lf 7822239238048180518958) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805189939383) (lf 1130512367248523272) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237015) (lf 94563100811308) (lf 7231862345302922264590) (lf 1237015)) (node (lf 16980123837) (lf 1134993975838081054) (lf 16980123837) (lf 16980123837)) (node (lf 17114587351) (lf 900818886755680308) (lf 17114587351) (lf 17114587351)) (node (lf 17249018049) (lf 1062934733740933134) (lf 17249018049) (lf 17249018049))) (node (node (lf 10773348927599370608674) (lf 878307492667850806) (lf 1062930883168370708) (lf 10773348927599370608674)) (node (lf 1035937878814244998) (lf 900825489865244736) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 9372080996614564446262) (lf 7986864231) (lf 7986864231)) (node (lf 3391797) (lf 882796796832153638) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 138005219033176) (lf 9463472261)) (node (lf 61026049810471) (lf 138549404860494) (lf 882796792335859750) (lf 61026049810471)) (node (lf 7718215763) (lf 9298023798844391161900) (lf 7718215763) (lf 7718215763)) (node (lf 139104933028083) (lf 1135023662652096590) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11543879812) (lf 136350381883422) (lf 666609714423037964) (lf 11543879812)) (node (lf 135801968418967) (lf 9371720695450234617886) (lf 108858631192646) (lf 135801968418967)) (node (lf 761931) (lf 900815588220796974) (lf 761931) (lf 761931)) (node (lf 1040507) (lf 140747891343368) (lf 1040507) (lf 1040507))) (node (node (lf 12282159239) (lf 1135014320024813612) (lf 882783599270068238) (lf 12282159239)) (node (lf 12953575607) (lf 1117015863494180894) (lf 12953575607) (lf 12953575607)) (node (lf 17248821457) (lf 1135006070466002996) (lf 17248821457) (lf 17248821457)) (node (lf 3514795) (lf 1130512368053829652) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 1144021519950659638) (lf 7305658333195195957270) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 1144024267790205000) (lf 44535120437257) (lf 44535120437257)) (node (lf 197919140266056) (lf 954868679756595264) (lf 197919140266056) (lf 197919140266056)) (node (lf 3506497) (lf 138001997414456) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 140754334613612) (lf 2617368583)) (node (lf 167130062766124) (lf 1008923977362178134) (lf 107759119401016) (lf 167130062766124)) (node (lf 102762089264516544363790356) (lf 1008900880974069804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618513108) (lf 1135043459767304276) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 783713206178758790) (lf 109962437656611) (lf 7305793435686459179020) (lf 783713206178758790)) (node (lf 1007677) (lf 8264952079822667284510) (lf 140751447720016) (lf 1007677)) (node (lf 2056395) (lf 1008901980485697582) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 936833944040112140) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269907) (lf 954858789453594670) (lf 675621311724306452) (lf 1269907)) (node (lf 614467) (lf 136350985945132) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 8265006136212335362102) (lf 1892547) (lf 1892547)) (node (lf 3211543) (lf 1130511268676403222) (lf 3211543) (lf 3211543))) (node (node (lf 127005338427527) (lf 1008911880586788928) (lf 891795195497594902) (lf 127005338427527)) (node (lf 114362699792520) (lf 1135023665605214292) (lf 114362699792520) (lf 114362699792520)) (node (lf 16980484331) (lf 9298167925027583557696) (lf 16980484331) (lf 16980484331)) (node (lf 3375437) (lf 107762542248004) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122313) (lf 16644333635) (lf 639585920856735752) (lf 1122313)) (node (lf 64325255864357) (lf 138555109695612) (lf 17180590136) (lf 64325255864357)) (node (lf 48934106587159) (lf 1144050656337707052) (lf 48934106587159) (lf 48934106587159)) (node (lf 13798732086115580952630) (lf 1130480481410842632) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14161436819) (lf 16644374563) (lf 76972793987084) (lf 14161436819)) (node (lf 2056363) (lf 7896071241543333707806) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 1144050656471924782) (lf 16980353237) (lf 16980353237)) (node (lf 17249067261) (lf 698140415144149006) (lf 17249067261) (lf 17249067261))) (node (node (lf 1581215) (lf 98961147322420) (lf 81369766494228) (lf 1581215)) (node (lf 1026937276696404162) (lf 900818892795478068) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693605) (lf 1144014369366573110) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 891802896575283236) (lf 3178789) (lf 3178789))) (node (node (lf 90068884478223274941366282) (lf 954873077803057219) (lf 7305658340891777351716) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 783720898397323308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 9298113886230101524552) (lf 16040943791) (lf 16040943791)) (node (lf 3211609) (lf 108862053875782) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p37444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51be0c685a9039551b611a80dea8d71f5ca3181c8a8d30924910546786ba16942418390a88b013c0ad5437a88a1e4a3d3c2ab05021e9ca1b54658b3a0aaca1b93e728c1518e4098790a8c315cc2de545f8ac6182aa2dd45b0b7951762de838f28b74f644155459847607229eec35b0b0211541bb44a786ca0f449ee44a5894a1344253545780f64ddaa2ac4410945514e311858d0add51460ac916aa89f115c1bb544da882510ea21812c8f830d8c3e0544b80ae04b40018080a893011ca015447856650daa22c7b7106a16e2a21d42f0fa951062d2848b072150fea13805b106650f6040874b90261d2a166c5b100de0e82165c2cb05de0b32a1dc03f28294f460c593d0a873197c1368662a86f0634a1a53ef831a07249f78080a86b167403181ca87370d941cd5433831a03dc15581cb025a50c63c7942f908e1d82a16c075073d0a960d5811b05430a9417382a0a6bb01ec9ae542b827a148425143098612346418b8c0e86130c341838309183d50a626684c706961bda334c68b0e65198e33485550cc5509e2cd85bca84b1ab491354238b220702232c46509c550863118660a83f188c2c68660a83b182c30c541b868e0b12a0cc7b7106906860c58035043e0682a0bc6232811505604d80b8a8271b1c36287228d534cdc181862b04e51a96352855d0d5150460ca81e98b6607a2a07c34126e5503606c8203013608c2a05c36309f60e1a3dac2e30f861ed243bc8770f4b21743d254098b561bc43515407845608cc10180b6a80b1a8c35082c30941500e04d80b6a803058405b4443888618ba9ffc7d3109f218442753fd8136035a9fdc197040600a29fcc2ad03954fde2d4838f86ba0e3a9fac35d00ce0e429f9c26906054fc60ca85af0add4fbe06e87448f031e044308746a7db20bc3cdc8550f354fae2dd93e983924f9e06e882aa7cb1f4442f8744a72300649c853e387960ec474f53e18402092a9efcfcb04fa3d4a3f9c85d0fe54f76022838490cb15bc364862909c51ce64328739102e14aa367c4eb0d9d0dd61ad8374a7b70d741c653d990be1f429ebc2ad17214f560c581a08da31af436846258d9218929e9c35b0aee0ef41ba46258c4a138a9e8c27d0af200e40d153cf8aee0f042de47a785ae1e2c42f87a6a79b196c37053cb87ca13a41ff53c9827a14840be40bf8a460d4437c40bb8176003c05f53c78d8e147c34e86f6a78b0ce40678170a787195c322856ea77f0c5c2ed86d48e1f206c40e87be8dc71b1c1a2851b0e1e1bdc2d5831f09fa1b8c2e493b4880f146c9df4401880212fc20353c18d8a13fc32686e4a77f1b1c38793bd868a1be29ddc48f27731cec3bb53b78a5611640b253b58d8a1b8437186230b0e15ba395c04f07011ca6005872b0e514ece2e683ea874701e41d153b18d8e1a0437b84d10c5d4ebe29686ed275b21c440a43a386ca12742d883a2a7570d3c37d47ab8b2e16fa3adc57903411cce1a586f488cf1ccc3ad446388c6119c271472f8a4a061a393c7a70f561c9c3978851106219f42a285bca723007c06b4009801200049c853a984e20c0a9d3c6550d694e963c487a8a74720c422788018e5e200425b46fb8d8e1bea9d0c8470f554e7e1b1819300a200a29cec589070d4e6e9cc85bca69b001c000934c8eaf21843ab483f90be20fa792c31b030d3c8e7928f2309c54e663c4882ca72f164402883828f9b204c3e653958b5a0e8a9a6c10d269a12da9c9c7ff0f1321843c047378e6e1e22053c161014d4e462bb85bd268e0dda9c7c831271b211c400538b8146035a9c4c2811a850e761b2839ca70f0d941cf53858b5a4df62da824ca6ef0d949be4627851e163c31386668ee74ddc3b953838bde09429c0c41b10f31cf43bc47438e861dca367c6bd0d9d1fae43c87eaa6ff1b1c0f485af0b661bea9bec5b5073d4dee2d981e6a6f306540f4537790e620529bac111022e00a29b9c20104a14dc61b283a2a6df4d5c296536d86ca4dae2da83a2a6d306542da81e8a6cf05fc6ef47598e5e1d6408647e790e61f9a9b2c8470eb120e642a8838a6c7188c32f534da69a1d5a9b0c6c50dc54d7e43087c6a6bb16d40f3535b902a1fde43987f6a6b31da440b473d8e7a1faa3a1c743102a14b29abd30f102d1cee39d87faa6ab1f344098786a6a70c7499a5351896e4d3e3e3934d90c21ffa9a5c7a110ba1daa37ac6c70de94d262de93478f8e2184416534582ba058406b534386620cec65548698f42217443453418402093299fc5510d454cf639f886ca67702a42e99334a67316ac3515337832e06641815335840208ba999c78b10be1f12998c2e904994c5635e9314a65f01a4046800f01ad4cb698c8354a6571eec3b4c8670ed14ca60d29327864208a2992c30d0612312a3cfc8670f3d4c8e1b3836909c54c86081863108e14c7e134931d84020c84181531b89f2059298cd30f0f754c5e196832b19314c5627c86d28f8316341c240dd90be1e2a06dc0db002e03723a0c7410f81208639388210a9d21e64268878a62711042385311835607ca987c86710c94c3603480d6a6171ee4984c8730ee54c1e43d877b903a1dea438c87310e14c16054822ea6070c84115530190e221cc3dc52ff8a0e142c594473f8e7e1dba97ec0af0162315297dc5070a594be6276830b02c914c6285832f02dd14be29884bd0a5d) (ReplayFast.packedGroup 6 0x4eca9b4c51527891cae1b1872aa6bb1b1c9de531586c64e72080c15f020118be364862e841b065c10646f38d8e1bca37bc6c70ded1be636386f883cb06540f241e3832a078a1f5c36707d507060c981c0837f064c0df41bb832606ea0dec193037907860ca81e087030d8c1c0438786c60e1a2e8c6cb0ba11b8636286e08dbf1b1436f46dd8d8a1b721d0c365074109ce0cc8272889b0da422641b9832606e20bec15d02f91b9636286e4a44f0c6498a438386c60e0a1bfc36306fd489603b937aa44316c4a6b521f86964f1a05fc6c7017d487603d9368a4270d8c9cb520f80c2019c88d51b385ee0bc4163438d8b360d74a2d838ca2d7110424f41e78cf6055c0f3512397ca1adc38f8ba68a8b04cc01444a78b6608ca1cfc3c1291908ce31186aa839716740c694770395079e33d854500da46cc0f38065242616d49c391b303ce0194909867b07a2483c90e83a50a8a017489185b500da0654045916b28d207920f3c67b0a8a01b40f384a70b6a0e7a116c22d05d208ca904c6910d6948061e89386906b018c0c69497286250d23c9c3c1289d151633d91b32402018c0f3921f0b3a482425383a5243a53341b292210cf5129e90e91b303ce0d9433d921f24121514900818d0b3a0aaca1a87930f6e201441a93cf0b7a483c2b883d1094e113c25b922188f2121c16692248a8b151433d937703cd216603793868a8b487c0f38195243a46cc33d808b07a24d7490782a706b6489c8b5922110b21514907867b0d5a056423994be90b306540f3867b241e0d6c9ae82a7243e48748d988590a8b48942cc84870a8a51428b5d21f0cf6165ca46945090b3487c90e91b303ce06549ae82a7241e15dc913835b0cf605648b58859294e188c23c8726a89b00eca27543380de4fae2d69386a6ef01bc9bb53e98b12527a98fc347263d1dbe3b782e3103a1eca9d5c17301a9488e3db879283cf19ec0ac81e68fa306343d5823b27d11c9e2d587268ec3063411d93ea870b147c9d541e7a2d6487c909859b241248740f39201294250ca0f3d213243e482490e83b522d6166c1ae867b032a01b4a5091b301ee1214a268391244a1f443ea85b310be211c3fe8761096e525c227845908ae0a9c911920f03ce16341b1804501160e12a50c1570cf550ce8d984852865523601d93cf268e513a3fdc4c50ff6123aa45d3f928ef4f9c2de537b832a0b0c9bd544d86ba51323b2c76502591fc643387f0a89f0d6c2bb944ea8d700c4040536b86ba539207ec62509c603f422650cb803e0472232c46908c942160c6824103910dde1ad83769f0706340e5485b831a1674a50478b86460c0a3a4c18d29820904a3547278de21a820f4c077032a0b0c0f446d98b0e1b6233dd085243a4dac23c948d2426487c1e68f83241207dc3a491b3093a489439387c724020164a3b93f90f261edc33d4727a4121d240a191b28cf716643938805106a216c25b84b90f56139c33d474988f25234909921f079a015c3a49201031a1674a3b81cb29161e2a3a4c479291a484c90f83cd032a4d741538749219645aa3a4c057272a1d24a4b548da43e0f341ae859b00b652341c854258aea509a9cac02d01014dae84290cb243e4874842942506ca0f348b5815b00f24dac03c802d06ca487c040874d0f6e20d43d59395244153962428390a84b4214909921f243a0f7c1e681f717762edc2428483236648940a9916b005a50fc2ba9425244551660c69458a6d701649b59200901713143fdc7fb10ba202aa71c07526e153862bb94df8b2e16eaa43c07b26d9432e0759487219553769a39426a9b716642dd5419a8321d32a46d21f07721f44a45c85f0e8a523404044998932522aa6cc7930a9e1edc414439f86ca0e7aa6bc36500f212741d054d580c650ca1cfc3a5073d19ee33d82d906624ebe28493aea9a711a40ad484390aa210aa68c21d0afa0feca4c54cf803e037aa66d43328a1212e2fd87930f6e212a3d7c8730f5e0b8a3a4c761108e1d22a65c0f72993115c01d810ca98f116425b54c58c461a82a58c4852961530e140845b021953062d08417071d52c61ae94b0a89b122c157944ca97f45ac904922305420a0422d8b84a96316a4a5894bd855651baa5dc35b0a8952e603185a72865216690e920f22d6115c9049223054211cc9c447c7832a4d7223bc691059511ce23984c908ed151622b803b096e1ffc401886110261f1c42c83770a8a19f2a4ec067293952de263849e8ecb1d943db8804a96b1a4425254b386c60e12a58d463072152be26c84d3093d52b617b824aa9570ba412554a98aaa1a82a53c03b08ae03dc1bb94a5825a528e3e2875d90be1d72a50c2ab0395527e1b1804b07055276a33946327f306349fc5477855a0aaca3b9224a9371f1c22b88610ffe12eaa4cc5c30bb9525e07b812ca92b157c2b08028a9270d74159944128de518ea3187d6a92305cc9fe548f8e8e0202a46c0eb219600b4a43916aa917124c2715489846a0362a43c04701ce500c8915485808e02daa41c6810add520602d9466a8ff0af4160830290472184411854ea8fb06540f3485190be2142424c7d70bf6204c4244003800604b2a3dc18d00b24fe62d393f8a8f30d6c01883768db3188c36c865ea8ef12748d954758ed21dd233fc209060519ee33f85470cf551ce01893dca8e306342d382b30395)) (q (ReplayFast.packedGroup 6 0x21a414455798dda1fac20e557785ee08aaabac2f1045555ce90990e6aae30d04128556f8cee1baa13cc2790f5d55a6ab483feaadb0c3c27780b302d3042c0b4556b82d255a63f1876caacf16c442c55658cd61baaab1c58f037555861f584e290d721ac3f18402aabf11c4236955d809e4efaaadc11f0cd60b22aacc1cf0495555e39e841aaaab1d4c3bc53e580b20edc2d4808127ca0e42a8ac5852a29554e22b803b26a20ddaaa8c0430379553ea90827f2749553601e952126aa4f72aa5c5a903911e2e332865f04d21e2a893c073224d533e0b98071299e0542aa4c07527d5160622d8580aa8f00c442655458e7a1f6a890c0732241550e2ce93ceaa8301240de419d84fa0672a59c591296554fe2c88051297554f60f2931f28f954ee026858f053206faa9cc04b0701126e24d9370aa6f15e4a8a55358b2201441c35533813e4dda106c5cf041954c62b185530cc954be2bc859727365452a59c051296554b600783eaa6db4db40d1552b879e527aa94c5772a5151a60279468aa530ddc1ba84ef087a100ca93c7e30fb551662d19458aa4b11e49b8552184fe5482a91c58506e954862c181a2aa3f046414f551d84d20b229d2d3a505ad4db69b6810ca9f7115ca7d53ab80e24eaaa8dc5b503c954661d885baaa2f4d241ba512980d2026c8945515806a08649ea5513807609f40d1551180c60aac7c1550f8b1e06faa86c03d0756068c9cc9426aa1709a41a382c8aa13131c251550786424cd2a82c1192625540e09b8100aa0300f42c294ff04fa1f3c39b81a2a9ff115c1bb54fd890a0ebc1c854fb8b0a4f549aa8376a97751f40f281bf263e06f2a45c591037d5226178822ea89b01141ea808ca88316440de5405a6d61214400c8010fa94f4e01d835b01ee2184a65536da6ca1e12916c2cb05562e528ddc59d288144ae24285a5055e52ea894c5a900ce0374a4481c8a24f0924892c5af26f144861248866a23b46ec242922ca23751349f7444b889618ac08051178b3620b4415935f27b24f4c214838ea21b446c036948b221a4db4890510da916446ca0283a50116449489391290b42055c88b8065090a4dac3ea942f00da0564886911d292e0a9c157947d0b6644aaa7cd4e527b5449e892808b00da0e942d7947d054e05640ab910d222e01942429497285e1f549b5859b224d4dae032936aa9ef205429554f5867e0d62a79c52b29e31e7440b54ef84d20a6aa76c5b303c953ae1388442a9d308242b7545d8d5a18342c9521b88d60e1a907c59b0aee517288fd21b2361446ea4591252916055c88b911b280a447c89085a9241e0e9424283910fb2488c408911ca23f0e941e89125224e447c2ce9423105a4d7c3e181592219539e1f993d2a9cb4e343ea54d789fa1b72a66c5ad26e1216e031885aa9831ecc3b3549ba9361f0aa5fc4fb08dd21ce02f8872a8835104a1654bd8c461ab439354b18aee072aa53c113020152862ba85bca7df00dc9f745818b020ddaa02d45b280a055ca459117224e4494890859b090a01941c893d9105616fa916c48b245946ee8da84832375524e24294d4a91b1f54a179496a80b079ca02948b81d2079a90dc485090e486a3f6c7ed0f9152062d494d48b830e0c1c0858d08e116fe2e085430b7d51be41585b6a8d311ac3e0545b80de0e72a29c6a70d420d24a28c52302f9513e7bf8f8109c551369a39422a8834f9ca11543fa84615dc01d882d26be0ddaa1ac59b071d50b602f8239284b16740e454238aee16ea3f7d2230fdd501689283c7224d4fdea3193c4a7df0fd49e953cd8d72188c35b53cb8aea17029dfc58907054ede1a382c690e74fdc2d4823910e54dfe15386aa90e71f6491181c890cf16bc0f24861a6ca002a425c5c31095217e42185fa874316d41d0485d89da4eda07ed32301f9215e2d9940490ab01649f7484d877250fa3b0c59d0ec11f462ce87d0908f1674a4547498b421d22414c0672961209e0ca937e904b0ed4a12481d86c6514a40dc0672925204e1ae94409023019ca5e475b83161d6a407c6bd277d1b8e36293cc880f1b8c203480d884e4f2a36bc6bd0dad067e0c5819e833b062c0ce41a38316068a1b9c35b06e50de61ad8378839b06340e641c5831a07121c8c35d072107260c681c8838f06340e346ef8d7e1bba375c6bf0dd51ba635f86e88da71af4369439386ba0e4a36ac6bd0da91bb635f86ec8f870f04a2646d98d5a1b623bec7c30ef91dc63e187708eab1f0c3aa47b1903a1ec23dbc81d10351cb63db872c8e6b1edc39a474d8f6e1d323cbc8130f2d1cc640987309007204c40147d790261f5a3b1c8130ec51f8e42687e28ea721343a947a190ba1e823cec8670f391e5643387948fc3219c3f047b390e61eca404c84710ad1fb642a87ec87cf21841f3426790c2099a0ffc86103fd1c9642f87248a9f20a42a74807904e153a3eec8250a9d131640884c48fb7203426247b3900e13123d8c80f09891e7640484c487cf1f6c1f347978fba0f9a171c7b305c51e563d882e284cf1e7413341ff8f2a07fa396c79703fd002e396800a8e4b1c9400547318e62002a39ac73500154fde2d48067081a0e3a9e4c5ad07354f1e03094c0a78b019ca3742cd86ca0b329dec3b729014ece1b2942ca73b064ca1144438d92110a0d0c57f03414e5e03393f6a6f705749e4537786ce) (q (ReplayFast.packedGroup 6 0x92406f483b90761f341ba505781ae09427a7cf4f00a201147464f4f9d32010c7bd492785fa0bcc493934504a13d1e28595fa924f249c7a7816102ba038c7a380d51d013d1e07589279e9e0bac17e822f07de249c7a396331cfa3b3c2bf802b27aa1e244168ee90b2e16ec1e68ee29e9f0bac17e822f07de249c7a396331e9e51b4762823d010e2d2a7a7c3ef008a0bac17e822f124e3d1cb19816102ba3d3c0d087831072534407180d51e153d3e022816102ba3dec1fd8bfd047a03547814f47ac663bc47a38f4f1d6601147f383fb16a93d3e0758ef09e8f3bc407580871d65249e1f782eb05fa08bc0af84cf09ba05849cf804d124e3f9c7788f4f07f608745aa81ab1826042c2378c4e924f05840af939f07de010c17582fd045e249cb1c816102ba08747a383fb17fa415c06f8fb4a0af2ff426b82f303ca16cc37d8c590bee3132493c04d008605840af939f005606acb1c89271e8f03ac74c4e7b879a3f62493c21d07f615f4a688c1310761f341ba837902163a141e28f4687df0bac17e822f02be05841f796350326066c73d8029124e415c10e95472c7e3ba282bc2fd05e63bb482b9647049a3ec411d89578166255a493c2eb05fa08bc490963b05d60bf4117816102be58d40c9802903360fbc1799547049a249ab1ac3ef05d60bf41179633124202c4b1a8ee8ac7702c47764927ac7a05840ae80df02be05847da819500520d8c4935633ac6658ec7765633843208747c64fb5ac6608f411c8fb4ac67138426b84cf09ba3c1411d8f22a8db05840ae80de9cf7057c0b0946c87df0fbc17582fd045e59040af81611cf6086c10e8ecf03264e7c01483651db6592cb218edf141e1034b19564b843a3b4c17e82f3268a092c762964b0472176c4ab564b9da60bf417582f3099e092c76282390c224d844b8546d837a064c2ab80289cf70bac17e822f2c820fbc73d934528d9592619783549243057c0b0891d124200a2b21d64307ee0fcc76b56439dbe0fec7ea546d85fa057c179816102ba092cb1e89270052248c443946d1239249e0ae89271242222ca36c0cf1e160fec7624e7b85d60bf4117964102be05841b1939f0052248c73d946d123a10a40588edea8db0f540f888ce9cf705840af8363005215641c143ef82be05841f7802905d60bf411781931f1a3bb410c80b112390fbe17582fd045e590477685ef208e3ec41b2900300ce16a41b18fe3006e39ec17e82f3075615dca3687cd0fae0ddc1ba93ef071e0e4427783ef087a14343ce87e9083a030411c824b0166243aa36c0670b5205840ae8791285a0724a368f1eac83057c0b081950052155cb218eed2c823e340de964783d603ac757564184325902b21c36306ca551c10d857f1242590c76b8edb007a3ba42cd83ab2c8b4e6c3ad564386c60fec1fb8fd506c618447f755478aae0d941b19547043a59060588920aa8f3b5c76d8ecf0afa06f40f58e7d2a8e3ba2b1aceed1de258d4b1fcef11dda15cc17582fd045e057c17981611da6093411d963d04363b3c0c9939f00523b5c1b28edb00ce0eac3b0563d82be0584487890d005158d62cb857302be05840ca802906c60d9476b8edb075616ec41593d92c6958ee10d8eceac73010c73e963782c2057407380d71d8958d61b28edb07564f1cb19d3451d891b8e27f83230dc52006241880128cd58c62da807b2a7d58be0598166ac5b04640ad562b82b601340fb562986d20d9425056278b12161c23647bd8a421a440a784a2856b0cac15a83550f4b1e943de56258d96588e2e684e2ac43065c0ca824a829b051c0a68028ac3f142435f84ed0f395876220846eac370a64af45619840e0942b0bc4e92b7958562f285df0add584e32386590add58462ae85510cc9583e0e781f4ac1b13b4afb560b89da57dcb04d3590a55581e21685072c0b13b4b01d5f72c034d6429647558eaa207aaffc39507ad57f626c84d3094557ee0b895f98ee614aaafbc315015e059aafad295213e0eb495a55f3877e0ef485355f1a536424c1e592aeabdf073c12755ed8b960faaaf5c075095157a62c781c084a71a2428f86f6849f094c178824eabcf10f43d955e5839e0b2aaf1c70b2bb71814aed55e18052159c1f555d18d3a5742aefcd2505a235b2aeec1cf236746cc12655db869e1be2ae4c4fd2b91078e2d981e2abb3112408055d780820232aeac31f26c1574e26484a2aba3050c16455cf867a145c37655cd8a3e4d72ae5c58b03795636081958cab931c6c9b0538381824e0a0ddc58b0375571e34586f6ab8b073c12655c3866e1baa407c4f5101d21a631d8868ab831c14adfc6050cd156f61f28402ab771c4cadcc64f0dc156de0ed941aab6b179c2f0856eab6718c491355b186621baaad7c3130c761b4aacbc3252b2d56b6100834f04a156ae1b5846cab53448416555a784d20a7a0eac1d5058921de43b86ea87fb0f941fe55a5823211c2434c31310d21b4aad1c7a50eed565e27e9596ab4316341c1559f8b5e078aacec605069e09340398250ab3721c43765599888a04023fac7710fe9565e38b9584ab2b08a42c581beab270c6427c85d30da956460d2829cab1f1104250558d8c620a7aac5c3e5083956260398028ab0f020c0fb55858bd24d82ac1c8790839560619e86eb260e05c2abfc5b1073555f628983e52af155ee2fb86ec90d3) (ReplayFast.packedGroup 6 0x2ec015804b0092083c7bd85792c8910562cd805b0152057401894e1105a20ac9af93d9071e0e4420a8411280254a400693fd1cf13d2e80394011f0a02ec01580491fa2083c7bf94e127321d6a7a1c57706e93c7e30780409ddb0f3c9094eafa6de1b5274ac0490b16089c0de43ef801a00fc06f41a187ae0232020c3ef1dda408c78f8eaf07a6400c8238e951fc606847c68585074a53741f78eed20463c7c75783d32006411c81b8e951fc606847c68585007a0e940af837729fe113c7a58041023a09d4a864f1f87de01fc7a18e9507b9068678f800d0092068278fc161016e24822c1c58305064db21f7c3ef1fc63a567c2892087df3e241f7807300da3c7c0738eae87df3e241f78eaf00623da47d88eaf20063a5481b4f6987de3abc7a1cf8900ea3d0a74ace951ed201c47a143ef9f620fbc7c482fd09ae0bcc26e806900de01ac78f824b20063da481b84a10472121466143ef87de3abc1e1903687df3e2403783ef20053e267b881a09f0b012ca004f7185fa0bac0b080b7017601241154f4f875a0e3a7a1c0e71e3d3ce601f808c9e63057c0b0819500f600a2776cf391e623bb417e82eb045602ea79ccf311dda0124a004f319e6203b47574f3181ca3c7c054806903413c2628b81709dff13e418c86d49de3049c33b8f709daf4c2c1aa4e7b878a39ea76ac07b2a353b4e27c86d49d9f05740c34ecd8ee221bc36a4ec786a6061a762c2c505562d9a430c86102193a2630782509cfb1a2424f492192423a2407180e71cf93a2649080df1d1239f4762807500e601c476d8ed31d9a3b5477183b710513a5624293e49d1324840758e81124203ac75280eb1242037c03a8e9d00e601c426b84dd094203ac4908e89090a3a4417982f91d2a0b1415580b11aed248606f806b00da01bc0348ecf12423b5c24281591d8e038c7848f0529023bf2763ced51da652047634ed79dae3b6a767cecd01c63bfa490d6411dc5079656580cd1649037eb2380df124206843e6808b03c93afe9a28f0292af128ca2d49218342037cb2387cd03ca021c490495192ae25441d583c11ff1255e7e88fdf076a3f624a8cf891ffd2486767816102be3afc01481a101be591c3e681e512a2183c309895703d63e5c058892092af0bf4179824d28da3ed44ab963c92a33b3c0b0815f1d7e00a41b281a101be591c3e681e505fa0bac179822903d63cc44a88fd11f3e183c1268fe728da08ec7788f0a9e63183c1b28fff1f5a0bf4179824d209651b411d8f1b1de3105c4ae495186ca0bf4179860f049a51b47da895107563b5e0718f0e9d9f05840af8ebf00520d940d080df2c8e3b6c3e68ed70c1e3bc42d08ee9075615dc2dd882b27b23b8c9b581571d993afe0d0964705fa0bac1798193032a08a43078613049a51b47da963d12a602cc77c47cd8b1201141ea838283cb0bf417581e5032608a446787cd04324d140ca8ed305e65884762823911a51f360c980af1d9d079617582fd01be3afc021822903ca3cc4020802b1e9e3b1c79c8f432a6e0f043c380b10f9a548a7a7c4dd099e010423780431e9e593410c8ee30782115c0448bb49e9f0bac17c8b5902160a6c5a64f318082010c03f84cf09ba3d3c7678f311f0a11bc22b80af16b13afe0af81610052057444288e9268a23bc05880cb1d8907960f28ebf2c8d3e261d4903283cb3ba4b2c934520960bf417982511e3608f48258ee901be0bf4175946d2a36079478d8fff292a105c02182291f1208645ff565985fa0bcc126946d01c63c6ab2bc59b284559560588b54ac9b593476b565382861a44164565187a25522b27c6fd0dc1591eb2393452c9e03a4762564f81de591ab26c2191ef5592e2cd83b12235591e76f80e3268a3c527cbc2191f2d58de31f862eac37050c0ad40df81be3ba40758eaaa6fb054c1644ebf8c1e0682746c04d2c35037e0d080df0c1e3a3206fc0df1d1b3a3475f8ea1078e3a9275fc3cd0796406206fce8d074a4df475f83cd07723b8cb1b80df2c83038c78b563789c2135c26784dd289e401c2bc95370b2e54be3c4882d0b713afe75f81a0a6fb3a340d08ebf02c2057c9cf81a1078a184c7f740df85fa0bcc0b0815d01be4df49d94e8daa5e3a340758ee29d7f184c75f552f9d1a3a9275bc0670ec13a360d0815f02c23adcb1b8e7d1d324e7c746952f1d66183475f551580b60e4275bc57702be59042de839f105a4d7c3c496371cfa3a1401b951506ee4f74746844f1d6e013414c811cac835904b21c82d0b7d59062ce859b02be05849af87890f8658dc73e8e9d1d223a14a8a81951d1a01341b28028ac7f17249f8563b86c60d941ee563380b60202a4ac15f02c2525279ec55b0bd9249e1568b7a8f2702c462143ef875240da0d0c1a11dda038c9a28f1e83430fbc17582fd045e133c26e89272c6e1e4cb198045008601042378f3d2c763d3c7ec964107a60682b1dc21d07f6313cb2180e3268a3bf279ec4dd099e0114020846f00861e4c10e963f07f6313cb218f432c764fac79e564385d60be4085829b182558fe0228f4f2c7e3f62b20c0ef1fa958fe9f581a19fa23f7c2bf859b076a0682b1dc3a9188506869cd81a0ac670fbcb1b8793268a038c7404793805639f4022804300823b5cb198ecf1d8e3ba43ad87870f9a1e4c77156398756509ab1bc0eb2c6d58d60b0815d2a8f)))) (q (q (ReplayFast.packedGroup 6 0x9b431756a584da5a8e14e829f009a06f21c2c68907095a861358028ad3f194c358569d9876096465a4ecd862e13e47669616ad3756f46e156658d365992b4cc20700515a5e0e880d3049d5a56126968b04a15a4e011856ead23012c1f054e9a66e53a4181568f84b60974602568d80ea0f72b45c07328f95a2612e8b5cad0f09b4181568586c60d941eb5683819205c2b40cf851c4159fe2aa85510d4d0a8ead782a2acfb0c0c99b82050add59ee03b8826964f2c9c66f80cb159959e67c28bc6964f03240668b26acef096c67b567587ca0334214850d083959ce0258386ace3096c5b946298c5215bab37c0691e4559b61f083d700de4dc2b35c0cb0a2a05c2b34c52306a21beab33c6090add599634a856eacc7073cb30c08b03e956f621495bcacbf1d041aa565da44e596e081863108e559663028618ac9b14440b856478ed23e12b20c6050c2d58f61a48302ac6b06947d6829aac67049c288816eac5f0464239561789f257daaf0d56f0c2d5746134813b0591572612d825d17de33ec63d81a504024c0aad7c2f7046156a6342868f0add5696a8982ef208d5646045958d834a07daac4c32103665606100822aaadf17fc301856ea22f0e9c88b53af8d7e4eba7ffc3411ffd3ace01c8eb29d330f3474c4e7983d639e2aacc59d28c1552e1b395e0aa8f0164040553f876e58caa86c5852a1954662cd9518a2570ea4895511b877a446a8ddc3bd2375526e1e0949aa9630f04a58520f8756483a7a7c05b1e9d54a61a595d0aa47109cb0b551b8a2e5602a89c3212b21067601c819ca9fb0194a7e42678322099a396c18f0e5907fe0c781fe87cf0d7c1f3479786be1e5aa7fc31528a1509628b9424a6df0cdc9b74fb186463ec27c4c3191f113a460378e90a9f700f4a9154dd80ce552aa4ac4f12b5d523e1e194728b0300ec2c0481380ca204a78fc58b1e3d3a162c68e849e630d94798544180a25102a41c31f2b910e8603d83a0a73b01449ce5477867a4c244388517284a05bc335811f094551b61a7860903a64d02a28c4f72c5d50f690993e90451509619e86eaa7cb0c6427c8769261e0594ac69226a7770c8c08c865b053d4eb60e7941aa6df143cab7536d8a360d2c37b533189e657da985c517261221c490dc16f055e1baa7c2c4f71f09412e284852aa08f40dc2b786c904da4c7281bc1d30c064d02818c50509da14aa813c60520471c1405f50079dce3b8c2715003a77605ba430c52306a21bec09d95a91e4500ce048803310c13ffe99883589feb14ac7f3d3ad0dd53f8e1a395589fbf148c1a886f69fa31954ad24fb582760d241624fb18c9e1b7a7d6c2f705ce06941154fa7849a094404d95889f470c840d295772b213e2627c816693830d141a88af7069e32ac6d193690eea1da47c48da91382368412c84f71862059cacb83191b5927060548345069e32ac17882e504b230c411789c11b553e7e0588da09f2f1a243594f8d80e650427c4c351068a1cba7c2c0b102cd3dfe1a786050de927064e089c50bce17843828f4b1ed22bdc6d18da107ca10a40658f7b0a36061a7bdc5150dee1bcc19485ef2b0605c27b4c68729053d2e1a88523017e1bdc30094829e73504c8184f2386a2514278fc049044e070278bc0310aee21320bbc177069e036a361c515270205b2360c6c10d86208278ac02f0af22132759c4590506043274ec05928493a662bb934928e53a461e98f389d13162c11281bc9d0b013c90d4e818b6651f273cc06d0b6654fa4aecb7504b62eaa20ac15f02c210523b0c00d270d1d26a3b81c8882f228406589fc87df0aac0e540418c9a1b82015c02b07de01047508e7901d23a02020c0411cf20bf41798e890e92065478a802b07de39e47408ea5124201047558f1f1d6608f42cb84171d3a0d947988f17008e3a641cf8e84882f057c0b08389076a105c4ae8cbf0052012c1ee474980560fbc73c8e811d4a0104748805f0ec23a7475583b50e92183c75947619d22248478b860f1d323acc755857707821d8278acf15124139e673c89209e373c6c7fc8ff507763f4278dcf1b1fb20ebc7ea4f1b87520e9c80c43ef92420fbca004f0b82ae128a782c0670e913c0e01e858527a93bf603993fc9cf70154a1e87868cf7135c17987010df101562c2951280570104490802b074a4fa473d8054882b064c0248028805700ac02ac92102ba500400680e727fa3c6a015c92100fe01040b0805506ca03c477e802b006200bc7988415017a3c5c113867a9dfb03c44908f151e0a248402a8efd1e2a0d947818f3100963c2a781c92100aa03c477e8f150082057c0b08f0b273e3c5c0f390271f4e15e47814f0ba68a039c7854f178b1254aa77ec9211dfa3c5600694009dfb03c477e8f059e3e4d1478a4efd9dfa15dc9a280e71e0a3c8c781c0590ec13bf602a836512423cc40248efd00f601fc17e82f3268a3d2a77ec3651e620124023807b2c6a3c0c77e4f1581ce3c52781c0bb041e039c78194fb1e2d3bf60738efc9e9709440fb8ed49e47138426b84cf09ba4d147914ebf8b3a16ea20acf7b03ea3a5202ac921082a0154015940080ab058405b80bb0092003410780550f121d6c0738ebe80ab523c0b0815d00b6016402a8fa32a8e3c3a20ac92109c2135c26784dd01ce03c47a584151e4639e6a00800d268910562cd84152802) (q (ReplayFast.packedGroup 6 0x2c40b14e5d9f5a39741a096fa9d0312940368e80acf30c647c255138bde573a72ecfad05de0c84bb881a52a260a6c318973d1f5a59e41a282f11cba0c8408c97251b9a1dc4278831910de1b5c2e9822aaee35cf47d69679068a2ea2b3ccfad05de39741909679034a544cbb7c29b2dc35b84b925679ae7a59e45d4572582065b4618c931aacf33eb417783212cf20694bb4829aacf33eb472e834306525b445508bef2e4a59e2b68ccfb159a5b44bb6c76726122c9abb5c4470d06190cb5356d186325b42b3cc3192cf1556e19e85172ab6573abb4c15903ed5d9e1d59094ae770cf4b9d57658e3e0d62bb1c269058959be035966ea4370c6490d5761adaa3e22bafc86f0dad5d6e05b82289f5b5cf4bad8ba9034a07dc0d28e5d064205647d6829aaeb73974b5d975aaebb197c14e56bb834a0c8418c8fad2a260a6c3188103244e4cf498d4fad89f20c6417b8fad2652174cb5d575b86420d6438f8beaaeb305fc06d57578ed23e22baac511067a4dbc093955aaea70a3418157518c621ad2ba7c2690d160b1aba6c03f04515d2e98f8f71805624842e98f709cbb39745f6573b8402092c9a080c10bde5cec784573186825d22a76c06d29d94df6128824b0b5e4d9e036947c9cbb5d2c73a81a506423974134829b2e7a377c19f936716825cc467c80c92a3619ac9be574b9cba5cf46ef833f06425d263868358ae8f056414d4e5da6ce2d04b9e8ddf1b320cd472e871f1ce15d16ad182ba9cbb2d040d2973d1bbe0c841ac82ef05e20d141a0829b265239d467c810301525a0c3ba81190ed239742798162a6cf5cf49b35743874a16f2ba0c1f703de5cfe0369410a24b01b4892573d86a6024ab9dd3072b9d07560a581d4ae731a2c7ef5737869a4c72ac4c5e72b115cd61a686052d6e5a52b99c69128df053c164467589ea0fdc36a466f8cde19d4410946e83c7055c25041e183c648740f0807709495cc60d281cf03dd449e2918351224d5cbe18686d2ae5b1a7437d572795725a0c602409381265c9c12e8c772e57193cb94c7110d715c9e04996ffae2e5bfc5f55725a8ea5a0aad2c5e91f59024e04995a52e015c8e22890c0ae371954b82c11905415696b82820106425c6c0498a7514e25692b90c5ab0d5556965f681a50e5a07dc994822b03a6021ca0085e10bce56d432195a4ae3f19acb8ec5ef0ddd56be19095af05355c6e0498e70ae2f1c44b8b57198dfa1a2ca1486e0ae2f17a47d857158ca606b4150570581265c127a5c0bf0bfa3d2ab89ca6f00515c461a3815d02763ed418182431e455c3ea3a8f84ae1b4c8c9da570ba8ea59aab84c1ab05415ade1a78609049a16ccb345127ad6e449cb345707839e3ed2b82c25b19f15c0e0458438ae03097463c56ff864606942f494071f5a045414d56fd86163e12abdc5132af55bee1a68186adf305440ad56f7865e59aab7ac1572c1d5bceb2f887cade35094aadd30702dd1716a12955b02dd024e04985c504ba0cc4b7887670ee221c443795b318ee317cab2d5650d695bc6049825d061a3e1462956eb8dd65b6633586b4ad8b05cc0ad45c58126171412e8c7a8b8b1714049825d030e409c63b56bf823209ac09956a182ae3c8c0c355c983325a82ad6c201069e18147bf96950b664d02368c605017d024e36880930b891516198854481270cc4190830d012609a4ad681a5039e4eb414d815503d956b61a38269040256b443a87752b922a849c1d5cf27063c22ae4c34702765afc5e8409384020c841868093034a4ca411580a90ba6486e27c95c881270cc411a830d172e024cad6835510ea1dd49b78be32d8a2a8428b921aad8b0cc41a6813d17a2144c37586ed0cd617bc25287c726815afe16495658a265592b5dc0a92b931b5499e8f88ab5b4c3c3b484f91f121b5405485d32a0d1b4618686d109f257242e986d51c6a21b439f8f848da31714b5f96bb04020c34368886d0e7e2facb5a93288da35b14302834f268256b410096690b665a54368944926511716b4796eb04d20c3412d84f92ce21714a8981030c625b62b77c6cb040a0c0ab76c3210366194c14e56ebadd65a3a593cb271e115a0e28b96828a8b218c437930b2cbd04e609c8544add70c3412d8cf72ce220f42e2810326361ad4b70c77110de56ca2e2c6d110da1cfcb68409389f20c8410787bb2dc21da49878f891f0a489c36a80930af61712b74c06901191b4619081a50da15b9e32986b8adcb1c1433456e3ac2e3012099c1332b31561e21c861a8da30a6c1508fad0c621b4241ec1a50e5a561ca08472d834a07ba2e2c5c50e5a20f42ee56e18f761ee435e93e504c21ebab6fc33902e15b760af826b26395b6e27c83192db35b540b256af81a65abab6bc0c906725932b6ad33d244d5b4e0608f22ada33e1466956cf8362500ab66c15707b95b2e9f28774ad93197c14f56c784ba31dab62c605040256b4ace93fd2a0e4ca42e98bc72cf22f4427c876d01621f8cade56c385425b06a208472ad7f09a4302834f0d8e080498e95ad2b3a4d12368c5d30da15af622d943ead771c147bf86870c0a19a4813834f040256b4b4a959d27fa4ca2b5cc32105ee0a3411456b783d2209c0398f22a24f449c413807702f95ad60548f88ad670bdc17482fd29d15ac617b82e905395abe0688028ad5b06b4b55c08b03ed5aa60878028ad4f) (ReplayFast.packedGroup 6 0x3c8abeac0c12a355f4e31186a2ab7b13dcade57d18c961b72b96c34b2e595f3e32686b8af9b193436e57398dfa5ce2be5c00d01b15dc61a49770a8a3098c3b79450a3670d1c0e797cb0ef621eca1295cf0cd617bc8d957cb867a145c784816f0182047cbe4cfe305ee4eb2b7ad6f527595f1e3829738af8b0b446cd55a38632568abe1c26f27590836122820caf8308443d7473581823f8a084c0432bd1041608281090e695efe38686d090c31a2c43057bd83b6092abddd3091e115ee6a3a8f08af6f4c2443885c505ee4e0abdac201267621d43ba9382af671a440a184771daa1292bd8c66b0d6d5ebe31886b2af5b010c0ad57ab8506489abd4c6510d715e9e18884f302160592434c4f9021621a2bd2c7692f471eecbd0c32b06a94cee18c84f90ed24c3c99d5383867a4e0ab19c3352c654cee7c4933b0da95dd62f79694aebf1da40b2548b80a2522a142c76b0f420a12ad1c769261e4c6c14092268573049c28882b92b4605bab4dc0b12ccd4d2e1a0835885134d2c14456818ca215bab33c4f906325d7c7c4550f845e08ac024950e9cbb008400980b698770da41b1846c964f0124023829a8c8f1bfc3684607a8ea53fa0eac6072ccd024ebba809303aa191c3888ddc8c8f2c9cbba8e5d012630ec057818703aa0c8c3718dcd1b6e5a04279876d0fc6191cb4d86de8c8f0c8c6db89e3069a1b140ae93370c8e19646e195bd0ba65782bcfd14921ea038484e579d853e013414e579b82f24c8cb5757998046005405a530b866e4c2c3b357978a2e0cf40b757958646196c27f86e4af2751d4998578f82b25e32784c33d1e115dd6593834103aa0c8cbba578daa26010c14d5769874a53eabb0c39507bd5bc62f780c1049d06de0db82a0ad335bcc3765621832e065412656198a3e1bea77ec2511dfa0932ab2c0d72c41544e14d969d037952f603493fca3a7074c1274d5f8cee1bba33fc6cb0cfd07e643895130d7e0cd498488711e125a4c06087af03f209420a5d789049d05160a5814500510aa6bb680770495075659381d5030e024c5d482a91abe0ac61349706855339740498c3b1bbe585c3b38871062e1af459396d51d9a18c41098dc3055237743828de1066e5592154c8710da2378419b936f0a261ebc6ea86eb05520ac409e91d283ab5864134831b164e0d041ac870d0e3e5e54bb08a7114ea2fb473a81cf275a5bc45a094bd03aa05cc0a2829f053a3f8c0269698aec30c6c59383412ed20d62a5ec6312f1e073c9d69761058e053ca5e57698e3e09a4593831b2daa18c414f81592c1e2faabb0d3ad02e657bab89c3352cd55a4e19b8517284a0ac40b7561986362c9c1a083590e1a1c7cbc696191ce205fc2f78e73167e5e64b0b5619af1a5da418d8b2706820d6438f870d2ec22484b0c8beb1ce20c5c766961704261d9cbcb86bd06360d04126969304c25e4ab49c1d3032a5a1c14f829d0606045408781ad0d965a4cb89579785ee090c14f815903e95e4e3d78e73066e365ab0cc31b06825884128824f2c320bdc14f8115021e5c4e5f581d12e255e3672e831b164e0d041ac871f18ed5da618d8b2706820d6438f97950c625e4abb0ce5d06362c9c1a097612f2e505405a978d2c42008c0b082072c325a1cbb45799ae92573abb4d56f035a5da415056878d925a1abcbc04700920a82bb0c0a906362c9c1a083591cba18c4bb0871f2f275b547385761aec231e2bc7d6d517d95db6bb68250af1b505405a8017040e5864bb6c24b0b5e51f2b27c3230c9e593a106c0a104195cf63b495f6ae67188c99f865eae4f0d24b994a1b9436287c0145541ad3a550414d45c58a2e0cf498488710b89571e1a595c6ad3b0a6c2c7829e83ab0d240ea563d84d258f2b47d68f2d390b8e3bd82e2ad470a742c596a299bf21ec3774b2799be2c9cbc64cdfaf1e2c9eb9e832319be0964b718cdf164e5cf419187190dc2139436f85d31cba31ec19d976d0eea05fcb93576d9cba314c05887e12b7a317a66fcb272e7a0c8c38c86e109ca1b7c2e986e31cba301466980af2d021db43f195bd19bd5c2608a9708ae7b5cf472e969d06365b8cbb6979304b25e5672e8c76af272c9cbc8576d9cba05fcbb657918e3e1ae2bc7c09319695e3612c8e5d012630ea593cb272f194c6698c9226af1b3974049969ca8df09a4a37578b8c625b52bb8c521029e05f2b65c5b10d452c9e0bf8b2686670ccc19d8d9a964f5b2cbc58259164d5a0618a93312d012c9ebc5865b0636339cbb893310ece4c245668cfb067a2c9abc5ce5d0c9e31dabc4c5b30d455b2e0bf96caae931cfc43d56cb86365b8cb6556d5adaa585ab71c3452e915b2eb71831b1cba5b2c1ac871f04b231dab65c31b2f120bbc12c8e5d18f231ecb659726adc718c472e96e2aebf1dc4baf56e399f25b54b71578986720cec5a15787898e11babc2c4db099a11babb6ccfb159a0cf4bb657838ece0cec9849682aedb33e467d8acd2eda5b8abc0c5e92b015dfe2919322adff4cac1aa569b8ba65a6a801c43d0a22400a72ed6ff1cb955e62899578aefb01a4036824aab6f04fcadb577b8d8a3f7c05f85230b565c32b38d671175155d6aba8358aef30e1ca9a804b04515dde1a097758e320d62bb9c32103625d32bb8c3452e4b1c0c1ac56f18a2e0cf413482c72ec619ac08f96f0adf71c642f486169f5b))) (q (ReplayFast.packedGroup 6 0x560e0679582b23f0c440b2591d86763fd27d6c4f71f5954fe017953eb19f0c2cc67584b864a612ac01c5093005505e356941682670444099557b867655eac8dc2fd0056174c175822e9f4f58847d3522d823e48b2b15c0872c55646619b8c96adff0c2cb7f559b8a12566c2955917b17e6234c8ad08f077a428ac89c29d322351a414d590f862e1b4ac86c31502cd642e0a194b4ad83046432a96c12e356426284850b154d633e18a98ce9cb3396470384ab1bfd396625784b11cb1641ec828a0309562802c82c4af0962292ab7fd6ff02cd540e0879502b20714242858505167964062c68386b0c70324c3158ffa67a203ac7ec2f727c94c169f28f8905ee4c12b6fc0c92dbd41a607380e301d241a2833c0f101de419ac7dc017001a02d2c43d8870a5963e62da856eb1ef33ac2558cf2b1eb142c3b38769261263ce40b98f182e203a429658ef867a4eba835d06b20fa03ac85a58eda44a127ac75c20b0ba161dec3b98e701e241f2c74d8e9176a12ac5db58e9896212bc5ec42a385460e02c73d87722916396c5f98c1a11e6304851506b81c6039c83558e389b2132c23858dfb1b6637c2849879b0f221ea7f3cfe70a59566eacd8814b1c3096462058dfb1b6637628495b0b1b7096cc6cc25d1815635e6d784b11ba5635617782e50539630e0c998c2ad9f0c8411596cf045d634e19893aeb1a313ac2748bcab19f0c6461f5577a43a07d2a53c0b7036255dc5934445888a529ac66c44502a1110e1368442b1970f14949563d82ba58f2c64c5e92f29631e3a18f08b18b0c2c0b358bfb17e4a741d692beb187065c11558c18756425ac5fc3b9078a4a1ac40d881152962f62c585ecaa071124a8158bb84b62ff2c5cc1432ec543e610d821921f162de21984311bdd61862199860b16b163415058b3809e0a8243bc6771bad0aee43b82bab16302c46de58afa6ae1b4a151c051054562b659884ab167162ae467825d11b562a673684ab1cc13fd62848ff4b11f064cc4758a78a161d0c0b658a584ba096c48649d9ac662762c51cab71676176c58c54a784d6529ac50c58b2aa1540e13595029e7b154479e55f98a1657e40b6589f808a0e0ac4ec65d0539626e7c28cac88871924221589985de110ac4bd44108de0a64236589588623682c49cb6b04b62e7ab3ec3212cf962466dc94ff18795aa602396a8b11f06540f6588da5664b541dc909cb11716241bf56738b1259cac44c06f00860232c43c77302dd621628595f902dd61ae2c6865e85470c84025804f05452ab6c358aacb0bb61746eb5883827a1282038c07100e65d8ac40c25d151961fe27584e9163d61f627584e91c6d61ee12c8cb2b0eb2d2cc3a58798f6e14b2c3bc0e701d24272556caad04b22b0ac3acb6904b22d42c39c23d04724942c38c55d0aa2197abaec19303325d72c37c07100d2056ac36c1a503d95d762b585592eb961ae12e825b155161a6285832f30cf14b43b98170b0cb373c2588daab0c70ce47a3586188622ec2c2fc4eb09d2139c712585d8956373aafdc50b065e57eac2dc29f0c465b26b4e96c89697097412d8b4ab0b3141424658578ad2157c3535855af4e5a06a3a963280330064006811c8c831904b4057cd89fe5f3207dc15d01f605f2c0bc07709413b4e18c8769261e3e2476980a9302d51de2209476b0a7098cc19413f827e076c1654e7b806239ea3c0c0810f024f52c28c58b038103ee07d83028d5308343545801972e2e1c1688ba8857f60046a640fb857e03eabe5c00f2f95613e007800d01ad18a6991862909c561361398302b09717ac32586de81f703ecc2358498356021c0f658478c5609ca15cc263066a0ae2c18c513019a60c20b4c31109e605a2c22c4ff08d9610e2c38666b08304d4be1583f8caa547aa18d4310399357e19b8d5ea197432ca42568386765a0abdbc52128a9558e1a397b68377558c0dd86deafdb0c7c19f97ec8513098c144583d863e0102a6cc18d29b2071ac1dcc8f05a2328ac1cc30d0da960de341868d2b6921962d88864b06b0cd419e8d9ab06707ec1878794b06317dcbf5582f86261b5ac16c55d28bd1e96131832b2f421e9415b570fae1e59aac15c3250c7e1b82ab2c02100365592c14c32506055eaead18774a6375eac98d5827835208b2c12c58d0cc9608e0d481ee85130c4414458218b1a1e2a144c2892f4d0356010801b01a9607e05183eab03b007c00c80d8b0371a24a2a5819863a0d62c0bc5d30459605634e9454b02718b42248272b02317a4a8786deaf6b0d0418e97b4afcb3774bf28d96b01f09c4163580d839e0d1cb9d428784c60a1ac05c1cf068e4d02b4cc3312d310ad613182b484671adc11986b8b0135fd43765807a29a039c85042b585a20ad2c02c01f002202da9c1d30910e24e0ac01c50f0a26390a6afc50f1abd04be2e986310dad04ae0978007025560061688d98afff489c33597aeaffb5e9c99e9494afeb0c64bfa57fb834e021c0fb57f98c6a208abfbd33d2cf15fd643a887d2cbf568cb2f57f3832606540f757f18352199abf7c6910d6d5fb638a8358808313fc02057eb87ca10a420e428982160a22bf4c0d902f95f9e01f80b6afcb0b446a557e38cd6148409e9454afc30cac1988d9aafbf022c0ad57d9afb21bba084c1ef021207d2beec5111cd15f6e32686b2afb317bc12a57d78276) (q (ReplayFast.packedGroup 6 0x408478e904d081e32720e2c1eb0392169c06e8fc51f5e07140ab8f66838b1b2c36380632a220aaca2c8595038a439c82641c98b4e03740f586cb05ea1b1c17d85bf105a4d7c0ab82c51ad21674a1681c90d92135436384db1eba3c047b280691eb63dcc7ce8f610942019c35594590b563db27cec6cb09be0c0426a84cd03260d942d8886521aa162c2c78f5f1ed63dbc8678f6307a64eca7adcf6509aa136c33582ad293a128c0e38f61047653347b641c980c65444a2381c928b23f247e6823521b135a60f581570b4e4f647ad8d69219a3e949b58faa9ad3055c0f58f5b1f3a0bec17a82c50b4e16fc418938d10a2135426d90f10b623ee47d584a3090e0abc0458d68a1e343cc1b286cb0d92064c86a856f1f42163c7db90f11f720abc310867d090e3eaa878c6c90d8e43c435550f386ca1b2c36486c7032616542cc90d50ade3ee47d0858f0d563edc878c4791f56115425b50db9f52019c7fb4f058b5a182a2d3c82b0f8a07ac2df8fc51f5e169c8008f05293a40d2782c1eb105616fc7d787c50b4e40042d4806720a6436c0e487910fae4fd423c8f050b5643548788fe09e0b3ebc2d4806703921e443eb93f505fe0bd4126904d1e0a3c7406d81731ece121481a50f18f8a1b2417a86c705f61a8435582c520aa1ab4827858102aa3d2286dd05303d63ebc36586c7046a08ec82690d98b56182a86ac6cb0d92064c1b185910add433e2bd845507e60dca2d3c1eb1f5e1b2c17f84df0602135417a84cd09b6064c1b290cf1fc2169c82988650ae2162c2c781a9206a11b4824904f08aa4f741b9803707e63bac810943b07a6092c78e82391981169e0f590cf1fc20d6c1b28faf1f8a1b2c36482f50d8e0bec0c9866b0b4e0ab416390d50ade15c42c5858f2092413c31090d9209a436c873c2350c15436e7d782ad0b4e01bc0e3878f1012549433e50d98476170ca6c50d59f5e0ab417f82f50b5a0934826823b01163262867c3651f5e3f1436582ff09be1b2418084d505ea133417d81930b220f44432856f20a60b1c2d682ad049a413411d8c988f570d9436586c90326433c2b785950b5a508c3d58fe8a1a74164a708fe4a19f162c2c790cf0b3a4f2c7db50cfa8c2528482d50cd8b3616747d250b9a00a1f347fb50b1a0721f3480e50a99f5650b478c4ee3a0023f841d68eac922f15dc2ba8fea8e370c7c38d41838c2202ec88481830176245c308906e9897019c3a449178176183c308843728663b8c48b8069189642a485c90f121b2439c2cd8577216142e605d90a90ae643cc86d859b216316ec41580dd29ba08d4a6850a980d242a4625d21303de513248bcee3086e50cc05d860f0c22245c62550a9a1520eac1da90e2a153437c1e090ec922f50cc48b4c4b817610dc21190a90af242c42ce90c90b7642e4416821b0f12312a858c57921b2435410d859b2736312a854c4372152436485c90cf2192484c2bb90e6a15315cc85490d52162432602f90c8a15315cc2cd90cd0b7620ac9ec8157216a4dac85450cd8ae6018486d90c984721d22771c437286602ec307861103e2245c87990d10b3602ec21185790b7620b43c48c4b0436442a625cc43188a067c9ea8f0307ca13dc18880392ad60ffa48bd105076a43ca360c21b219907c6036804303d602320c1c6c10176183c30884370846060c48b8ee30176016c03f8f171896432412d8b5326ee07c490990d29897016c78b90c91886311461883e509ee0ffca4187e518961dc4b3c50c984b24ddc86c90d30436484c86453778e9215cc8854ee38c2202ec8844917877265720c1c0bb086e060c48b85ad27d60e6c00b800d0a324ddc7718eeb1dd243fc1e1957321c93b8e1e283cd0a32438c7738ee32ae70e041c18465215716349894917a1de0f3487641838d8202ec3078611086e039c0c190f12a9242e20c1c0e70306552485d418381ce435487790b100b215cc3a4823504b2096c06d818318611b0605d8611086e515c87984370c22183c05d91090772166c02d835d084617bc07389170ae616ec41593d9286a5454360825d04360964ab990ab1e2e484c8575573886e092406d81831955245e03f90b922423c5cab981f68d8314342dd882b122e310c36083e509ee5fac3f487690fc21e747d683ff087a50facaec3b721fd656e38f934aac7315dcb1c5959874e0fcc2be838f00020dd23a4c59d0e91655e28b833b26d217dc66fc77b19bd6556065842d30d156ee19184fd2b75654e42e9226b2a300c42be83768f03086c3c0594f8c7a213c3ff594d85f20bcc162594bb296653496383b325bd65361db83c92579652e85290a1075e426aca0d941257a4a441dd92c6b29309f413f91acb28f09fcca2c45917096506ca092a7074e4b7aca0c389075e6502ca1c8d911b60b4446b54d18302036a405c80b09214fd62d493f490770fec01b883b29a1650694d83a9257964fe10d819eb27b086c7814379807a0de2999d333039964ee2559030ade75bccad858798a1261e4ad8593989f611b2c9bc10308e564d628c958eb26713442a0593182b211cac97c5091fcd55d61d086910f8d4d5618e957486f34d541bc471b8e361b82989c4fb262564b6b68992ba8ea05bac94c509061a14b440a881710e24c3cad886d30cd65d42c93c2692a3d649638a95d4b07b1c54c1e5923869e1bd2c90c7112f99) (ReplayFast.packedGroup 6 0x3ab480083b71b25020611c81c501020ee4773408181023a7a3c7cf9d1d3e0eac74d42d3a7c63a8c1dc8ff684730714016823929160b4c650900085a700b411c948b038a0b4c6508fe085a70eac7764239838a08e4800885f00d607147b0806d1f4a01a4789802d09aa0bd417d8ec502fa0aac1628a9301962e4a11cc85f04ea0bd4034806b00da00b417f82fb04720ed476282c51f563d9440882ab0f1e4e8412582d304b62d9a762c1c51ad108e642f806900d601b401682f505fe092c78e8faf04723d9c7d782f505f63b147e24eed875240d242fc02d00860e94046454f8a9e217c7fe83a72039217e1dd83a91fed153e7e98fd7075e3f720e2c3a5038a153c77641c5838a217c9e58fe090bf07141d283cd27ed214e33e85c310be214a9fbd2131fb94e6e1568b989ddb071474d8ead29a23bb475141c5838a0f141d283c11d52153e0169888820b04142a741c5805a50ec75683a5311106be11d8b66805b4e6c0d783a528ae06bc01681c51d3e4004773c3cd1ff90b66308901683b3054c79f41af835e00b416c900103b2071436486c51dce4fdcac685bf105a20cc9af874b293a4f1c2278f610cce054c805845b1e7d4fde0d7802d05b203ac76e804901ce50547894ee7835e00b416c80eb1dba01240738f13035250520d7c1d905b24e6c0c98f1f0b1e06a40d78ee701d6039c77594151e393b9e07580e71dce3bd4a0a8f26a78f015c7dc4f199dea52447934ee78b7e20b49af948f1dce505478c41d983b20b64016939b03263f4c78f81a9035e03ac0738ed9282a3c320ecc2d9005a4e6c26a82fb09b6064c2c890d51e3e074c0eb81d90b66127c07580e71dba3c4ca24809b299e04049cf50d9a7e2186278fc6cb0d920d94c7c42d9805a4e6c0e286cb0d92064c7568e9f06ca16d486a856f0ae2162c2c781a9035e3ac474b8eb90b7e20c49c693a1105a4d7c74d835b00f616d475490cf08aa4f747518373000a00dc1fc8e7f0e9a3ad42cb82d88e9b184476142d98d8e17bc2e188230c421d349bc82a705b2637c25d474d85fe0bd4a0a8250805b4e6c0e286cb0d92135426d8389005a3ab42cd874d1d5216fc41593d926d63a2c78f8e9b06c6164486a93f103a6075c2d98eb5093e4f1ca678e829e3f0714016939b1d5a166c754839f1d0e013478f8ea30e9a16fc41593d926d63a2c03b81931d86184c7588ea91d5a166c2df882b27b24dac745839f1d0e03e4751838906d60f742bb82ed05ea1b1436386111d6a4f1c41d8e831cfe026c0148a091416281cbb2871d138a28147b6c4eb32513c7e9cd81c5005a3ab42bb859b2a32446c416882b1cfe4d7c9ec8f1f1d6a4364cac8f6d0b163ac286cc5af0d961b1c206860b04923a0a7b6c59b0d961b14cac946b1d613c7e0e2802d1d5a15dca8c882b27b220b49af859b223639fc36586c508166564a498eb08e9b07140168ead01030ed4754402d805a4fdc9cd802d00b6020486a85b320a640d44008747889e54d2040c05b005a4e6c7f0803101021d149ec874726be1d3481a948f277a413c82986ad20a91d3602d874527b21d3482985a510260e3c7b380771e3e41349e3840b1e3a408482a8613209215f441d817327fa3baa78fc6cb0d8e16bc30582491e3a10348108ef78c2241523a6c6cb0d921b1c2d995df0d4611e40e795150b42182c826402d877216fc9cd874d21aa16cc1dc805b10564f64419874b005a4ef49ca80eb1eaa3bdc07394491e5100b602d8081005a3c7c0a98f449e3f3d94409903e8e9b3c5c7b68feb0772166c02d874d21b254523a6c7d90fae1d34419808101d651840168ed91fca3cec14c8f1ea1b311e49cd96cb1ebe657486c8fecb2bb1b2436385b305861aaab65c4851fb93db61dc859b27361b243638f17294220ac9ec951508f203ac76c80e71e1a01cc9fe809b02e603647af81cf03a6204c7b655df8d921b1c2d986a0aae717541b9556b8d921b1cb65552b87561602a6ccea329a30f1c754549d8aee0f14a3c54938b1651ae11385eca88f01d406c48739f5e1b2c17f82f50d8e092c78e860b10e616b4800543b878640d2a11c6cb05fe0bd436385ad2a92092c30553f7876e40d29e5c59101d63baca9580f120414e6e0e281f4a1e31b2436386a10d4611e415390f0a6ef577c6d550f38a7e4072878d3f727e943669de8fdc9f930fec1ba4fb9878a51aa7cec3b9078a3f4a7b6c6ab1fd93d6e2b985b89b2740d41dc8ea892af0ab41598f5c839319dc7e68fb905563dca0e2c1c5074a07244ab95671b253c167828fdd077a40726c9c3a5008632842c883829ad33f0c1da8fbe92af055c0e481c503d6255c26a84db0952433417d82f5058a0e946508d691ffa52cc7df8fa51ec24044155848729aa364c79f846b0d69255e0ab81c5074a135426d89569e0b0f041e38fd69ad30ed41d88fab1f8640fc858806727f215cca1b4ca199420eac1da8fdc99433ff41e08fd28b4f1f3482d41c982ae07ac7d78fc51ece072480085a902b240d4a498f48839307ac7d781c5074a055c0e4823b04724134aa48f1c83933ebc7e28f67074a0724aa4904d0b46056481a8f4929aa11e424382cd20a507267d78fc51ece0aac17d82f5058a0e9417f824b0b4e41340e481591e9232842d194d508f20b32650d03509aa136c82a853f1946128c2578ca08b4f1b2c3638f048393))))) (q (q (q (ReplayFast.packedGroup 6 0x128a1c7c02d05fe0bb417a824d071e184c1178fb31d2208ec74e8eb0871f02040168fbb04763a745b583d31d8500160048081005a1b2c17f84df0d920c0426a82f5099a1b1c0c98ff71fae0d94810838f000a40942c595b51e3e21942ca85ad1f5209348169029047653845bc8b6b10560e5406e8b710cee071a002c5d30c320e3c0c986c90d9600247fb83650b5a15bc0d9902107b640ac7eb8081005a16fc416883326be1d2c2c08f41000a16742cc8fa9205a48947b193c702b23a8a002d02b1fae4d7c810857706b6133436284db203a11b49ee8455000a0dcc5ef8b850baa5fe21edc0091fee40841b28fd7005a1b2c36481930b1e54ec2b78f410b2a0e7c80e438f9fae00247fb90210aee0204016819307b63b8423a9025104a4d7c416838f2056163c78f95591f510e3e318838e88eb1b2c36298bc87b700b402481bd0b1e3a54812838fa0563f5c26686c509b64074236845517862d642ed8bde80c303bc775400980120204016838f1fae11d479d953b1fc2166c48b83db1db216ec41593d900c25124786406180c21034a1a43db815200b41c784751e760134004808107b6083c10e95cb1fc90f6e17f82ed1fe616941ed8b530c1a08ba23ac009071e3f5c01684750ce33f9474a80ef1db10f6e1ed8fd688eb040c004838f010200b436586c90d8a1b1c0c985d31fc2166c2b985bb10561d144728bbd1762176c5a9861908ea4fdc9f88fed0ce23e8223ac081005a133436284db0b1e06cc23a93cb1fd519c69ec80dd06ba06349e293f50ce219dc4108bf50baa2f321edcfe908162eca1c7c847071e00ec0818009010200b426684db07b6163c23a88730b3623a4b5e902a91d3539c9a3965690e7408482783f308b62f0a1edc8470afa0e3c01d800901020f6c2cd85bb287e20b422b935f29ce40721edc8470afa174c1c7803b00120e24040802d0d960bfc36482ed20420fcc5d888e906ea0f6c3e287c9008620e40de820f293241349f8822f10e644a47d74847871e002404088472042166ca1f84572039211e1c7810300120e24040802d2f0a23c481a8457108d23c601684df09aa133426d859b073e592c337d0391d2a401a1c7c02d099a136c1c7953b08da19ba426c02d20b63a5477a466f8cde0e3c004802d2a7640ac1c48081203a1154423c3d71769209601b8fc88cdf0e3c33783f507e600b40408745176a0dbc1b88159104a3bac73f805b222e58e2412c02d1d2a41244268eb08e8b00242d2466f805a00240408bb10b4b0e241eb4481805a0fcc1fa847b9e9a3a54765438f9e8a00241c48081005a0bb436282fb03265e141c7858f2d3a3d4c1eb93ca871f0e2426a84db071e127c7aa848308f50e3e2408485071e3cbc2d492251e6912061c484d509b611ec25092251e6a12049fa447b87ae2eda1c7c4851e5e489479a806708f60e3c240c7d71066550c7a4447b9e821b2c364840b1ea216ac2b7968511c90026040802d0d921b142d28f4f0b3600242c7953b1d8a5e14333827508f615dc9e7839f105620c479b93d9274212047aa86ad1ead12062cd838906ba1b2c36484d50d8e136c3358483108e127c47d8be911f24f6c79a93f11ea217c433782d688f700242c786c90b4a00b4a9d8f4f0b360e2404086cb09aa136c0c98f3b1f7a11ec2508f5f00ca12149b5882911f61f547d0856f285e16cca4b82af1fd911ee004858f0b4a00b4a9d819301023cec0ab838907ba3a6c02d93950e8a4f649fb93bd1fd900267a7859b0b4a0e24040802d0d92133436286c709b6064c236891700123fac2de882b10624f649d0936b1ebe11ec22c8f3b02aa0f7474d93cb277a545413a8fed08f23ef49fb82d70aa24dfa23dcfeb09b613342368081005a0bb417d8bb507ba055479d934d1f7900267a785a51e2e166c040800908aa115c75c8f5302aa4f3c7b7882b27b24daa004cf4f122e169426d84cd08da166c1c48081005a0bb436282fb176a23c45ef83dd008600240aa829f037e2e142c5847b073e3d4a23dc59b06ba209431a882d10560e7c410935f2ae63d32004c6c717c21b145ef859b07121aec26a84db09422f642418485090211ec7b794a117ba002441686b9241e4d7c1b984f507ca1e7443a95b10e3e2e927a7c5a50712020401684d5099a136c7f08f4f08da413c22a8bb507ba4f8c0aa84a11ece12145ec53e39f8a413c17682fb1e924d3614f828117093d3e7f085a507120204016953b2f0a3d2422b8bb51e9e0f72762c58f1d893d3e7f08f4908ae055c7b38485280a150caa9480189064d3440047fb82b23d222d2c0810b4a4f8c81a8fdd0aea166c35d94a1105a20ac419935f27b21d2ca9587fb1e8a056475447fb8b3600c4a3c93c72a2a3d3c1ba843d0a1a0f9427787faa7ef4f6406e86cb0d921b1c4728bbf0ade16cc2d58fa11fd24e5c2fb94dca7c7169481f903d0b1e3b143569044a7972ef45da863b16fd204e0498b868b4b1694335838906ba020401684d509b63f7481a849f0aee16dc41593d910263d94b6690350b6e20b433586c711be2efc5db8bbb0cda1adc41186130c2240e42e1903a9f3b3f14335838909aa0bd417d84db1ece12a4164848b055e2e52773cbbf086e2fba423c067108d3b1601686c90d8a54ecbc2865e90bf4184a9d8f5084733fcc822947320c5071611d8b6a8103020411c81c51023) (ReplayFast.packedGroup 6 0x174c17f82ed045e435404081d9006216bc09882391e2640047d28573219108e6018802d000a51042e982ff05da08bc09890d50b5616bc2ca8081047210347838f291e3a019c2b985bb105603749ec9467215108e600290d5006216ac2d7802d2882174c17f82ed045e04c40ab82f505f60b3c5c980e91e0e3c041598f288063174c0184131805a0014a45805106c60bec26d819302610766016800507a26222098c06901364ff49cf81392d52040207cce9f1d6a3a4c2e1840b047621249cb406189aa0bd436382fb09b6055c162805389421a92004c5ad0c31001600480f10009002600480531d3e00140048fd3200203e48028043010200b40308edd02623e948dd94031e2504c60048005200203e42118619001200b4002912101d23c4a030c5771076038c030900922423c4a07cc0091fa615dc0028081005a3a5476e93ef26be20b40718f1300c24484a6f900880c3433488d4053800a00b4029806101f23ac474d8e9505b239fc2cb911a81f30014021813104720b6407c8eef280603a479040f9826208e416c903903261b24365836520b216b42b7858f20b6115407c8577000a0fd49f7935f105a01bc04085b70b3a07647d942d986ca001401686cb0d92064c74a858b0ade16542d6911b1de508e61b286cb0d92064c7f28fe90b1616b42b74131800a00b43388597000a020401685770b6e20b49af93ef04721f0c098884d2a7611ea11cc02d09be135426684db0cdd04c60408597000a15dc2db882d26be160422a837302b2120207cc02d099a136cbc2953b08d901860298005005a412474a806080a70d9400280810d961b240c9805301f204c47f0904d0b5a15bc2c7904f206a433c3e5936502ae05647b38f491f8a0a04a65413182623fa40c986c90d960d942d6856f0b1e3fac040802d099a136c7ee846d04723e847de94651ebe05547de82ed05f63cecb4e8281328908e6002802d224203a47864131832604c478f858f000a00b411c9061224203a47934239832604c478f858f09b61334236800507e601bc0ec845b08aa05647a241d983263c7c2c7802d0f8e16d49b892091c4504c600283f30ba60d942118081005a1b2c36484cd09b6064c30c85ad0ade163c0988fb71f5611b422a8bc2826316742d685730d961b1c2dd882d26be539c00090e70e9103e60028423010200b474d83f307c22ec2029c5d30bde0014018c4230c310016004800500a600c480081d91d5900c602980092002014c07c904d1fc200c4002838f0afa0d94040802d05fe0bd40c9883b1dd6012411c8ed50b6a1f1c03d8f1f04a23e9c9b882a70b1e4ff407a84790292413c0b58f67206a015c09894a3291d08e68268faf0b4608ec42a40f980a63bdc0024053800a03e40298fe90c223fca029c0f9000a014c004823903b21d3475a405381f20014029800904730b64804405381f20014040802d047216742cc83db26be16fc419874b00a63eac81f93c7244a3d921edc0812c8508e61c7857301024d241b2838f0ae6020436586c9032616ec419874b00a640ec2d6856f0b1e184411c405381020e3c2b988250062523c3e193c72a8e039c7dc83db00a63c647b743db805a064c2c7953b1025076601683da81f3001401681d907b600140ec83650b2e0e3c2f78573010200b417f82f503260fb474d85bb105620c441980dd0eba4e343a583f91f423b542da87c700f63c7c15393710b1e11e47f58fdd298e3cec075944b009a3b647af80f91f4d0fe611d8e9c87db0fb404094e1105e1e6c416935f000a07642cb838f0bde15cc01684cd0d8a1b1c26d837332a250fc1fc843f1d0e54ec23685d317be2ed45f085db0c2e10dc12f8bdb06a664a439143ed81025384416935f005a0fb475487c308aa3a1ca9d8eb8887f08d411d8ed51d250fb604094e1105620fc416935f06b600142cb838f0b8615cc004802d0d761b1c0188f4307da0fe40738745121217e44108ee70a0e106c21f95448e8b00b40408005071e5384416935f00623d0c0ec80e707f20fb4415835b0b2e170c2b980090e8a1eaa409cf1f1e691eae17f82f5176617bc2fb9457049a2daa3a2c6c5086e1eac289841b0e8a1cf45f688190a591eae35d88eb17a22084284852d087e53c23a2c51308361fa439e930f10325254296881283b300240408fd329c220b4419935f0e961d1474f8081278e3d843d5900b0b0207623d5c02d2a763cfc3e18ffc8e8b00247e98081005a3ff43a287c32a763cfa3a2cfd3201616042d2c1591e7d0e3e004838f200a184c80b438f805a0e3c8248e951dd603ac1ed8eac871f0d9436586c903260e3c2d6856f0b16184482f4475a8ae508a1edc3d331110e3e1ed838f005a11d482c8e9531423bcc0758eb488eb020401694e1105a4d7c23a85a5006200dc7588e911ddd169623a8081005a16940de858f20b64f7481c45a58086012475880eb1ddd0f6e040802d05fe0bd40c98fe51fd2162c78f8fa1049a08ec3e88b6b00b20f4c74d438f8102064c1c790d30b163c7c3d5438f905a4d7c040802d071e416474a8ef3006e40ec3e193dd10bd0e3e2cb8365005a1b2c17f84df0d920c0417684d5099a064c1c785b110ca56d42c7822f20b63a447588e9920710e3e41580dd071e0d9401682ff0d920bb426a82f509b6064c76a85b50f8e01ec78f95b5036a4dc41178fa70292)) (q (ReplayFast.packedGroup 6 0x204e4cc810b323d1c6ec5f83b7079a0f0c944454f8a9e1c6a3c0c51f09c5153e1b283630a9e1d361d483b5212119c632686708e370d941b198c08ce30d8c1b498448b77641452f84ad149d160628f86708a9f422c29bc3c121310d9e1b383690a6d14e62858335310d0fe61fc83ed0b0114ce1b383690a6614e427143ed87da0d941b1854f0b763c6c211853f0f020ea4809454f87da0d941b1854f084614fc3a683a9202d16ee1b2836706c60da42dd99410a6f14ec29a84e287db0d941b3836306d20fb421199410a7a14dc2a78f1b09c516061b183650e36160440983f9105e0eec1e39288905f0d941b1928507824ad2409c3f906c60ebc1d483b5252916061fc882f0866204c4178581143d20be409871b07f20d94959882587564b5240dc3c52ecd204e38d836325260d941b1928707f20ec41b1929c8f971f2c84583af21191f2e1dd83a921291eaec7f94fe8e370fe41d284388d1f1d24b3c466f831e06443ca445b8636656a1fcc40d08ce0f6c52797fd0bf10fc622887b287b70f6c23383f10cde005401180b708b61a3c1fc8a15016210dc29e90fc8d1f14ec29e92de88b7005401180b707e219bc38d845b07f21dd434780b10e9a1e04991843f0a3a28bc50788a70f37032c7844781a03214fc820474da1e6411238dc01500460f6c05b84670cde285405884371dbe43f4770853726451a3e1b38369200e43d4299910488cf119c20683db06ca009c00e801506c6008c50d96790ee20f7443792270c6264c2338c36506d239f2206c40d07e219c440b8769261e3e241fd8efe8ce319bc27c852d0a06142c282850706ca0da434744818a061d12208c36506d222e473e88cc881b19bc27c8411144614b4281840c88230fc41b1881708b61c6a206c36506d214b42828509143239f451743f18ce219bc1f6831909f2009c00e801506c6008c1f88411081a205c2408a3b14360f947c28749816255a2208c41107e219c433783ed063213e45278a150e8a14b43a3d647102d12063a2852c88a70d941b1808b07b9104622783f10ce219bc1f684f90d9a0d8c28084810e8a14b440b8769261e5b4491384591fba3f6499143f18e8e19bc27c86bd098e140c240852d102a205c3b4930f2da23e249138eff0e92114c22c87b307e2283c1b28363254e4a1c208861125411d261b185030cde13e426384810a5a205c3b48f89081a02c450a44818cde0fb41b183690bf25ff4527848118751d1eb4283da8e8b0d941b485050a0e142451b8e7d148d1c6e2068a148ce319c433783ed14de13e41b283691f121da440b852d0a06142c28285070d1f22b4c418a368ce302c451143ed8ce214fc29d83ec8ce30d8c94d8fd71faa16ea337c3db08465a1231ec33106a917e6049898a8b7714dc29e932288f710b42188a0e881b1da4987965d2da1102e290988287b711ec50283db085a27f21edc47b140a13e41b283db0a5e14b420585030a16141450088a1140604f4ac743db88f60d8c40a88170ed24c3c1ed96d11f12489c77f81030c6211cc500845b08a63f74206458187ea0fcc90d445b8ed24c3cb68845b244d119e1b1836909f6119c240d6e108dd11ee4fc8319002a0d8c01180b11f0a02dc3b8886f244e18c42338a01140e1c7487483f92209119e1b18369327110fe363851b2645103622784f90d9a1af41b18fd90a024c8c4fc850307e21eca205c44f09d60f6cc8388170a5a140c2859629027a22821fcc45508ae5b6a1f6c3631fde3fcc29a932287b74c3c3b48363244e5b44318810308b211cc500438f94122804bfe897c86e700fcb4842db8afe1e0216cc599073d0b3e22097872b1d08e632d992682634afc13e8039259e055c8f0813108ce1e1c0d1857f0c264b22098c0f70072532c759810d25124b3422780450f8103e623795a108e100b62bf802c810300f41bb403189fa1c6a016c21b27a9002602880051e6258c2002c0050e8e00c40049021001200c480e8fc1005a03e4002948b04ea02042df883127424e3416d84bb06a6149479c86552a6903e60188009000a43542ca80812056528400480310102001486a802d291609d480e902b0aea03e4814882d109e18f4310902d0b6216cc7fb8eb71f5103e62d685af0b563fdc86d80f9205900c6098802d000a522c01880092a6a0bb436286c705f619545f58bf317e26344284852d27ca205a098c005086e484a018c005006254d2030d36b1eb900c6016800529160bb417d951e801304c4016800529161b1c11c800900621a9426d84cd1fa100c600290d5001216cc34785b100c200c211cc00521aa0024346802d17a610a45e440098262001486a802d2916020426a84db274e00245f28bbb072a127a0ecc319265a3bfa004c00908f20b3c0ec4009801240e411c903b0c1a411211cc479059e07647fe840b04710b3e018800507a2516a0ecc03103b2121424181571ee508e60168131000a522c9d38bd283b3404424381571ec104c6a9a800481f31884a3393ff0c7900c60788009005a3ac474a80ef1cfd0026211800521aa174c078803100123a7c01680052882174c17f82ed045e02041b1859121aa03c40188ead0ae604c404d85950712076474980f9189616ac11a8ebd10364eac74541d9800a174c211859106c61b2c36490d882633ab421186cb0d923a0c86490d91d2500c601680052882) (q (ReplayFast.packedGroup 6 0x15a6afb890e86cb14242828a6a86c700742af836306ca0cfc9bc81850aae598421c43658aae108c0c288e502fe15a41ac831f06c915a62ab8423030a239438c8365918e142c27683f92c0223521b1c34106d20074011836326960ba40bf905686c71c641b1808b0ad10d8e1b2836307ba15a605c85ba8acb181c784455786d215942ab861d0c321c642f64489867617dc0669578890305fc06b447b8e721b5220ec2ff13891066002822886d30da401388e486d317bc1b4847b09da634c2f7836908f6106427689cb0a124ebc29682dd0e8d106623d83690bde204a208c0b1145d0da6294841106d25a12208c0b914150da629483690822184430789511f622a121b4c4ed084617bcc7785090d7e0da427684230bde634c9d7852d1396227419b8815102e267c43887e70dd227441f2841d08321e7406084892ee227721b4c4110c22183c27684230a5217bc24083690a124ebc29682dd066e205cb2389a486d312042af8569114e23341b489511f621a8a453c31b06860d621b4c481137e0d941b4853912a2047c09395d514d6131c2544481863653d2208c52908222a142f784231026104421185290bde288c4f489ef150910463078611084614a42f7848108220fb44a8881382fe229a208d7cd09da10444eb817f1165104620888170ed2204a208c52d0a1210440bf89f49027204c9d782dd066e059448b810b13ae5fb44d7491792f25fb44ba44818a5212044a88481122e108c2f798d28903183c30884230bde5f3427698d309da108c294899914b65e9c3b48817090214b24f7c4e931a5278e2928438887f13f421f49c5800a08aa4c5d5f32be125f619195b88f1f1e3c7714971862a08740b3495187f22a2a459ca5b31de22ca49fc00505fe0bb411548f9863e5c92453c4ed0a124ebc29682dd067a205cb2388a691df0c6c1ac48dd824e400a417c3f912e116061dc908c8a5320bc0e0c1c10b0200541a98525003a008c81380d92d4258ec05c83f9141219c4294482f802a0d4c39745298616641c2768a0313fa28044fc8505084e14a440b876902ce5e9c417971712f9119e05c846690e70d3c43948d5ac1a24fa1edc4270a5907061ed86ff002a0d4c29281871fbe070409e813b30ad23461fc8a42910b0c6cb71438f86a2094a00ac015071e237444288ef003a008c06b88f911aa4da43ba87692c1a234448dc31d2dc523e61a2887305d25b8a46ec01511b90e3e0bf815d03c623e20e0c01d0046148c1a886472fd1005622980150172271200ac557002a5b8c18e831b03825aacb71831b063e02e41c7846788ce282248bc4eb09d228a2463c3f9118d242600294ba91fb0d24ae848f98d8e5dfa478c36506d2102a475c3250bd21b7a474c3252b09239605c8a0508a623f23fad7a708c31fd423048b989fe228638c85e92ba921ce302825090cb1c64371485f837a0a8242ac31b2b4d213e24591f2909b4cac0b24849834a0a82417c9f90166246a412c3311fe91e0e05890b28eb35fac3f387668e8b0c6c380c34506b117e640b930f2929104628185090a161414208457f86965d3a2b6c8150a3b10c429644178caa58ba206c66b31b9078e01389e3017227141b2801506c6008c4f483dd07ae108c4e589d1016e0f9405881e309fe10344f741e3898e009c4f1874509ca0d941b489d7082e12ac0f1441786c614a477290e3102a0564b9187b287b70fe453f436789fa146c3808540804f15fc05c851d004e105c1b386c507b6282220bc15d082d009e05c851d004e14fc79580270a7e3cb41b340278a7615b4013801d002a008c06c934501ae5e6c36285ba8a3b02e42fc83db1412565c38b85410a3a228448d89fd003a008c06b9799019602bc85d45f989fa16ee1fc8a088aff0d941b1843707ad153e33386b88a67146425041e383c627721f6c3f913dd04c61a093e0817302e40988783017220bc1da81310b76153c1d28365003a00541b1808d12a23f8429988250c26184495492ab0b42055c1f6815923b2462c07b94d5248207ac908821b0afe09f401c93d50bf21e142588758905f153c1d2801d002a02341b1813106ca49641b1813106ca4a2441785bb0a9e184c308928b251a15cc2cb85b9105a21240ac8789247a46140f593d1241921261b1813106ca4a242ce854f02ae0fb48ea94d502b24612417c1310f0602e2098c0b907520eec41785bb01720f041d4854f074a0d9400e801502ae0fb4046884902b247848c78131242e07ac92294d50b4618449654849904a02e22ddc0b906ca0d8c2dd929107824b3a2ddc36307520ed495743ed817212bc23c83ed0b7629bc33883f914e920961b1882507520ed492f482586ca0d8c93383c124b11e0e1b283630f064a241e392848f070ed41d7929481730d8c05c87831049211e27e883f8a3215023c1c783074a0d8c1b2895106ce10e23c1c36506c6328481a40b986ca0d8c943854f107e211c92192bf03d6485401e801500461e0ca9b875b21da083c05c478386ca153c1b19287107e211c921926503d6485495f878526ca1e0c41c83bd2566161401e92c70c22184c0ab815925864b048ef918d0436526413e80f706da0432423c36506c64a1c2a792bf0b3a15dc932815723be50dc42d483f8a9e0e9400e8015011920ee10c9100904b20ec412929290770ec41d3929c8a9f0d8c1b2871b0a9d) (ReplayFast.packedGroup 6 0x71670a8d292ffa38020cecb1115ae5ff4585410d800a3e5413e8f5480b7015c00282ed05f63f1402d81c52fe607bc03682ad05a60a6c00a80051f163d2401c82ff05da0bec26d8157010e3d9c080903501ee00a416d8eeb045208640ce8c110f0a03bc9b29021021a14fc2588c1a85b7023c81a8f49000a3e2c0c5809b1e3a01749e984111fc10b4e0ac805a855b016c0028f8b05b63f120e2c05b000a3e2c7e281c51fc20ab416982db16fd0b4e169805a838b00147e282ed05f60d94c8981c486cb00147c5827f04fa413ca348f48855b0ab47769000855b016c0028f8b1f8a0b4c15682db84fa1fea169c00505da0becba342ad8d920bd436382fb038a515c15692210b620b1435186ad206a3f8426684db209e11b422a8b84855b3ebc7e282f505f6414c0d7c2c7124d016e0028f8b1f8a0bb417d8ead03ee00bc02d829d209e09fca908b7f0efe03740d781c528ae1e3a0e2c0051f160fbc5a6821b043216ea0d7cead1f8a3ebc02c93f928b2414c82686710c220b4a02dc00503ee3ab47e2805b035e40841fa94571f5e19c41b2905280b700147c58ead03ee3f14800881100b623840e285c11fc239ec7a482ad20a6054c7ce42ad802a00147c5802f0d961b242d9856f0b0e0b6c82441c59f8a0bfc17a8faf06ca414c35690f10b56071482641af9d5a0bd417d81af28ae19c416341af800a07dc7568fc50f8e19c47d79053055a00140fb82ff05ea070c308904d049a06ba338cfaf000a3e2c0178fc50d920bd436382fb244216c47b382c505561a8c356954f209d170600a8195000a3e2c7e286cb0d920bb436282fb28d2163414d8f490ade199c13e85b3089e414c40090348b773bac9f490488a5300147c3821b21623282233c0050af215d47c94453a9b20f2c1e6901c85a70b4c8108ead0766400221fc4f92dfd104626684db0b810fee7d483c71f550fe6124860a87eb0f2481a43a1800a0fd41d08f8e87eb086c10c8eee87df001417f82ed04524fa420e43ed8afa00f410d96448743087476841c5849a0712161c58d1e3d015e0028f9b1f9e0b0c76183a120aa15e41f683f5202e55ac91090451eea0f3402b83ef1f7607dcaba43f5800a3c547cd43ed800a3e6c82a82c31d860fb4a2b8f15202d0fb683283ed0d6241547e780051f360b0c7618fbb03e651ec1b2878d078a1e247f993d128d23d5a1f6d05507420b0c76180051f363c5480b83ed03ee1f1a1f6cfcf000a3eec0f9939a87430b0c761905507da06541fa90171e3e00147cd8fcf005e0a9caa790630b1a3fcc1e2858720be0e840a18f7500ae0b6a1fad055000a3e6c1618f151d850fb615380051f360b0c76182f505f63eec16382c52442405c9e287910e9654fc82242c387ea3eeca2b8015032a41140028f9b1f9e0bb417a83590d960bfc36484d50d8e136c80b83ed07f20fec24f85b310ae0b0c2b786b90b0e163482a905f04563fcc10d950d184a0b4461843fba08a405c1f683f932ba419424186b71c090fe680b90451f9e00147cd82ed09aa0bec26d8f75094212140ac8f57053609f469043f5a08a3f3c0ab8f7507ea405c1f6882887eb3dd40318fcf05560bd417d81c3058a0fd4ab585b10386411400286cb20aa07bc35c94b111b220747f943f59eea070c82280051f9e135426d90650946121c0f7922c87db0ed482a43698aa21a821b2c2f505f619ac16393d685af10b497d4267865e0c2c27698f502cd078e220846c80e300541a3820104d24c7cb6e816132362c9c01480712f7907061a2961882f70bdc174829a820f00542c5963e81bf005420a80de817302e408390f507e6438a083c3f707f64a4a05cd2d722020fd494f4095aaf64c1c9b4402782ae129200ec0ef0a5900560138015003a061a00ac015017202540838453140d041e338845308cd02561fc89030ce2241a00ac18111ca23c400a990708a623ec25588f6802b06040bd88f10382239427680152096205c3b4881510e20d940ae83f9020e5e9c04a898514ce582c12d86c51266258c47d95a52e6d041e1b2801506d216ecb05825b125a2584c0588f6812b06040bd88f103822394276801506623fd4336904b102a21c49b78365103e1d0431e88170ed20c2c0b392f92b361afc21e97a7020e587c2e38095002a0c2cb05825b05ae1ea40ff82670f5d070647284ed14d6296c25588e503824d6481841c191ca0054185841102cd05ee0c081c0802b007400a89f506d20fb4362802711ca13b4284843f0a5a061c40a881702ba21c43b4960d122a078c991817902f62744abd9373129d10fe00e84311395005621f801511c910fe21f83ed803a0fb2208c529082119ee276904b0e1e18f20e0c1c111c910fe1b4867b087d222e9ac904a905f146c379463d861618f2409c34b0df11ce613182ba89030cfca8e4363868a23e2011c3412681007600e8739030a2394294817f118e254441796830ef621ecabd88d0803b0d8c1b4801d00461204a07473986c60da4b7d45698a1214722abc70326b90d8e0c288e509da0d8c2ab455fae7a205a2abc18511ca05fc445960711590d8e0bf85570846061447283630a521ce21b1c55708460614472850b0a5a205c3b4881526120d8cb41856906824c2478480c106d2157c00e9383049e0bdc2e2947c8e732514466850b2c05181e38f86b68b77296c525936f135d)))) (q (q (ReplayFast.packedGroup 6 0x3d62030c01500b600bc02b8059032a001436586c905da135436382fb09b615e4030858d28d215bc14d85950b6616f424f882d0f1202045bf8d291a42068c0eb80391a0619dc7aa4081802a016c2bc802f00b21b24365819500ae01842c6856f0b2a16f4418938d10564f6441687890d8a001417d82ed28d20a6c333844f09b613542d9849f0c6200d43638081021a519c2418001176e3824703838d09661d6c0e984eb321e330c43188712af504367df827d1e7d02060868fcc80c3005402d8579005e00d402b8059032a070c00286cb0d920bb426a86c705f6136c14e80610b1215bc2ca85b30b7a127c35a882b1c0a2eec7098d2527b2143c0eb82db26d635b424183370e71018600282fb05da0a7402d8579005e00d402c80611f8e401482d859b284e09fc416882b1a4a1e249ec86b503464dac0008f6b072211e4cae406180b615e401a805900c20b6c10c859b284e20ac41993d90e964dac04081531eb9020613f953f1ede055475c4061800a0bec176829d00b2086c20e8c10806b015c02c805b000a137c26a84cd09b63e1c7e1857903923ff4a13882d0f124f447a29469207a0d94a90819f006a401c9f4806080af0164017805b00ae3f74a2b80051f0e15e436486c51ffa5434a13827506ca20b49af878901023c0c22786670b0e018610d903880af0164017805b00ae07240e5857900c23ef47e9859b284e20b441588330f124f643a593d126d654fc79d8f5f02aa3a6a030c1af1f7e166c2bc8f17284e0e7c74b882b1e6e05549ec8060835f15e436484d50d8e136caa681af03fa3c5c8058231007a15e436486c526be1e240408f030346113c13a86670b0e086c80241fd8af21b2426a86c509b63a7c75c950d284e09d4416935f0f120204a7d8f03089e199c33185870d5a3ac424f8ebd0bb6120c70341af835e07f2118c82d29b64044356885683fb54042d241afaa0255342bc86c9099a1b1426d950d284e09d4416935f0102113c0ac8f530822199c2c381ae8397001426f84d5099a136c7be944f0b36001478b839f1d1e056479941c9a8ae00ba0d7cf4d1eaa16641f64059805e016c0e5805700b600bc02c8631000a15d40d78f8706ca515c7fe859b2a5e3ff41d88d93000a3e1c294819e835f016431880050aea0f341da83c728ae3e041fa8e9f1fee1f3480286112012165c7ad882d0f1264fa02cc19500b23f0c6b48fcb07823c7c2c68fbc80b306bc02c819503920ed41e383c1046207f413b82ad1e3e42e465042ad8b1a161c7f24277a056169c7f5423187820ed40ca82311e3e09dc2c6847520c109de23a8fe88463005436586c91942402c804858d27e107f60e483b5000a165ca2b8ca120163e04a348f3f1eb64e649e841c9a07a07240e5d4571941072600a80051f0e15e40ca86cb0d921634a34856f1e8a1654a9793d0835f06541e683b9078a40f47fe82c31fb901660ca8ea91d720ed41e08e9f05863a6a017c05b00ae001417f82ed05f60ab40f9805908a606bc0e4802f03fa3a3c7548eb907823a6c2c694690c26527c14d8e871d6239fc11881ca83fb001417f84df05da135426682fb09b60f341e28f87207a3f742c694690c26527c14d8f45207208c480381cb84fa087c5a641c99f860f3474b41af9d260f347d5402f800a0bec1768631053a07cc17a802f1d1e3aa413f83b5035e3a7c91082c51d160aac5bd402f800a0bec1768631053a0f341dc8f871ffa00bc1b2952105a61dfc91080dd10b63d9202cc05b000a0ab40f982ed099a1b1436382fb09b6237c4718bbd177e2eec0e4829d08ce1ad45bf866b04320c4c2e093cb0c6a18ec23683ef16a6072c13f80591f0e3ddc28785091d7e4e3c25a41cb800a3de410d955d1f8d016600286bb04fe09dc7478f770b3a016475f87d1039620b43748337104621f40fe87b48b83119c0028eb91f263edc0178ebf2832551a0e4c005055a07cc5dd86c7177e1b145de805705ea0bec31886ad058e07245c8871d0e3e2ee45cf84eb061a5cbc43188710a8a4dbc54b813d176d0ab60ab8671000a016c0f7805705da0bd436286c705f60b143c2871d055a2e445de8bbf03922ee45cf866b0b826374186829d10fa2dfc3a085b985a25e82156c05700b619c43c2871d05ea00140f782ff05da0ab43088613049a08acc3a43fb8b3a5352156c2f505f60b14002805b03de015c17686c50d8e3c141fd83ef0b3a1c3c33585c1053a119c2dc882b01ba1e3c3d482ad171a2e2c5be8b87066e13ac7fa83c732511ea60028f7905563d623c7cb4f171e095c0e3470f9e0a001417684d505f6136c25186b528d20a6c387895716f62e5c5ca84af1f0e3f0c13e8f448f0b0bd417d82c5000a07bc26a86c709b6504c029853f094607245f98b9917ca19dc387d03f078e40b2338c05706a61c7c0ab817f000a07bc26a82f50d8e0bec26d82c500a6128c8918bf315465d545cc405389aa1b1c26d80528b83135436384db0d5a014eab5805283931b1c5df82f505f60b145c884d509b6128c0e48bb68b771b2426686c509b61984331858d08dd10463568663283e11ba156c365078e0ab21fac365076a0b6a1b2cfc304fe40f216dd00b04fe3efa169c2fb05ea0b1c7e18fab124e40fa0d7cebd1d2e0bd417d81af1d250ab67e0827f2055086600282191ef23e4c1408f3284334f7c13f82831e6d) (q (ReplayFast.packedGroup 6 0x20a60c28195032e215c43e8517067a22b44cd88290ece4c2443897971e125a0c15780c12fb2252a456c87d05a220a43b393090f36269a414c829113921f64f882d11379215e0c2819503320b1408f81571052623c46d890b119e23cc197851732564cc22b3c25d119d1136416871305ca010442b8329030a11341b3856710fa5c2c4e645678e26565c2b0856b314a0d1c35586b6889b1c4c17280410ad6009442b844d09fa0bcc3628567004214d4ab048a793b2266a42bc71305ca01040ca818508ee22743b3930910ad227643e82d12f4e26aa43ed7a713a5215e0ca8477030a0ca442682d12cd62732426d66b134d11de0a18476905b06144bb825d2b2e2442414c7132f9d207628f981a8e6709f49d293d08e2b23242988a768df7146caed44a985ca0b121d0c6870d02072cc9042b985a20ae217cc5df05f21be426384d326c20ba42e842f985ca0bc49b084cb0ba10a36169873285131a642e041ed85a20a220d3c087034e07b213bc6050df5070632d9504822741a4833907b01d642ca038c23506a6083c0e0991b02260d04b6e820106360be459382c306b20a3414f829b034a09dcbbe83a1032601c4a0b881d10525b8c17c815d063612a45538b9d17d258cc3ba8bf327ca1c545fa482989ae137424f44a9a82e135c26e815d09522a4c33b849f153d20760158ebb20a240341dc859b28c24fb412f44a98bde135c26e955b2b9e047c43d84a90ef62074778879b172520763cd8bce8383044c1a096dd04020c6c99b96870382207498181b30092086c161481d86820c6c1ac828d0382089c15082012d0e161c39c860d103a05fc9fe473984a2099412543fd8ff65db20e0c113263e0d04100831b2d0e4cdca8393290452162c0e084cd0f8e008a0e0c3410636080411493290362044c98e8829263e5db40e0818502ae023499b96dd073e0304a83858b0ba65a1c1ac871f2dc61c6410d86130462008c1eb85b306d612941fe8093085a10c458a8e1f2f6a38721fec09309da640c2968815102e1f8439c8b2907fa2c7239cd3090e7205c43e5c3351b390706089834106364cdc100822903625b74994931f10525db41cf931d051e541c2c59687051a0d6441682652d161f1c2d986b50382184c1ef87190e420e0c3e584730126617c7098b0f1bee4e0c40a82d683830704b7c482d86820c6ca8383590c1a008a414c31b0682541c1ac860d103b503c0398022851b0804089831b06820a34b5c991b06050e8603a807b04950a361a0820107424c0c18d8113051a0c0c0b094a68f971c6c3e59916883b1d3484543a18682044c100831b008e5b74161860d06b1044e18d82fb0d8a1b24002829d074210742c3811332b6197a089c31b05f6001414d834105fe0e841148b2706b2044c40043a181760d0418d83590e3e0e82408c2512c420e7a1d0c31b05f6001414d829d005e1b2436281190cbe161cb5683a116bd200600282ff083a08a430682c28ff7005c00680b68feb3b5c0b747d1882e484cb8d47b583d64d9a3d4c11926251e3e27b80b12dfd1e1635e84f10f391d663ac8f848eb71434215838b083d1d2e185887510f61da43bd816701c63c2239cc2ef05ee4e0a387c4af086614ba304c6870c12648a361c3e508521d4c3f1873d01e60ffc20d807f06d60e241ee46bb8f361dcc16b46718ade1bda23dc50508f5051e22481470945190634c8693021918d628596de820f08041259335020e08a22ebc30b109a18f22e0c51f0de516f63b4930f2da24c84369446188c205922d3d58326d11696279810b0fe9089611182250605165604480850051133e37084c7099e1bdc99b82ac8af30c94c15984b26c2178c086456f8b564d842e481548a531a2c9b644cd8b9216b408644b78082648417382e527621bd430081ca89671a2c35b447b89ce14aa019d6d100663e2223ac2fb0d8a0bb4002829b0ccd119e06583e508521b0a229c51922d5105631186ad0d4d10462e5809f07d5005600a967c880f0054ae443f5802a19020a2c015028904e600a813887db0054c1b41d5802a07521cfc0152d5d0e3600a94e886cb0054b5942db802a3d2a169c0152cc90b0e00a8fa68577005482342ad802a3da213bc0150829099600a963e84630054ada421b802a55ba10cc0152bc107f600a95a8829b00540a641d7802a4dd20e5c0152c29072600a9612835f00549fd41a3802a4f0a0cfc015080d055600a93b4821b00542b74029802a00a2040d3870ab60faa030c51f0d121bca02dc06f24010166275850908f5015e0239414806b01141c0402f805e515c00a803500ae0164017819500b6001436584df0d92135426684db00c2513c2cd8081021a09d40cf85b30ade20742b88219284e20ac9ec936b2a2a3d640aa8e8e833f005426d84df000a1354266944f0102065436586c90d8a1b1c24f8e05176e382435a858d27e215bc3338f9103a6113c66184b70bee53e2086c02f006a018426d84df000a1354266944f0102015c02c82ed05f60434335849f1c0a3484c8886b4821b0054017803500c2136c26f800509aa1334a27808100b6166c1ae805700b206540e186cb0d920bb436286c705f63e542d988570ade20742b88589053a509c1c68f8f12f6349c6948d211056144c2508691023e07a46819581066e304415d85d704ca2082040c00508f2120c2428f9532ba) (ReplayFast.packedGroup 6 0x6640c998dd0dda19ac22687b90f764c243b4930f2b464be47c4931b11223bfc13d80a90f5e085c16382cb0df647f4172811f045208fc2988aa8889b5fd4c6e866b061606541aa95a305961dd408f853110d108f60ca81991f69076628995b0812318c411e4021aba61502009c5590ad611340ec8661012229ec00996db02064c4c52897fd131d004e226809103b229ec2ac856b0cc2004c0c98021115a4c4c08196d10ee221bc77f85d304ba24ec05b822c83b3113446382e503020762226c01b1cba11342b045678d121ada2b0d7f30acd11360cb8193264d041638382528123041404885610302228c22681930afe1a8445489592dae28ca350c25b2cd622322bfced30ee9158604888a331491136197832d03022232082c105003629ea0c4c43d0b4904165318091032a041419080bd11860cbc28881890ece4c24b19816f1372047c2bf88948313289427b830b032e064c0b380a904510416048893d04ae228c4b640918122041443e801b02d6062417281d986425594c5241898332064c092d76f053904160c9801b2e360c2c0ca819914c62a1c529850f066213cc21e818111860414092818905ca0c84162893d023e05bcb9e877483130cc435f801b061606640c9829b020605943b3930910e21ecc0b886ef082628fa092ca8714c65d544dc41058a1e06540cc81930cd619dc4dc82cb058e047c172816f05361dd4081975e812315842b586a1089a2a041988a610a1e229c2878a7b09f221fc198830b0312060445f96490fea076444385d72dfe1ee408f81250af64c24438889502e25094ae7898f012219cc33685c30209229e53d819503320b2c163811f05ca0d2446388bf131e5eac0b7444d9502064c53d8a61136e4dbc33b8875089a1da4b0b893a9147146caf14895832a06640c9976305ca22d2448c4eb2e5d221e98c8354817b057405e47959e125bc4ae743438c0a093211ec103262507ee28486ec81ab458c8f98283236902f63638351266d00960cc8193114e0b94012829b017a229c1a088d304b2233a05ec159311d009601297f31201009601286bd017a229c1a0834506860ca400d81fb01aa25044888887121a24d418982630a2e13ac369886310e21ebc11b86ec81ab5fcc453834512165fcc453834111a607ecbf980d511ad07eebf988a7067e236206ac025114e0ca44514025914e0d0c0128341111a221c44881fb061e0cfc44a832904c60d1446486bf030a22ec3b7960c804b229c1a08345004a250412c8972804b229c19f8329004a035411e87952d06098c35f8775306624ea06ac025114e0cfc11e80d50f2b0964489423d84b2244206ac6bf04c62334453833f06520354c19983d11b50096453834100421afc19f8329002600940c9890d12da251c4a4830f04c608f4c1e895f023a02d499880af0216237a11ec34112d503564dc893d30a6264205ec8a706820cfc1a28343065202f406a893d150e264446189b911a225b206ac8af114e0d0419f834506521af447080d5132a25044de8973062607ec13187950eea18d206ac8e1115e13ac45383410652035448698f52c2d035647088d5114e0d041a1819511c6573c06a823b847a08ec89848e391c221ec3bd968291c322bc35e88a706820cfc1a283430652221c44888c9112a2234284826311c21bb4c19887491c317dc45448d586ae229a457c0bd11aa006c4538341067e0d14194893514ee26cc4b2898714e2228e0fd826306261afc3d787672c2d09e63b7956c817b23540098021114e02f4012983d023a0d0419f834506860ca446d8279132a26f44b98a2b14ae0c3c13181fb2ada02cc08587671d921eba13cc0250026047413c8259128d09e635f830f04f2228c4578895111a55b413181fb0edd09e618786bf04f2257c4d58a1103f6514213cc30f0d7e064c4708949134207ecab680b302161d9c13c90bc91c30c3c35f819304c623444a997a7021602cc46fc7672f8242f246dc8a706820d141a189411222221c48689292f065e9a46ac93b114e0d1419f834106860ca44c78a81117e26dc4b588d18d7e098cc1988cd8eea5a0a463c199032622d614d81192eb9229ebf988a6915b29ec456898e91670ef4a8b48ad8c762942453c8cf04b2234c0bf9564913f0c74009819703260084bad489d8a3251da37dc19503324eda00dc18500361becbf989048df71bec44cd7f311b51bee43e81950326097412d97f311a6233c38e86fb12165cec76983470f76650c31e488185a23b4cbd1487d830221a6bf9888090af44340ad484dafe6235a416c4370c391c4e19783311191113628795b11da621d2201c26310d1006e41687130302006c0c288991cba113445488a30026009405896fd09ee0f94214876d0fc6100c2e997cd115e047408590be803720b40c0844d0036004c0109597016a213412e891c909b0cbc183884d2e1e0974491484d832e064c1928228803706140c080130036008406b89cd019602dc4e380b1215920a688e911f24291136416871309fa06540c9844d10520b9402086e1115e18c40c2889905a222544408477116a10f42d284ad113e022c0f94829830a22641688895110206640ca82c502ae623a226c82d0e2611340c288290a52094c42b88a705a20cbc42648578e2614a40c287750ed25f3c44e4829889a20b400981970326008441483252eb5))) (q (ReplayFast.packedGroup 6 0x13143be816e891b0c34b244177891a1e140bb8869065e1af41b0835f09f21ecc3ce87670eea6314071817082ef145428b8a450a22145c28a83a50a4a15342a4870b147a12e43fe88510cf228d41298689069e05dc4ad80c922b121a643484f10d7a0d841af8185121e1ecc3b396791391243e28a89ce90d3247427d8869121e10dc2a0851b122306144f9490f830a1c2c4f94869867a145c35e836106be06144e784f910d11e16520818513da0cbc185970f144d1c1e185970e891b0d6c246870714ca14643c284fb08822904487839712223f647ee961d09c6075c05180cb2279244628a836106be0f3c51380cb085202c427b901b0d861f6a487c51909f62904220835b06ba3ff4ac78ff9250e138c0a0813706fa552c05180cb22891e16383890f0e0e29543c28a40921b0d841af84c50efa1dc40b880e502cd1e1619784f30a2a24544994707891a1e1449384f90d7a0d841af832f122224b449487670f66145c5228707121924a6b7e8a0c90d324a42624785891a1e141978869122328f428a891112671dd4b354869925a28c451a84f90d7a0d6c1b0835f141a59e43b3876b0f661fcc28b845d148a18c43448868925b13e41b0835f0d7a1454262832f12531df4b35478586c20d741af8929030a279c4ea89cf019614543c287750fd24da43cd8421129a27cc2f78384925306144ed4927924e061435e836106be276c4e784f9098a1df43cd971313e620fc4ce49278a2a06144e74923aaae1f6a48ec18513a9244e28d87070a8112364898511030a12343b4891509f2245e4f696fd144d24563b4835b06c20d741af879d05be3fec7ed8167079e0f4480d80ed1d4d12360c2851106c20d743ba87f92c6612343358915133a0cbcb3589a8922b1dd4294891509f21dd448b49158a52245448bca890f36290248ac36106be1af43d8886d2b661ad2489c51106c20d7c53e86bd122613143b896791441244e27c8a7c922329f435e84f911d9243e0c289ec921b28d421b871492171484ac749078646193cb8c49058b62016a481c1a903ed2406bb8945291f7192408648f9812613b45b48ba30bee2eba47bc39f02f912fe10082e704de08ac99a8049005112262fb84bf091123ce46f88f1a6b20b1a27ac4f50ad123b61af83610f39239e1a395dc91cb6354bb148e39a96396c31d8e7091c314b4284850b168d17de19d842d0bee4eba46fc4e90ad1236e2438483239123660498d22915b47248e884832395004e00988ac8743004c1d041938026064a0cbc013032d12de00984b6851b004c146459580261652266c0130999190600986408adf004c2b74579802615e2314c0130c510fd600983f4828b004c0a24139802604e21f6c01307d9075600981d4873f004c1cf419980260662169c01305a51a8600986a08577004c15d42ad80260ab2118c0130461086e009821a8433004c10c41fd802607f20a6c0130299075e00981d68397004c0e541c9802607220d1c0130345067e009819e82ab004c0aa410d80260432014c0130051235e03194708b07116401c858291ab14649b848d38ba6486a468c2f309ae1be2467d5f113164b8c1e290a0919b13ac16b48c9a61218d2463c1a92b010136a20804d08e5230e38f8ffe917f3e14b068c5691773e1471d48b58f8e63b2457c61d0b92187a203c1b1080d22b606980d100520514be148a983ea010c0f748a780da010c2c78908913f09bcaec458381ee160a44cc68504e20b2244ac4f507ca1312157c0f7055e04b2446c3310a126022440c51f0d121bf41a786f690ff042c2eb483f8a3e20fa43ec66b0ce31c44bed44b78e0a5b9434585fd0c020fd435943a18dfa0e8432684b68aaf0c1c33840bd817a155a416c71d105921a638e86ae88eb1b2423a4225800a089242bc15d2e6d1d361db874c90370ef440d484d8776433a41fc14330291e960028e788e2b13ec41f42f98dfe0be20a3c521028d1c4e18e934a84ef0d3c13b41e389f6078a11cc32304710b6e17882da8a531c1c29446fb87a650ca350c6c52e190aeeac482ba8ce30b443d2456b86224c6a2abc15d2ef50d9636397108547622c15142b5860e0ad216dc2ff06c9066638282da832f147c32086f68327147c18f834503250656138862e83271c0c338855680831bf4020402584ba2d7a00dc3450e12094a009c025113e006c012819703260654c619303064a2264426825b0026064c4b6819912c9065600d819504b65fcc46945618d8a60a20ccc217129206644b543438162486a0cac56b0049006e01281950ac2065c0c9834313d615ac9818ed309f2205c4f2801b13be0b5c4e6456b832e064c2e989c70ad63974114456b868627ac27a83052fee1b522b0c89f004906560ca8024842f0c2c440419583260c2c0ca81971cba08a4172824d049617bc06082170ac25fcc2b588e70a261d622b5d7f311d91586bf9890a8ab313dcb7f444d8a12580210bc195032e085a1a5c3252f010d0e01283250bd2630a163c3111f090096bf98025315508f6307824e842f0d3c1a14199832a11dc0ca8199042e1a2c1a582c6842f08f4276884d00260c2c3899903042e232422683552b461dd4c79444d9192640c38984ed0616064c3dc87bb0f7e4c243b4930f0f6e1c540b892f9263614b408f80c10206108c42b4217909a08f438997f532061af41858195032e) (q (ReplayFast.packedGroup 6 0x13b435f850929e619aca1286eb11620cdc48e47f38c0e2512359c94504a61424276836106be587c40b852d0d7e1ec443687f30ee260f4359816712ce19d44ad817f1149256e12985090d662514c1e8967067a1c7c4ad496792ea231419e896692eb05fc4a2496784a613b4284836106be587c40b852d0d7e2432359c945307a094c1b0835f0a12587c43a82dd06220c6437589930cd6195438f86b292b31c4435b494584a613b41b0835f2c3e205c16b82530a1213b41b0835f2c3e205c29687f30ee2273c07798c4917b094c276835b06be174c2f488bc928713fc0d186dc926f109c51e47f384a613b41b0835f0d7e1424262454d8a9a285a334d371074601d4791462f87ea1ac22d2c68b2b8e13442d294290cd218042fe81cb2fa204322d2c2712c6d117ebb58fb10c9e072c34686b2880b1b14b278fb10646193c26484c70bca177c26782ad05de18bc3798601039502ce1298a5914d212ac2028943016628b2202c36111d65c5c31885a5132d02ce12984ed06b60d7c05994ff0eda1dac3f187f3080a117c2e9810b1f62265a45ec943016622f4a7f490f85a2264c483c6550d7122f6487876c8ce3296454497cd084319c42f285df07431a34341810c828b081c0a2425382ee28740bb842113c20e841af836104a629e435f84f712891e161b0835f12b110860bb842109ee2872210c17706be0d841298a790d7e0e84262877d02fe25dc45e43a182ee094c4ba8a7884a705dc2108a7304a60d8c4f0425382ee29b40bb8785117a0cbc49b8a5d0a220e84526842114e61bf44c889b5120e262451c97a70ece4c240b7936904a6259a4c8c99102ee108453986fd126e29743c288bd07422934c2a89891337193c359499182ee24dc52e8785117a14441b0835d0cd61a2c4c889b48f0b05dc3c243a182ee108453983a114d91e163c281770842191c5394971863e1c0c37047f58616049c28887f4926f05dc2108a730dfe25c428f81770dee17041a2834f13c2259c49b85fd133524de0bb842114e6095c4758936933705dc4cd8a4d12e2147c37b834513c2487c4da85c1084229cc31881ed131218040e4499b82ee25c428f86f705e60b942e0842114e61b1c22084ff0dc24d8427186570c8a1334a5748d18d8e1be446882e50d42138c2e5c5cb26c10be62fe82f892e305dc3448a6c92bf17ac372480b8882148c251442182ee10843828a6c8fb704f440e442182ee10844f087db0a46257a3edc177117a28e40bb842113c20c6427c86bd06c20d7c28a87b30f3a1d9c3dc88630eea6314b6893690152259cb9796490daa0a042e989711312541c49b4253869e05dc1298a5d024e56fc4da442189f21af40bb836106be29b400d870914ba108445e85110f3a1dd451c963326d226d4adf8966884305dc536801b14ba1c2405f8fdf0bde19ac51c84f90d7a0d841ae835f0a1a1f6c405873d023e5b4c210480b89f21af41b0835d06be202a4ccc0873082020c014417d8a4205340be4995840a080cab04991824e58cc9dc8490931f28d42558a30931729542558a7d14ca21e643c896a930f3c8c485807501460e7c06c49858e0a0d441298a3492f7142c275832f31e122c645b84ab116125e64ed84ab13a9117e1ad836109ce117a4bbc79b147125d62898a3892e71804144496f8dfe487a4b6c3510d3a51ba4b5ca65003627b24a0ca6510f31a2428f817714e60d741af87052bb601847ef8a4112de25042f788c50a0e033c210887902e12596344896092c7141c51a49618e0a3f7a4afd5db0f09223e12d86890a3e09dc3828fdf111d25361b0835f0a1653ca4a5c60100c1249e1a8937a92472904216894a8f0b096c4b346798c0a602a23dc36106ba61649ad847a82ef249c0c28785124e061433c89f302ee270c4e7842b1246228c4a64679830a19e24adc6bf06c20d7c27c879d0f6221d443697ff0dd519e6493867892630d6c1af80b109ee0ffa491c339126121a61b0835d06be21a4065851505c2248a33cc9c90d7e249c0bb89c30302226c217851709ee0d6c1b0835f016219e2347c35b06be1a3a4acd6d109f253024abc17f1195024698787692da2024491349538e2e1b8a4a8c51928a9253e31f821a9293121ca12492782ee249c4fb8181141a2294215894887370e6c1ce8551001a0e0a49ec38303c5249e0bb892692771c2c1cd957f1275249e49e892713f5252e4628869148125261978868928f16c49d94869819621a24a2c7b30ece5bf24a0c32d065e223a49ec42f0e9124ee300882e926b0dfcc45858d0db924ce00783829263033c434491d8d22225a428c7170a8105de0bb8181114a21440bb891c925b0df4b0e4929829e1a74bdb492788521d22492c7692d6924764558748922b09a4b93491184d254a2487c7e3080922ae21488aa90a306140bb87858302226a0bbc43702ee21443c2836712211e160bb878506ce108c48a80cb121d24561978869121f28343a4c35b06be5bf427b874890d30d741af851510d11e164288a45065e145442880cb2cd61de439e8785145921a69c0966a90a305dc38b88510a2e0cf435f8869141a59ac3ba84f311d921a60bb885114265f3c51048518a2e1afc0bb836106be565c42880cb124a13dca6095f690a3145c35f8f090eea13dc476478586ba0d7c214841a8cf3549c1ff454da9fe24c22a4c36106be) (ReplayFast.packedGroup 6 0x9a409243f7834a3b4a1b0c21b04a10d7e1a7981886bb0cf435f930910e25a4c3d7435b88b6061a170c4f7067a156498598c485131dd443a94252f2e19ac08f848084a71c7ca7a41778dfe23a2059c37d07c1010602080b3144103b62d886688167010451e825307ee279c213874880831acc12984ed06c20d7c0208a450a0e02cc54486bd0f6620541ed8a2c816702cc02086b3324222f451640b384a601043598a450a0e296407680b3151103b612984ed06c20d7c35e87850f6653cc4318459244d02ce02086b314b2094c52284ed01661c4422f89972f4e1da440b82d681671c44059404182ee259402083f704a60a241ad866b05c203b44ea847b13b50b8612989ad08f626c2076c30b05c20d6c335804101da094cbd082d1080a11ec4c0835d14a911ee255847a880b0b84532898306bb1bf420242e186b619ac020817704a60b8418c86bd04a613b41b0835d06be1e14a7987b30f3a040c3b3881510c61fe4913885d149212bc24889ff023e5f7c47a435b92c205da144d7c702ed0106144835b00821c141fb89ed061603b40bb85232b8e26ec48797a0808303b40bb83f70dfa0104b9c86e3060a268c4e485b912fd0d6e0bb825305c2094c276836106be0d6c3d982df0e8e094c266c4ed0a390d6e12984ed0ad90a2614484cd0d7a05dc12984ed06c20d7c50b850529e61ecc3c284af10c6040c4fb92270c6211cc1bd819885131f6c0bb40ed8f7e1edc3dd87690f721fdc0bb83f704a613b41ad836106ba0d7c14484d10a621bf405f8fdf071e19ac2678505206212443d9852d12f2047c80a8ff1318a03b479196511d81133e0bb86fd071e02fc1a886c707ee094c52489db2f4e4be44c181030c9e3ec419182a10b92133c0d9854c8a630fdc12989ed14aa64ec4a044d18f7205dc12984ed06c20d7c35e87b305c31414283898485131eec3b487b902ee094c276836106be1f6c26882890d7a1ecc282896285131eec3b483f7122d05de144825309da0d841af82e10a6222dc4588505118215243dc87b30d7a05dc46245498512094c1708531118222c41fb889b06161acc4658549112e5e84168889311065c6c32a81a50d72222437e88a50f5623122a4c28904a60b8429888c111621acc25b88ca8a630a2446086b30512232c1fb888f11350b8614482e104a50fde144825302fe0fdc170c8a5115614bc170881687ef0fdc144817f118a14c41298549003660f44584549851224721fbc53105120fdc0bf801b11810fde1fb82890fe50fde18c86bd0a62094c276836106be141426287b111da1dc443688171f12489c36a852d0c620fdc51087090d7114c614486b312ad133612984ed08621a3a170c7e112610a26144825309da13344a686bd05c205ac49144cd84a6142c276836106be133429886bd063213143d888ed0ee221b440b8167244e14b433a885d142514c626686f70512262c12944cd8512133435e853114fa0a2453288790ded14c626686bd0512094c28584ed0a624c2440a86708a63133435e828904a611e453e82e10dee142c1ae816f2c66047c24389bb0d160b2ca43900e899b1bdc14482530a1613b41b0835f098a1ec43be886d0a92133431892270a6258cc53e84b7137514c61af836104a613b428587b110da15242668631244e13143be86f7051229943268531023e207453e464d85120d7c1b0825309da142c3d8886d0a92133431892270dee25ac53e454984a6142c276835f06c213143b8828902061e14c8f81191325133612984ed0a160d7c1b084c50efa1bdc1448473099a0b741858311063215244f68993023e21544dd963314ca110428f945502b6241425044cd86be0d8412984ed0a161ec44368289099a174c77f8a2706be0d8412984ed0a161ec443685d31dfe23b440b82890c99133612984ed0a160d7c1b088ed102e1ec44368289099a3bfc338ca270c9b0f6c52044cd84a613b4285835f06c213143b88167015223b440b852d05120fdc51384cd1392193419c895526a6585c48f464d84a613b428588ed102e243429644cd86be0d8412984ed0a1623b440b84c50efa25ea144c64d10d2110427f89190ce2147c36e9627126e1b8432284cd0b820a2446844cd8ade133424f49378a3e0b9417586f92c4a065a36ec51f088213fc36286dd26c2195c17282eb032e588c37c467192321acc54186b310d2113c32686cd0ce121a643489198e221bfc49b486984a613b44349043129921a6129850b09da2464476881710d214b24a2c32506fe622c2c686de9233094c28584ed06b60d7416f8ff1202a21a4296902f102e0f3c3b4988b2966059c82e8f99043e246419286df125716341bf491984a624ac2588918926f1acc541486984a621a42188a0c8def1acc4348a448c9b094c4a2864d10d2263a326c95b04a6142c37b881f0c991bde4ad82530a1613b41b0835f0efa193440a87b305c205c40658a3c8c9b094c276852d126e2882268c64d09fe094c27686fd00825f34172830502ca040c23984710b12134437b86f90b920ab24adc16b02ef60f40bb8186928b094c276894d05be142c29588170ed2059c17080e31e8d21a612984ed085a21a248ec17f11811fce0bf88b68d671acc4a282530a1213b41b0835f2c3e205c296877510ea05fc46095cf1e12103c51e46b3928a05fc3f986b306c20d7c129961f10ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79410b801d18e6156412c8cf317ce58343b3930910861c34bdf86051c8e2cec7ff9713039e365200ec217030a079410b854d00e2352410083411cce0d7c737850902fe2cec276831127060cf4c7a8167102a00722a6c54d0ab30614733454d99e60c74b7186b2842f07946ec825d04b631cc6798be7042e228c737854d03020d1c0e7973b1675153673588a31cde0cc438e93cd0d6e391c355903706160d34716970f1675085e0f28dd9042e39bc733850909da0c2c2ac852d102e1da47c28e2c842f07946ec825d18e6096c6798be71cd60826a368605069e1c14b2086f50d0208c20f2c21703ca0614267857f0412375c12e8c708413228c38e854d279a1ae435b86530432086c2f68f3d04121aac1a395c48aff2d6c12e8ba68a9b4f3435c854d0d6d14c62d986aa899f14c449241e5842e061410b81e50ce217d42678be511462ce442a8775261215fc3dc81a5056a351a338c1e5042e17d445181810e3a1adc335877f061a19c44108e2f2e1e3922410c4f90e965092338c77f164a2cf458c85132dfa5d2437541d183a2020c0fa45f5842e07946e088a31bb6060457f833d06325c3c6da45dd9046208442088370bf65c3c2ee41e583ca375c12d8cf0899f060410b41e5842e133c2fa81810e3a1ae431886b7279a5fec29286710b5608c4444843701b60794305855307065b6c8ab915529364502338c71d0c2e174cb3380b110ba36d22fac71d0d721adc9e685290d0e101411883f50bfa185a267cba704b62dc2202c6b7080a1ae49e697f12e81085e3388e650ce2085c2fa84cf18de22f40bf8e692c2e2cdc47697b88ce3085c2fa84cf02fe19c4460889b1d9a248cc5148c18c0a1c34465842301de234c30d48bd8e3e1814464861c8ce3085c2fa84cf02fe19c444c889b956e17c463a4671b2b60ba438f83410c0a232477e888f0c9a43f2267c4cf18de096467744cf91de05fc44d84ce8beb085c2fa867111a233ba338c31d02fe5b8c59b8e692d06024c3ba8d450ed20b1c71445f5842e0c742fa817f32b622f446288c08beb085c0bf84eb063a5b8c2fa8671124717c47364671964a2b2c2fb8b3c8beb640c275871f0ff217d433885f119e919c631a9309102a14b435b93cd08465c8430e45f5967a13d458c45f18a1613ac19e98f51f1203bc07198c6842f085c0c342b5861a568cb2442179246085c15a825d18de24bc27c867118ea0cc427a8c5d085a23349d78815102e17d42f88871261e637444898390c421c962bd87248ce3409c63842b59baa30e4b038dc0842f0d3449889410ce22f8c73480930662600c6a297f52ffa1bb472b85ef26825a5c9b9980b038603446c881d7056a085c08f868f83d6056a338c34d02ba19c4275864d0b92205c40f87690e8259e47178d2d2b4618f2338c275064219c43474941869a18149a081c30dee0c84173852304ee19ac4a08d4517c6155cb838d9092830d34302934103861bdc19082e70a4609dc3359027128234b45e285572e0e35da4a0c6691c8924c66ea8dc109d60b5c40b87692cf236d2491c53112462496601825b1871248e491825b19de2dc44928cf509ea3342492c4f919ba0b5c40b8ed30352066467849239baa32cc5d389231bb615246e044f5acf24d6427a49239baa370427582d7102e3b4c0d481991bad19a6b3c87690cd1210e737817f10862cea48fc31102cd247616b93592df9133631a9309102a142c26646b38d6639ba48cc70906b1245e3fd93fc921f3a141f0490d86da0ffa47acc752c0e3922430c9992c1d1a2e09d88610d165792477cc032c0e3372392c725293123b60658e4291a305fc59b835f2f6a39a21afc70d06bd232e275817f117a14b440b87692c2e31c2464c71f02fe656c174845b0c0a56744398f7f08725b9446180d70d0e5e44007968b2bd25aaa462c42d1c892306275851d0a5922f62819903100f1c34aed47978f2e201a455c731100d1dce16b87732e251efe275852d26ae203a267ccf109d622ac26787be916f1da4982482f845e20bcb4148b1aeae1dd2267c42d099e317444b86349157142c267489b863213ac44d86350eea4c3c36988a58c625e4244dcab711335e2cbc847bf8a5a581440a88c9156d07963df81e4912f51d4b064893af0659e2447c0b1015e31423a1c50b0e8618d2444c71d0c3d210e3cd8e468bb317643eec5fb10861f72441c5132d3121e636493a890d31bb42f7882c8eff0cc41978b3c8e4b20e43ee40418e4a1dfa019c0410065002e020800a8e4b010439247dd80821f72403c041100d208e020882290430104410473180821cc2394c0410e51217612d8cd090ab39143cd8e6c905f24943ba481d81de5d5a3fcc31d04a51d6628a80cb0eb11fce278863b305d1fae21b861e8f7f03240658cdc8f633c243c2d55501e51df61eb85b12cd91d2629f92a68b930b5c2e446f784020d340ae86c70a46409c13b86052d6e0c0c9a0862b28fe1a9a359c5491c8d1a3e69c8bcf05770c8415d81a50bc2560233ad8310fd655ea338d33b0cd3205c466464d885a10c470c45c98a5a1424724456d8e3e23ba2acc42d1c8d153608485b3039e1aaa2a4c42d0911099e13380e301de61a2298c25d30f5147699d881689a309a49f244cf9596096455b44bf869a04ec44c81dd0592120611884be88f71a1c4174405907a1ada092c321034a) (ReplayFast.packedGroup 6 0x186e45e812b027a199c30d89bf0962397c71e86691c4522f609e84ed117a0d349bd8891094a19ac46798790389233e4ba9658917b04ac09e86670c3626f2333c5250e46260c96f461b8d3a262a095c5eb0a4a10e40954569a96608b20dad3870032056a095c9650a4204ac3888559128a23a427684c9027a50ac250866b2ace233c4c9412b825606d4095813d09da25944d785090a5a2054438852126f6251c22485690402224447b89d132165fec33588f48ad313b44d785090a5a205c9878568836b13b44b289af0a1214b440b930f069a15a2095c9650a4204ac09e89db036a4dec4a384490c3623dc44889d28c3704ac0da937b2fde22f20dac521025604f43338965069a26b42f7861a825704ac1a497712ca6275cc85412b827a14840958947088e112445e834d11ee22444e883ed0c32086c0da89c328b922f64b289db027a13b40b588bd0962479c12d88d70cd63e344128991195104ae4b289db027a05ac9bd834d0256129435688bd0962479c96a988d24de4b6c0ac973f133a4652095c47928ae04ac45ec9971eda22f2095c4b123ce4924937899102561d8c3c8885b25a9276e09e84ed038a0c2c284833131a614b412d85ef102a207c43887410dd60d5433584a528ae11dc4ed834d2681276e64c82d1190d27666d297a71a15199619284c9088e1b843329360928f04f4290942b128e12824cfcda3133e122465548d7a3ce11e496e84a50566515c09592490ec61e4446b49d7a8ae11dc9d9855d0d1a051c13949d58dfa0e3a4e9d94b008a65024e8c1730949273e0588db89363096c6484983930634944d897fd1c212736024940293975bf4644491db0ca247429788170ed213b44e48d1691a3234429784311c712726163991f021636ca4e3cdbd058e346a4ccc52f102e1da4bd348d1902e1da44cc97a711a1271627698b71306267c284852d102e1da412d8cbd058e321a4e1d539045926fe4de84330a5e205c3b4930f130226fcbd38d50937f096ca4a8c90937b4ddc185931706aa1eec3b4930f136a37f4a4a8d24936717a4c9049ad89da26f42848331275e1bb4acd843310ea21c44d9930f135a116412d972f199126f64cb81c5086612c496f49bb960a36f465d89b988621d0a15ac77526121ee415a49b79b6613d46e849b59be20b1c69349b3886626c612d8cc0935f374c68d97fd1bcd26b63b392f8935710c458349a985ca52224d3c3072f4e0b44bd2495f864a192c4af49a58962362c29c8b3093472c4c29c8d70934323cc583440385a2100a4c9c993133f36bc12d8cca933b1e9c92449999ba6265e12d8cec932714249a18fe693234924155926e8567479c25292dd0566515c924498f8a16619a4c5c4a52cd2552479149898b9a607a4c2c8370a59260e258898184b633a2383c707166125fe12d8ace92f765546704979a20a03ac852414d845e08b410181b3036204340a681af02fa111caf549779a2e378c31d8dce92eb0d442f085e70c82065c306966892d717f42e84967b216515c23b4963899254224adc5d10219255e305861692ab37240668cba929b0014ba949418c2608ba40dc0a72bfa0fa41d04581abea206c2c0928492630cc419d99188d5f10b42188e1e8ccf179c1f684a3088e199c35748f7869a23da497c44709452496362852108825edc485864509c616c435181a32ee20fa4a2345e3af6e178c9e0492385ae3722070d0a1229a038487e45eb886610b42188de88bc717ac2f183a0923b10ccc4a48f58d1a5dd43744891a8ae55249a046758a42034447a839e8ad315a433a8549112236fa47ac4492ac123be12d8ce491db4c244389797284a047c33584a50f8e1e52469c1432a15234612d8c94919713a42738e229193096c67048c59a7a36142dcc3070b712306bdd8862917b38fc2a48cea8ccb17ac332489b8bd24cd2448d4951b8d214e2cf889130721884429488f886238722b4d85f197232146588569195922261f585630ab61a8a42ec201045121566d885f71959210e21684311b6120de21684311c351dfe67485491c7915a6a4a93570ad11c1e31d8ae08e0318141c246e780ea00a233acd0d190a19d468745ed8bda1b9c5f245ed8c9a1b9c00e84510bea17a4276831f30320bc41a2822b034a38ac21885ed11c11b9e2fa801d11d6114418f87f90c7e1c04b7d97210d6d1ace19a867186225c3a326c17f08a117d600e871908a117b640b8769058e351a2e4c21b03ba093a2bfd0f501c645222b2d7930f35133e0e7980e88a300742289597099e15fc2b2825d0efe314455b870718b9159657f8dc1019636d461c8aff0aca376a267c01d08a2565c45184ce8aff0604228c4511baa007412d8cef1cca156412e8c6e8ab31c442f488eb309618fc10c454db0960ab2228c4510a9a1564276888f0afe237c40b8769318915fe12e8c508ab311442a686e7003a0c942f484ed0c9a172440b87690ab24cd405498c48ab3096cb7e8cd08a9b114400e854d099e23d432381868a9b007419285e909da19342ac834b04024cd4024940310e615322acc4ed04b6334448e8cdc88a311446da454d9c5e5bf43b488170b91114600e8dc109da0b5c40a88170ed21f84228421781ee085a228c50709da02c47c282c71f5a548c40683e505be344c2e987b32f2a11446e54217825a002ea17800a83cb17ac2f1810c803b)) (q (ReplayFast.packedGroup 6 0x1c140d882a313761a840f042a3908613b428488550a5a205440b87690fc21a4c2fb96791b8d078609e812b122a06c442197170e0a14941518439133e1ef494991e70cea2644159883d03c11ef625889b731ad1a866de98b11b92255428382d70d862062349ccaf1962053c65641c189fe070233acd5d1ab20db46ab461b8cea186c57d46758196033456146658a3e576a2f1c2050219012e1ef83dd0c2654d4116804b280d172e1909634829b04ac2929503030e249cb3497cb280618040a641b3830e1b1c00ac9751d9e061c190892706a21a4c34c97cb2d9e501c17b81b3002905364ba83510a420c84b3485fd02990a8e1bf858d054515e69f58618889b1fec11742df92ca061a0d8c525030e04ac0d884410642057429082df040256241a696870436094412696cf083f08c42d985b5093d103609598c90882149408c813d2856242c2068ed5082e1c8c20f844d04d23ed2226c5b10d465f4c2b184730c160f3c30e441fa85616c429284390bd6251c9c395670ff6038220bc441285604f448585b12a060c8449389750d265f2c03a940d035e261c0d9896b02191036b16808b2acd102e2208119082e04f4a15890b120a056a0d8c5250362061a1fbc33106562bd20d8c4ed02560c84292815d07ee0b5c40b8769318a02a416f8201069a5a1cac49335113621742f087390a0200140d88674880f101c11442df89da0fdc16b825b102e1da4b7e8cd509da0fdc16b88170ed25bf4095825b2e2e0b7a1fbc12b03ca232409589652e2e096c6728ccd09ea338a16fccd707ee2db20f2c34d0402540c09e937b073e0454bb9815a82cf141c1f28427083504ae09582df03ca059c20584ed05ae205440b93090ed20b1c57c86bb2e2636f441f8d5888172bec28584ed08161da440b88430a59102e1638db082cf079422082df0256102c216850709da0c4416b8815102e21c43f38769058e059c4e7942b0cd61ef44c98d592b86271a205c2df025637146d888f312ca37220f2c2df0256102c2068507085a13b416b8815102e4c243f387692f4e234433280cb2e26374cc538d5d0a3e047c0f2440d9b7e2becbfe97a71b8e1d9c9848635195e15646e2440b82560b7c20584ed05ae205c3b489c8881736fcbfe8dc71b8a27546e483f191e636c216fc12b1a2e04ac687842d09da141c29688170ed20b7c1f889b31a310fc6b3c8d0c85bf04ac688812b1a1e10b427685070a5a205440b87690fc234340a7c4ed0a0e3e1405883e51f5a0b7c1f8880c8257053c41b8525030e053c276812b05ae205440b88710ed25bf42058441083e103471c441f89da04ac16b881f0e82053c40b87692dfa102c69885b9125235ea205c4ed02560b5c40b87692dfa053c20597a71c45102e276812b05ae205c3b4814f2dfa34c20f2c69d13165cb2095c15d029e15e409581e5083e394472984f51c3507962768e3d1ca61134bd3412b8a42057409586c7124e172c19285e3088213fc27180a3081650ac2d883970d2603640eb81e52c3a0df405b93348bc7172c2bc814f12de38f44d38d848b9715e40a785cb1252361419582d10f1e386a2e5ce3d2ffa39422bcc14f1a79107e19284ff027a17a445e89250dc9099e2e586a0829f053c2168431083e13b41338b14883f107c218842d0ab2122612d8ccc883f0d54218842d083e11043ed86af06623874bfa840d881a50aa20fce172ffa38721aac431085a34aa0a7c525030e122409584ed06aa15e40a7850705ae205440b881f0fce1da43a0841f2dfa5e9c2dc8d748af30c9409e85e2829f13b40a7850911e614b440b87692f4e385a0a7c9d51c825e9c3b487bb0b723624348814f296a258c1ca87110af10d5627688530a0e0b5c40a8817103e1f9c3b487412dfa16e41aa84410f7a35f4ad189930c7a35fa1aac4ed05ae205c3b492f90206207c3a085b92f4e4c3c40a87e70a0e0c1c09e899312be0cc41aa815b2b46022c5ef495f9b1e224434897512e5d214e276847912be142419893af11e614b412d8815102e207c438930f0e8263742dc88531c39257e4af84410f7a1f6c6c4832b05a21e3c70f495f92ca3954bfe8e40883f1a441a49771029e1ef4a5a80c12bfa258c2238389072a594c4af841f03ca043417b85ef0ba112262928187130613b416b88170ed25bf44cb89d51a6a12242ac89ca932f260c27682d7102a1f9c283899309da0b5c40b87692dfa34cc3b496fd1eda34d24c9c927018204f43449669131712942f78389083d260e276826715b6260c40b852d0a1225946a049838ed25bf4695498186625baa4a2c4410f79247656d8ae509122b0247acb29168e122456748d789da099a468cafd2f4e2b52467c707244e21b43db92ff0a591c1e3838b448257149409581868ccb2bf435d8dbe8c370324657412b8256110409e89472856242c2d89567270e005c0068525087202dc089412b825662dc30d812b1239186e30d88bd0cc9231684480e7226922f6192834d0696226c4e6937a8ccb149421c812b0c36199419285e9117a5dc44a384c90dca5844a98941c917b271429788d1102e207c4c087690e82266446284891395199649386ff0cca251a448cd552f4e398a333cd532f4e398230dc12b0cc6149430d986512ee10e496d461b8a4a10e40958525117a186c1a6937b128e034c0688891089200a44e988cf0e45) (q (ReplayFast.packedGroup 6 0x503c0988fe3020e076c054870d0e321844306877f09da08ac15e948b02ce08144b183e125fe0564296961d102a205c3b486672ac6012a0b3c5eb101a4e1c3de4023802a0c7400f8f7100e208041a0840b02fe10142f181a7018218bc38c860d0c2613b40118073122e613c9c8938b0452200442a822503d640dcc238581040a0f7c1c492ff0a5a20540b393830f96263a0b3c1671651160627682010bd650f49c38581296e138c281852d102e1da499d89b4834f178c00a801f00e205fc1a08201080a0c74a0781310b5e1c64308860d26a608ac05487fb00921ed4bb68903040a13b423c855d25fe14b440b81a7074a0f842df98e727465de20d3d387070616040d3478183ba0d5a0b3d87f05ae20543f38167163918be100831d0c5d1dfe1a08201063a0c0c306893e890309c40ee84808eab033454d45f78d8e1e020d7c2f7020206ba00fc0150e1a007c2028bd317e615245ba45f18aaa4cfa2f1c70d002914e667086bb0a71157684f80e7229514e65a3874319fd007e00a9759003d1156297875501e50d5e34f82ca85bf111c3514047834a05ec994401f803e011c16f808b02ae1104043815906ae131c07c4357844e563a16fc01f008e0054202870d0882022c043808302ae05643499823070611bc23982cf12c616c4be942038406029a035c06b00de563a159c549169106562838b28803f005400f870d0e325634bb8840509da08140ca8c9119aa23cc67f4205885a10c43578e1d0be22c520cac74311e9007e0238441002a101400f870d0e32240c0fa958d243a0f7c21181952b1e129448584c70a0619aca108471020613b42968815102e21c43b482050e860aca102d91f1239065690e844103d201dc24f9379098e15740a9866108e1007e2928439002a00bc00f811280973e2448f8ae2808f065400a852505be5c0c0a18357063a10e4481804b008e25041ca82f7040a0b2434b810c823b111c08e42df832a1494b818015063a0b7cabb804a85bf278c0ca42b3a84a33fa110c1e90941069ebab87691369007e3fd81f5003e15749bc401f86ae0c74bfd81f72b1a500405b8221003e61320cac0150e321c341ab8405063a617c0ca80a902fe069c0a1804700fe00fc04597e7280200bc101809f10f217ac47082df102a14244388227094a19ac34f947f0dd208c4c1185ef12b5089ea2b95670595011e023822703ed069e0ca80150ff605fc054871930be1c341ab8405063a069c03f803f0116055c0ac97e7280200bca9c8693003e080cc118303287217ac470881710321da43a980f305661294424984685671a4c045956727d6178cc3982b31949069e0ca81a708aa14e20d3c7fb0d26056c0d3986d219514e600a817f0e32617c3868405023e17acc7388e1134a20544d1853926125e5c2fb8b2888ab55dc1ef4195802a1c64c2f870d080a0c74089817f0116021c0ab838108aa17ac2bf88e1102e1da42f184a50d2e1a7c11881948bc7022ca2b85e288ab044c04580870702020cc2f86930bd615fc47088170ed2178c25297330d42115472f88cf2cf21d0c66745e38106022c9c398710e5a199c22a877e8353132426389632ace12820a4c149113d0656116822f0352178a08ec6970329011e18e814302b6011ca429407003e069408e48278a3e209c90e9816880b005418e88bd26961012317d353139a08aa202c8bd002a0c7429294f5080a0d6417897170bd223ac117950f0ff6187c35b843928225982202c8bd002a0c741ac832905e20bbc0bf94f500361adc1f6868d045e036c48a87fb26f21014c1f96610c5d101627686b707da185c2f7861f0846101411d42df85be03cc3a787510ed21f847c48e631c76053c72a49158a4a22f435b83ed11f310e430f42df91f2032416f48f9965a0334569423b84764ebc5bc462f8c5e185c117822b0c1601242a981be82fb007c008981d02f918be2f083ed0c5d23461eb88c707bd103635b840d0d711156468845508ae05648cc48d1a532056422c9186918f0114c8047bd8b021ef245ec71f00292156100831d2b2a4d4a429c0db02fe005241ec4dd08152036100977d011a010cba647db8eea4c243b4930f102a654a29ccac50a7232623decbb1177e13d45de46a1834a5ac49944693a43a5044252423b8e862a9c19d823a8ccb1874457860a847708ec9d7454fa79a153a20fc41f210203ac85d441f81ce038c837440d8b1e0e82205c4db30260c0a16fc0cb19c90a8e17c8641021a18042e041e5819a032459441b18bce154c2a888c712ad05361e683c1211904ae4a582f90219033e1f280cf1ef500562928187029a110400a812b0642057429081b1040256241a696870436185c20f9340836306c4206814c8367379cc588f88836304ac205814d8a4a061c0d8884309da079400a812b064205740a682012b1219941a696870436185c2f48de50a1214b440b933b1bc505360d881e5029a0054095852503663f7a0f2c2a303ca04aa151c12b2e2e06c429282df09da0a8c6e48de71b7a0b5c33ad3592cf1105e30995ff04610056095801503cb14940f2818683c3148409e88f6802b04ac00a98c9036214940f087232e36069447c41e1825600542928417030d00560f08015036205362768dc505ae205440b87690fc21a4c2a48de4802b14940f094130a4a04ac0c3801502990786095971709da) (ReplayFast.packedGroup 6 0x25ce0bf846103ca25cc22649af8dfe1b8a4d6c01508990c260d6989c83cb11840f2817f1bca0cec1848015135a19ac47e8876935b13b4c9784311b7107960bf81e4934f12acb0541e588c2269cc7097171bce0c842768dc903ca0b5a4d3c461134d1c9619d84ed1fea566c33686730be61c924c8c99123cd269e18497170a92371c27a8db086131524184444582e611124d2c4312c091c9628484ed0a56205c3b4960b2cf21424276852b102e4c3cacd86bf06320164369866f0e49268e43a881726de64ec64f499fac0e322a230c25b08c2338427682d7102e1da4b7e8cd4933b583460347f58a121fd24ccd61718c1265eb068c629327585c636496f9cc24cc463f488b885a361a230c96f0bda118412d971709da26cc3888c8d0a9a32242558c9511165bf24c1c677325d25be230825b2e5609745fb470fac1a3202230c25b08c2324c12e8bf70e1e32540cc97c7224e608c5b2470f89ea3222230c96f131600542f68975064211844c1802716f2205cac8870f1995262e190815d069209a447e96ed2dde07f24c1c9832b220c840138875102e4dbc3878c9893070c845b3936f004e21d2230c3211a0213b4185833116ee0694ac8971b19d6396421e8ff508c219dc653496f93060664be387052d3e25bc5a549839306636412e8f6d085a2ffa4c1c25d181125d60cc87052dcd25ce0cc87052f8e3f7cc3a896f835a5d024b5c2d71829257e16b8d8892b71c14302861c92af161c30b494b829a252a008c011001a05424aac327060505364aa814d11e925561dd83c7079242424a6d09f311a0ed484a494bb22a42724a1c04f070516ae2d5810c92171a94be985b11215250627f86450bc521fe474938689530b9c254426f84de0444acc44f389e621fa146c6ff05f23f7c05f85ab1285064637f82f9051a064237ecb8704c62e5a36ec4410bed1186279826929de0a74081863108c11a6e09397452c65190628b97dc8bb70bbc17b826d0e7113be1038138854700a40eb86fc83470f94277419785f21bfc36e82a3032e1904322989883230be437f8943034617940c881ca8a731bfc4b985da88430be437f853928521a6c210428785a20a1a486c10f022a00a236ec4410db90b4ebe28d4e83230b4ca75418f831e06443d744ef8a1a579a212c4ef07ca109448646878c0a3dfc3439694927f13ec238489b913658ca496c5e70c3d16f618c85bc925317bc40946a1834a4ca435096e102f524960e5936088f71c2c300847a857319dc15c491d863a5dda097c12f0ee91ef616887bc922b13dcc6249038a7e49c20a5c4a1094a111ca04814a91eb4a5496a83c3213d1076c72871b083923a62d69457049d088e111817a919f02c417048bd819635ca45bc4eb307114e637f82f90a720a362a8828c88431a5416981cb08410a36300828c916710b470b48ababee315a31fc2070051153617c88e911d6612c2a684c70c7d229ea7f8c30913f17a430f489b8ef621ec6af412f8ed24c3c097463f8c7e1bcc300810c84131c1430282092dca56b216ec2dd1f09225637f88eb05f23f7c05f85ab0391215e103880c88330c84100841910ad221e17b82e9053d0516c058b8a8027073c45480131fc60514be4487790ee3582435ccb71bca55ec6e24855a6de2bc2283c5050a0e3922429c331065635fa424c42d1c39206662c96071c3d157e2af852e8dbb13fcb1386dc87b30dac1ec47bf88621efa408c60323a5203e0e781f2901b0d1c9f948018c061872011c0050045147e28f88068feb141c632412f863264b47c4810301520a7c097822e8edf57dc18a876e8f971a44303449f8e1a487a240c4e9090106de28385091659046e32e811b036d0886110849e8dfb13fc49643db8a0e0f6a095c6fd02551ef619a87f48f6b1af444a43db89d20f6a213c03b2985041e21381068f03179c30c42a38dfe0a8a149c2931299153637e854c899f0d1c267477f87a24afa22fc71108bd1d0e38e86b88e631c1448346e583d6229a1fbc32f07ed1b7e192889a8bdb00542f646678e0a252a2d2c6ff0b4919961008fe28cb315dc459462f8616221a309c34d1021178e19285e90dc9176e37f82f9064614e40e484c90dbe17940e586412d4d1606a7f8c348a730c8c0e486e086e32be46de80951b610dbe1b8836f115512063df880f0bb61304435444d84b230f2210c3230cb21b7a205c421324109e618a826304f11016c708cba8613096461a42df86560cb46534265aed6194c086423b87d263aa112c311061108169ce83dc8047080401141e5902e009e987802682cf01141c34027ab2622da00fd213287a08aa00ac027002a007c3894027880a20dc00a801f080a009cae6817f2df6059a0d8c2df0949069e0f28ce101962b3a083c5072b15009e4298015063a007ca7a8405004e0d640ab8345034e08142524027802a0c7400f94f5080a009cacf817f0bde0d64b71832909da041c211823a804f0c74a7a835905e20d140d3982d036208940fa8205004d08962d78265089a4de2102c6fb0b5a19920d3d3390b56517a0b3c8f530fa1d0c29c4131867e21e2083d80701e203a484040c7818e030c398404ba6c21b7c27f96108047076c24080df0605007e00a801f0682080418e8f710046050c43c8781009608c4317404b803e008c00a81430f023dc4100831d068221e4038817f080a)))) (q (q (ReplayFast.packedGroup 6 0x11e409e937b0a5e246c08a96c5054a0114021843902f603842f592df2536079c8cd85852aa60f0497140e18d5a12949c28858816717ac411404d82fe02cc026891b11561ce2026c1150542010c026815b027a1ce2059c17f0166246c0708119114d0386059891b039205fc292872301760d34191897511f619743248445037a086c0bd825501c24d9c79e861481c31f1c1ef80e0864702cc48d8507130502ce0e4817f0a4a1c8c05d834d022a0c8c22886a50a0e260c4ba88fb0166055c0449861104502ceb6280b301c31494391986101c1260e21189308647148409e937b054a251c2209871064525d6228897525bd25ee1498207121925be0ac82a1008613ba313c7c707bd13be0de845f0d690a6640b8769102a21c4b068b6326de2d3a0d5c1ab03ee0d340ae8005052a189c14c830309de056a0d5c6430ca60d3408a81aa92d33964b6a8c46888705ec15443618d4a1ce4b5f84432e0a11140d6836103a200a248dd50303c1241eb5f81390052020cb164361840e0d820d5c1ab2d8a05ec1b047398a0e1144276873891570464b61473991f614ac40a881710e21da448d4323854a4ecc0d842a58112056a0e4c6c506460a94134813b2b6e58f4a0d820703ba24340e4465b9b7a4dbc6ac42a5ae560a92297c521027a540c47b81152f5a0a82152c17f115625ec22886a50a0a0a9447d896902fe22ac4bd86a5054a23ec29742a5869a5e5432d82a508864eec2f2844505ee1ce2297c8ab12f614bc40b876902fe1144483896e92f70d34290813d26f6540c47b8115010e5b12455c17f11c222aa4bac50512d310c4216960b189923864708842914f114428288fb09da229c29548ab82fe22ac2288505126313b4453852c920f20544388906923725bc483d36f101923ee228985d0956097463448e1886210b446ec25d189922ae1a6937b01a603444869503038204f40bf815b0b2a17ac455802530c922ae29788a7902e1da444ad60d16bd208e8f592e5090e4b7a03ec15900fa2432406cc2d2c0e36123f8c6bb18510a26afb8abe83bf0c6c144416389da58240b1407d83be01f23a6c7c71d011c6e2d984a4853b09a44068005053914debaf8816883b639420e871b0e9a14da283c5090a0d1116222839e8fb74e14a7147bfaa6a62ca3a2c3b3257d0e3632182950c4e0e32384c4c7312d18fe31f976c8613479c24592b285b70bdc18482da8d57086c30c411baf3a046c47d41c9869a057433f81c9053d199e4cc8996836306c4250464f86364d2a076c07901d9117e2aa85510d5501862f6845f00c2025c0f2831b096713b4b71990309665b7c4dc87752e7a3142259cab7134a2c6222fc0610966079404b84cd08be005444283710a12269427a8abc88bf117c29c80150bfa205c3b494ff157517f6274843111c112ce04b84b300c20054442864f087a17f2327c8850c9e13b400a850b2dbe1dd43b488ab2c1a1184627464f802a117c2fec5fd103115b611096608967018404b81e50ada005400d8259096515b6442856c8c5b582c2848b468843108455e456d968e152459444b39566152455f4421ac0e2caa030c451012e07942108061099a12ca1b8cb490f562afa030c25b00c20dc2210c4210ad9088690e82208bfb025470d456d935a025a259c0151559118618c87da8843096c04b40618e0a0182159c2b31655100627584e7166504be4538da0812f025c0f28027158204bc2108c850802246c3fc8c952eaa320a210c1e5004e235c56044018bda04be0138bf7004e267a04bcc91004f025c0f280ad06361004210871f2e2e1fe42b680150bda0bbc17883293206241c2768461025e009c4d1412f95a632a4b198127025d11865688d01194e63dc675867711b90a262688288887b0c6c230983e8843108425984eb087a226421044b391322aa2210c42109da104c6048d012bee1d9c984879b19c5117625584b1198510f660586bb17fd108656884138c9e5e42200c0ad012e1c243a243e7822a056a1b7c1e51559048e38284b280c3199c7cb80610bfa099204bc123012e0794567831b07ce301c2f6850b09d60dbc296843119a90f9e28587bf19a90dbe40a881726124f94b1982691949048e04b81e5159e32dc275897a815b0794397409783ca025c5678cfd015a21946748cd5095633c42f68539180e33fc18a833d2e1e3382056c4ed0e32142c18d852b102a205c9848769133a53d42f696331949025e0f28097159e33f40568cf1095633a44d7823919fe5d5465240ad996e070467484e712f5025e0f2862d159e33f465b8cf1012e13a466a409792d20cbc285852b2bf6621440b805d0246049c3f087f1194a108411c8cff19d21afc7fa959b087a19cc33694f3012e171c20985fb10820f9c394882306de117421880ad0af61002316ccb7002a0974603446185de5d920f2c1e508c218b40bf8c848c5b05fc65684e9086218b465d8cb7112a00544c58451192e24c44c148958c5a32ec2848cad086258145fd462d92ea32da0f2c17f03ca118468b81e50c5a225423097c70332449cc118b7c912b0794230817f112918b60f2846102fe26d2139c62d04e526d612c8c0e92e7581c6a048a9a54e4bb4917950d258d07be0f788a930a1225668785491a3503b607694cd2cd107960bf81e48cd3205cc9d41e588c207944b98975112a37146f186691b71) (q (ReplayFast.packedGroup 6 0x564bc682f704d24df4060812901c2115206fc0df02a213b4caa415184ba2d5a06fc35301bd04a605880af1561046e580825d15750456b038d5a8207308c3b98c3481eb10b4065898e81bf0134c40405780ae035e292804d1e4a5ddc0c3407db15262b425597551b1501de31898ae80af04bc292804d1e4a4d2c1a080df02ea13b408080772a0601f408c811502a6015c31f98fb01ae03d408940d78f8e1294b9997890aaa5a9202bc153023204042768525009a3c9402b80d700e601d4252973301ea040c3019339048a06c426b96868207093417b96a30c3103d6c8484230c2214b412698fd102d035e4869345040e0a4c053824d0c22183406b80e1885a10c45e040d783ce43e45af40a78f8e1c6ca3e407d8a4a013479280df025e0d0403b810102ea6424276815b00fa1104b61865d0c92086c05382a9049e05ec38488b4814f050406b80a7040e0932053c4410f8e22d426380a708460f7cc3040a78a5a16f440b407d809a149479280df025e0d049a5807702b60504070807d0552093c17b86112a82044a03ec525009a3c9406f812f06824d2c03b815b0282047c27681750182613c06b9513040e09b403e86110436029c07a9441316903d61f0814d1775029eafc862d151901de02680a700ee056a053c17509da0404026810301ea63ec08d80732da21d9c3b4930910e2205c053879505ae2ca208dc113084606aa07ac119003a0134c84890d040e03d4c5498ad2eaa2032070c0e128fa0bdc301807c80ef0044a8982ef04d601da06fc525009a3c9406f810301fa0c0417f829d0c625b6c08040df84d256dc1a38175009a569ca77815b2d3a544ca2080df0286613c33f9903025219242e4811a825361c49b8841d07ba04a207ec2692b6e03f4486407780220544a89986f00ee52b20d5d2ff126105d6292804d1e4a5cc4097c525009a061a070d51301c20a7a07ec16110ad03d6276852b102a4c2443880a726de4e0c54940e1b0e20034a3e40a7954e2e74b898bd680fb5a54128855130e2613c42f404d80fa409c026407d809a01f40bf85252d42191c026807d2cde034448680a712da246c043804301e9029e026807d2cde034448680b3014e0ac4043967f02720e7c483844b26c61a9c44396b6814f013403e966f01a2243405980a72cfe5544150817b0c460382053c17f08a21414026807d2cde0344486852501660d34363815d04d204eca0d80a70d2a090c124830501fa5afc2ca84ed087218642e998611d5e040207ec0fd08a104065ea960716c103f6276850502020a84318878b0b0e03f430c410189da1414c508619084614b440a8101102d04a6c74960b16a501f602680b3025201f40978f2302a605d440886d110e610544434175809a04bc791815300fa02cc094967f069a489415488870c460754127412f81a2034c48696c4825309a409d95b71e465b14068890c821f04bcb7e8df082031da43f08bab0cce09745ac814f16a903d60bd973481c35adc35340b38a4609da053c26906c90136026826904ea04eca0d81dd11fa19acb8382a7039205fc0b580a702b25e3c17480e12e4e5b04228850709da02cc1509441008655440f8966d0d7215c41d284230c2214b43098815102e03d408088710fee1da421d810f09562e94c3c89930e1d043ec2c848f00ca04a43b188330f5a043c0d9825d16c5043e37498dd0b420b542db92748167072413a804d04d25c1c0bf80a701c25b04276813b28365c9ca43850708a256dcbc7830503ba23f40ae86310d5a1b94059808d11a203f6211852d102e1da498786d3117d02ce0228089016622a2070c2692e0e5e3c17682e902b204eca0d81dd11fa149439180e10542010caa8891b295103860ac82690276506c0ee88fd069a057431194c51202246c15293b30492011416789570f15029e0268269027656dc0ad810f022a243447b839f040e134c05d80a6816712bc0ba404d809a07240bf834d02ba1494070815701160564043802f123602cc07e87d12e2a0a84443850103d61ad4125824d02f2180c4c485ff0c5103f60bf81c909da03840ab804d0116021c48d80b301060e7428384510a4a10e41a6815d0c62194c32a81670bd614b440b930f01fa650496f8175895625a207ec6550c86194c318802f04ea1ab410d86190ba63cf4367838d1cb220a496a92932a1a4aca059c4510a4a10e439186a50165038602680e101fa1ae41a6815d03a207dc4bd80bb069a5b1444382510c22044a07ec17f009a5c2448d834d06c1038602681c901c219540d540e1839202ec0bf85250e4601f4070811911f625e2070c1c902fe149439180bb2d8a107a03ec13d07ce246a026c04d01c201f44b7807d009a1ae403e804d01c25b0405d817f01fa043c08a8153073e23dc27784d32d62029c486850708a20d3435a845f070e05d41f083dd0c220e64b4a40fd869a5b140ad8887055101f6026807d02b2194caa8817b2d8205fc07084510a0e0d340de80852eda03f43ed88d081fb13b421180fc837b141c22881758bd613b407ec2990a5901f602686430ca60384283817f08a213b41a6815d01fa043c08a8153052e0a441cf88f70cfe13540868303040e243403e83990532618429640fd809a194c29281c92d820384280834d02ba5b140ad847502ea03f4221834d02ba0a5414781bd0cfe54b2070c34d0a4a) (ReplayFast.packedGroup 6 0x20f4a15409981321934282993b102e1da4bd380ac813301f4019835308a21414255993b102e1da4bd3960b183a409c0f2407d80fa05fc04c80d7020604ba06bc0fd1ba5026606b813d02fe01f404c812f09da00cc12e8c1718b610b416b9879103e19ac3a08b590b72579461540d781ae01f40b6c17f025f30dc090d6071b7d035e03e835308a2035c07e810384ba30042a48c5a81fb31b412b8cec81af01f4019809904ba305c02b8c2b00262d6204ccc6d2c0e390203ec4e7013201f428480d72f4e1da440b852d02fe210a06bc03302fe303cb038d0e815b05fc0198451134e303a03ec03300fa1da440b84e702fe248a04cc4e706a60c2c05681e52f4e042c3b3876b0ed221c43d087bb102e16e4c9d8451027a035c35f85090662637429681fb0cd6167ca15843b0f66171c20480fd06920b2413087af013208dc2fd8841108a07fc40482110cfa188414540fd84ba096c5fc40d783ca5e9c3b4881709ce0b5c47740ad89ce02b409d80d70a1203f4bd397fd0ece1da4438881731ba14b433595e50202256441b40fd89ce00cc12e8c15085a61e433595e51699035e273803300fa1da440b82d704ba3192056c35309ce02b422880d70a1203f4bd3810b2ffa1d9c3b485d710e2205c16898dd0a5a20343358959111503f609e84e70066097460a842d30f219ac0a38b4d2c56078206bc4e7006601f43b487bb102e035c2dc895e81af00cc4b98c20815b00ccc9d8815102e21c43b497a700fa4dbc12e8c0c80fb5e9c9988c2080af4dbc98085b8809b5544150403384ea00cc0f2804d00fa015c27280ad2c9e1cc420040ad80ae13ac272807d009a09d401981e5004e03f4159405780ae01f406b4061ac0e2c8a02bc04d087a09d40198061020612ac02b80ad00fa01340f288991665040e13a803300c21414b0580ad80fa09d401981e5155a01f413a803303ca013418d80ad157e03861a28918815b01f413a804d006601840f28027087a2ad42558725323a2af4335810280fb13b403e827500660964013407d809a01f40918275006601f4056826901c209d4026803300c211e418d983f024240c4c9d817503be31aa090c33f063609a440a88170b8a1344640407d84ea00cc013804d00c201f4398833930c612ac07a8c5a80fb09d401981e50a4a061c13a8033004e0134030843d00fa618a07ec71112f90386b95804c80fb11e40bd817480af104c026c04d00ae09d401981e500fa2d143d58b1c80fb09d403e805789da09d40198061004e015c13a8033004e26e462a404d84ea00cc0138259009a09d4019802704b630f2026c8650099035e13a803306dd01f601981e51575015e44b96d6809b09d401980610a0a11e40f2804d315a0952026c2750066009c03084ed009a13b40f59862809b11e4124986280670134292835b00ae097403e8033009a035c00e850501c2015a03ec033009a01f41358b0080fb015c03e81c100660134070850906e22c82070c9a51639015e0d58033825e01342928ec7009a14940c384ed063601f407e803300ae142c08c852d0846048418b80e110c6643c36a86310ba65c1414f81ad04da1aaa070c26b00ae01f408c80e10d5d048606b824481fb00cc40b87692c1903861a0831b10e24c249c1879503a60a3a019c50b09da00cc296843118a900ce02b80d70a1620549848033003a03841348347039e6104adb82c5309200a408f82070e6a05b2070d633185900ce40b876901ae13b402b827500fa03f463e803304d60382019c8170ed22054984850b089e06f419a816f02e224e402e8121006503860708c3e851f0b6c324888683f32bcc5a4936f1675072638295da837b1fc4617417b89565d54615417598da12ac63a41038e22266a03ec0d700f903f61a381c881bf1814382861680fb0134292807d06b605ea03ec28f09da040c06f807d02ea03f400e8341039206f203ec103051e235c03e81f9110a61720fcd6070a3e371203ec28f0206037c02681f9315200748d9807c83f3040c06f828f2c0e235c27695f70ece37141a081c9062a394c0fc880c82070a3c276829311ae0a64081801d0956116c61b410380362444081429991ae116c62086bb18690a4e147845b09da57dc3b8886f0ece4c2446b960705261c04ae081152c663702149c87111ae0a4c31892271b8d0a4e6e496d928490a4634888d2851f0a3c097c45b025d0a3e0268abb032b581c594417b832a142cb05817a8393073cc5c417b89da0654285852b102e05ec18d8c7d27ca09a40e4426b8e1a193a0bdc1950a1603f412e817a832b01340ca8255ac162aea124c17518e103f646b8c3c80af035c06f811900ae03f4b6186312daa09162859607111e581207ec05701be046402696c30c625b54210405781fa04bc02b81c881fb01342768abd01fa06ce40b82d71565037e0d9812f00ae072406f8243ac0e394206fc0df036604bc02b81c903d60074b0389990ece147c4768e5283d712ac0ead6071c79072627681bd985a0cd407a8c6082eb12ac6344057863605d402b41b3809a2a8a0d5c04d157503f63b481291f110386b3c8c3281bf038428580df00ae05ec07e831b2f1e13b419a8f4701820a9c1a082f726f903f61a0831b0a1613b429588152c1630b413485c52f1a31fc36380fc82f7582c61e417584d25e3a070c05700fe0134c40831b0682))) (q (ReplayFast.packedGroup 6 0x37c55a850b0066305c62784e90205037e03080ed025e06cc273810f01be05a4255801d003606f435d97fd18c506f6bfe8c8082d304ac06fc50b09ce043c0198c1f0632118431a80970682656c174896b102a205c9c1930f18421b542e980de825f0184076850b09ce06f409792fd18aa05a40eac4312c0104be03080ed0a1604bc090833d09ce03d44798c4c825f0184076810f063e656c09584ab00fa006c2598c02824304bc09041bd821e0c7c0198c1d1826656c10841b380663074bfe8c7c82570c440de40ed80c201f40198aab09ce5e9c3b481b280c3018407681d480c303b408780612c0e226471f406181da043c03e831f32b60184285960d2c0a1d9c21893090c6a333a076c12b03d603b40ce949481db03b4095824283d700ccb038d3c8257043cbc8863109ce04ac18b86d3033b21b439f960c8257043cbc880ed0e3e00cc2a7858700fa1084285861f08465812076c19d0256142c07681c5906e5812076c50b01da043c05d87192f2202bc0859605218a108c0ac890e83770c7cbbb412b833a01f408780bb0e3207ac0ca84ab021e1c6405d807d015e3bec076831f0066181cbc8995b0c4604ac00d87cb0d1a072cc92910b0992131c1109661037643445498aa71532085419b82788257043c03e84b3159503b603e81010a16043c18f84e7006603b4255812b134a34c2095c10f063e01f401986072f22656c33586230c96025c259812b019226e4a8d8d3481db618c076995b012d06760ce807d038a12c410e8b0e838b139c03e81c52c16157c28589aa838b139c219855e837b139c08581bc833b01f40fd84b10956043c273803303fe007400d81c5033a1aec1068225261221c4bcb8635284a573c08f866b0bde1294a2b88c3197d08963b397a6841b00cc68f41ff821e00cc03e81fb09620c7cbbb81ff0036083410ec50b0bd65812108c9b9012d083656b89a1162507fe03e84ab021e12cc22e41fb821e1c7c05d81eb815e44120efc1df043a1b020efc83b2455070691f929d10b6475a0dec50b0a6e14aa0d5d38329ed05f606085ef2ae105ee2558e2282e310cc2964055839e0422020c03b0316010402a413d8bf264ea09cc33d067232ea09ac13504dd045e28581038862040a06bc8750eea205c06b852a821f01f4397410180662aacb038ada81f7098c171963281db13b4285852b102e1da4a7f8d3081b34c2443880d792925e5a069c66b0386155a05ec10b1a190286bd38afc80fb05fc06980d706a2148c363807d02ba00cc05e8927027a20fc22084a102fa5f2c4058075130e611c06c85f7014213fc4aa40bd81a6035c03e8033017a0c9c07d80ed303a040441b40ed81f6108c06b85252d423c8c07683df0bd503ee06b864d017a13b401983270a0a034c0f2807d01f66074080852d102e1da416395f718a9040608b896081f7035c32684ed0a0a034c1a8852300fa1494b508f23027659ec29688170ed204540fa8894817b035c29186c700fa057427f82f90dfe0a3405f8fdf017a1b6c2f286010c522624c7181531e45034e06b8523204e03ec069807d01a2075c0bd84ed00660894087813d088212844a3817101160f4423981010c621b4c436873f1129043e06b80fb00fa03440d5810f0112022c2ca8139026609bc17b9734821f034c08741ab81ae409c302852304ee03ec069807d01a2075c0bd8033064e0d440b881ab2cfe0d9417b82bd049906aea10989f08e505c607d80d300fa043e06881d72d8903ee0bd8033064e035c1a885230d8e01f429289272d423c8c326813b02a609dc81380fb2cfe5084103847302724e741be85eb0a4a10e428284ed017600cc29681e7102e1da498781ab021e15ac0b841ab895e5e7a0bdc64701ad05d62c08db082e35834608416d83e661d208bc3510d8e057425b86a9204504560cc87052f5103f60a98117022223da06bc17f00fa035c2288521027a515407e88e109da19ac284852d30f2045440b86910ed2624208ad879325e0cdc08a8c2281fb05fc06b845100fa1abc0b880fd02da148409e9455088212840ae86c509fe12640ba977104de251c03a80a3054505d6290813d28aa057422084a109fe1b1424c85b10176242c351847108da15542b18117070624141f583cf0146044a0b8c7f5024103f635780fd02db581c05788190902395207ec0d708a2102c03e40d781ae03f4218842d189904be2188c5881fb035cb03843104ba05fc6d840d782fe03f428280330242035c60e88f318a9035e03e8033025e035c4798057184e096c5aa801317f904be2768c13181e13d4c3c887d183d0486276803318b23084081c8f10a5901de2758505095e1ae403b852681fb1414b0240d7806630cc4798c0e815b47a496e84852575026621888b280fb02640b6807d013202b412d8c00815b581c12b8cda80fb026403e80ad02fe30da056c09900fa05fc090407d813201f401980ad027a13b412e8c1718b60b5c40f87410b7230ac06b8b58815b026432680ad18d214140f5960a815b409c03e409980fa02640bf80fd015a25942268cb6815b05fc4938033015a3714b038c3c81fb026403e84e701fa07944b297a70ed2205c12d82d719c103f604c807d124e139c01980ad01fa5e9c3b4881705ae097463040fd8066097460e40ad82fe220419380ac81af1a74af240ad86a21a2c1c28689041a) (q (ReplayFast.packedGroup 6 0x1da412d80a0817f009c00d80ab0bda026458e8b450bfa096c1928815160221c438c94f510a902ae2f6802701322d2459084ed0a0a0264218825b0a5a2c1440a881711721da43f08b35029e2cb202cc25b1605009e013801b0bda02ac04b80bf067a5d5406c84eb0d76035c02c876911be025c66a8c9b11ae1fe413540d9aeaa329c46b8cb90ff233f205fc50b01323404276810f19b102ae00d85ed004e142c19c8635099a03243ba877b10f602fc35f80952eaa546c37686730cda17cc06c84eb30c611f43ce930f0ed20c647c492271dfe19bc05540d9803638dc6be87f911ae36ea05fc33901b218d43ba930f099a026471c80bf114a489a06cc09909da03d472a40d78a16035a02cc3130d7e142c40a881710e203640c7930f0dda1bac02c86d30ce619b42e186390fb902fe266809904b636f2013c027017e06dc07f88b9003503fe46b8cb6817f006c01388b9136618d43bd887b04b602644354027804e02fc07f810719d6235c0e2801b0bda0c74baa819d04a6327a083c2490256025a07fc099037902fe01384ed30c603fc26680bf020d02ae055857b0f2d041e04c8e2681ff12ac12440bf84ae0074baa833d30be142c31a84cd017e618c984801b095620546ba825b0ff2041a013c2570132149400d85ed0312009c07f819d812e04ac6744189803617b427682570a1602642928635099a618c984817b102a235cb8b8711042a041a07fc711042a061a05fc4cd019205ec4658f468133026405f80330642005413086f703c902fe04c80bf03ca148c0e484ed01fe006c2f68505021e34c207fc099017e079432385230392354205fc099003602fc10480ff11ae2b8207fc0bf0036082404c82431a2d02fe04c809704b6026412184ed15aa0ce407a8d0e8133098405f801b0bda1c140cc97c7204e03fc893982303120674bd4813d09d614140d980990a59067600d80bf01fe13b416f819d05ae2f520d9c25b0365062605f81990036409cbe3912730461c1412180ff0bda14142768bad027a043cbd48db282ef0654466412b895604aa083c25708a264ec29684311b6502fe0bb80be8207095c228850509da040c6dc40bf848609bc130801b0486095c228850509da095413a83250dfe191c41b8fdf017e23ac29681d10bde18c440a97d703121f9c060825b020e3352137cdcf00365e9c2f6826d8ed219a20bbc01b04aa13fc0bb426b8622626a133c2c71ab10986121872e84af005400d425584c20954121801b002a1144282825709d6043c41b852d032a0cac6bd86791791098612b82550486006c00a84510a0a13ac12d810f19a9095e12a801b002a090c228850509d6043c6dc42559ca213b416b88170ed20b1c71b42498bda006a122c2c71af9090e38683453032006a11fc0c10d8508de0588c32844b5c4cb7b8d64843b032c3c29712842b1fe444f981905e2085403b41e98d721adc08497412e7e07a4746815a842b10e43039791094e5982108d7410d6d07fe11f81fe841b07f435b42058196032467041eb862209d40cd948b326e07aa0ffc263066a1a6a0c4c1891c79074647585e90c46012c35340df8ace082430481d126e2256c21c808b01bd07ee218884883d70a14c8f4189895606220b4c1691bc9071604b97fd196106f604b8ced2ffa34020dbc9b3003506ce40b81ab0ed20cacbd38c9e8357205c40f81950ed21d04bd385b91b19067640f81950e8216e45cd41958622205cb2f881e83270e241ec4191866a0cbc6b041718a1213b40d5416988f221da09cc5150b4d04bec6d840480c3134c0304121860e0a1a08bc32f02710406285864081ff1c442a640ed812e323a03ec0ff04e5009e13a802680ef0c94c0840618996099a00dc01b00fa13b4030807701da0404285810f886219d429641018066040455540ed80662af408b8c1e80ef006c62a801b00fa2ac4285806118ae043c27697910c0e18c4335922710c621b498488710f6e5b7ca12852d17fa0484211895a80c3018427f810f003600cc03b8193025e314460c80ed18b904be087831f00c213fc03b870326c225c43228345025e006c0b481910396180437a85b32cc205c4211861c82e3142c276852d102a4c24b198b4e82d3043c18f806109fe01dc381936112e2191429284390396180430e4077825e043c030983d003601da097c07d003600cc5558ab102032acc076c3110e8e0f6a03bc4ed18c21aec63f401b80ee006c28581c480ef043cbc886312daa0184087801b307a091200dc061021e00cc00d8077068a03b4b30808b03ee4e741ee94870882147c24f882681db01f4b038a9a80ef006c03e803300ee022c0fb939d07c2108c0db960480ef01dc0b4807d01da2d1c4798b1c81db01f40878aa52f2218c40ce922680ef018400d810f00660c7c38c84ff0dc2575432281cb00ee598404585b501bf08140fb407780fa040455388f31531006e03e801b01da043c00d812f00c201f4019983d0e3e1adc35c93cd2f5218c408485b3021a22bc21196d501be2d2200dc10f00fa1c340b48171061e0654087806100fa60f400d842100ee00720b8d607161101de219807682d301f4080412f80fa04bc076cb0f01da2d1a097c07d021e0184c1e8aa5152e043c38f86b9025e18c44369226825f01f4276873f0f6e05c425e8509051103b621980df8a125812030c06100fa) (ReplayFast.packedGroup 6 0x3312081c7050acd03fe00a82be81eb005467b40df802a59da06cc01518ed035e38280de817f602c0e79823043502ae302834f039e0934103886081435b1c0134099802a39c204bc01504b63452049c015012501c600a8d4a806709646194027802a377200dce4f002b009c00d8033064208041248505012e05741a696872b12086c9a0825100e65b3c06885d30bd213b400a80710152486cc6281fb2c0101c61008321080e106200ac0ab0036025c013803304020d340ae83212d0e562410d82512d9e17a427680150142092428280710132210c296881510e24dbc32d84f51ac502ae00d8097004e00cc100834d02ba0c84b43958904360944b6785e909da174c124850501321abc2968817261e02ac45b830b01fd02ae00d82490a0a025c013803304020d340ae83212d0e562410d82512d9e17a427680990d5e14b440a8871002a0284038865b021e379a050c321131658f409d88fd2bbe5d8a04bc01b0066009c038872e8037009c00d82490a0a028448e831d32b602ac0bf80972f6a02fa04bc0971aa102ae050802700360c74cad891d01ad028612480ab014213d42768097004e343446b8ad906aa2e04c3c80130cee3412050c0ab09da092400d8097004e028468c8d3f085a634cc3c85ef0cee0512050c02700361564055809701421da440b88df1a610286013801b0ab2025c05040ab89da025c04c8d1b1a820b5c40b87692dfa34d2050cd312dfa345a04bc01b01b2009c07a80a111e6025c05580d902060924282802700360804083833100ae2234bfa81950dd617bc466866b0e5e0d349a082511ae6076c0c441078036009c04b80ab01b202844798103062213b412484af0956141404c814f1b42210c2968815102e21c43b4930f1da6196cc8f86d32cc6522cb2d41038036009c07a8249095e009c4798dbb1be2015c6be96631795028618884ed012e09242578505003603640558027013203fc0878df3020603d4050410389da0924282810f004e0264357852d032a214cb318bcc81ff026471d81d5117503d618e995a81b3036405580270036035c124850501ea5ed40bf80be81eb23cc71b40d98156035c124850509da040c19888f31c6e06544c240d78132041c73b40ab82ee02ac06c80d7004e006c124855900ae23cc6bd40d781ae040a055c0270036156404b824900360c9406c802701ea13fc2f189410156195c10d40f591e605ea06cc0d7013203d40588e38812f036404b80270132006c1248015040240c440a8871027a04fc1a080ff2706067209fc24920622054438813d26de205c3b4813f2b4619ec133413f849240c440a8871027a4dbc40b8769048904f61249031102a21c4984801b002a026409e80ff1b3e58cc0ce413d849240c440b8769103e1d0418885051f0a026405085b91afd03fe01385ed063a14748184097812e009c1a380d900360924100831d02fe0c4481888170ed24cec07f817111e62c7a07fc0991175025e09e8027068e036404b801b049208042769031102e063c07f81ab0662235c412959b0cd617bc473813f04a24d040c48aa48357025c06c801b049240c440b80ff027a23cc6dd418f81b204f4124903109da009c0818331104a0654acd866b0bde239c5f8418981a212fa09ec09701b20c4404c801b049240c440b8769117603fe01384ed0ed2647c98785252b46489c769863104f607ac009818681b3009c00d84ed049240c440b87690311025e013825709da025c00e85050a56205c3b480ff003604f4198959b0bde0364c0581aa81b303640ca8bde827b025c2768257003a141429588170ed204f40c7419d82fe07e20c7c257003a03fc06c814e827b095c00e876901fe009c00d831d267623cc06c8e2481ff0264448813d01fd025e2768027012e142429588170ed2006c0c4c6df0152247a04bc4ed004e006c12485050a56207c3a08177012e16e40c786df06960124a0186650311063e04c80d91b1d062604c80d917c105de00d891d004d05160a28d0882c7032c6c0402384020d1c43c821b04020d1c43c934103ba008c118822a81af009c2ac801a815717a42f182013016543a013c249004e05fc0c480d702c6009c0f28331003602ac0c789b311e6335c0bb8ccc831f02ac01381e511e633520b1c189004e02ac0b181e48313009c05581e50132339427682d7102e1da41638cd881af035c055802703ca03644798cce82c723cc65640d78156009c0f2809901b233b2055c0d70156009c0f2825b0a920fc20a7c8f31b6504ae09d82ca820f02643668257003a1414275810f1c7103fe04c86cd04ae007428284eb021e389a07ac4ed0132247c3b4881705ae394a055c25b0155036613697a681af05fc01340ab803617b4282802703ca05fc050c099316236f427681d5123d025e28280991ba662c408584ab02c5009e01380a101322b4c04b88f3158d028601380a101560cec275801b0bda141405f80d70ff213d4574936f0cee21d440e992e81af13d412d8af8817f13ac0878b1c81570284275801b0bda14140138099021e2c82050c01b0156009c05080bf13662c7c479825b15c610f458140bf963a2d1447998c915c10286013801b015617b405f80d7102a21c49b780a12e2e2bcc12d87f91605028600d80150132149405087f90e3e085457940a18142096c56a40d791be64ec58b40a1902e))))) (q (q (q (ReplayFast.packedGroup 6 0x11041d083ed135202a47c487670c2e21c42f796250a061bba0b7d7a7267a1fca0a3c2e905ce0d0428b833d261221c40b78f09023e0304164971f2ae1033638b8846813303340258977065e026431d97a70ece4c24b358e508133105404c80cd12ee397c0258e3d056a5bda025c04b019b061420a404b882a012c04cc1810e0d012e4bb832f1aa2350c31b863309e20c344c6841504ba096c60e8c910096228c6838d530a8a1d2c41095cf1dfe167c0e4404b92ee354420a81810e0e26c44518d53301a12da024c0990096024c066832500921c6403b82f106b1012604c804b012603342f483250816043c2ac86df0696080405487fb300a0124a8794030c7e178c19484e52dfe009a069c31106160ac2066c093051209dc2598285051e05fc14383350ce2099a025c099019a024c0c38719063e06ec1b1835905e2034c45c85e9045e23ac3fd8147009654c49bc860b2cc2561a0a3c8a1098e13242f4836303761c6410a861f0ada10e2069c1e901a5037e14f825907b5034e07a825901b1033604c817f01a61c44be780df059e09ac1c783230162117427b876d0fc656f421285d3058a1ae436193cd0c96086406640df81a6037c38897cf028e0d941a381ed0c6223ac12e8298828f034c06f87112f9e05dc0a3826d03da097431888eb053905de12e825b0526156418d414781a6037c05882c70eda1f8cade85d30ece1f9c38886b9279a18c432581ed033208641a4983106dd037e0bf80930e220acc12a82b101625bf43b3876d0fce1f8c35c95bd279a192c2e9819904320a94c1880ec81a705fc013840501a6101c3c7839881a7191c06f40b386a20804059860501a6093204cc27b01320efc0bf80ff85aa03fc12d83d881ff024c16a80ff077e0aa406b817703fe0d54bfd820104de144c183844b00ae12d43358303028e184a1dfc24906aa0cd404983bf055112f630b87670bde21c437743bf877e19c4137447d9352092a066c26b019a095a0b8c171029d11ce05880af0531117e0bf868b004e1a2c22f86790275117e055817088bb024c16382b0886b1f9c21a438f84d61434289830f071e090a08ac3e508520ffa07ec2d506321394263818708ba0b3c0588f85004e1d9c3b6877110e21f8c43786d30c6209ac1f2842907fe0dac23980fd022a095cabd824288bb024c23e445b91d2216222ac45508ba116c22f9096897712dc5f843698aaa0da225cccdf1e1112de5ee863b171112d62f7860503fe220c13744b384ba053a258c4ab127912be2d19084846f02bc11b44ab83c6013c98944a7894e095c19d8242894f0cc419681f8812f025c076449f859e096c13044979a620b446bd42d388ae0b4a247c30b2dfa0594159810b068d120616782b305a20d9223ec2b106465ff416a4475808a5112230c72b070201140ad445f88ba0ec4851445d88aa116c1e383af2131116e1e583c90e8911564a6988d079a0edc95a444d91b649b217ec2fd1329112e19896f282d321dc0b48dda888b125c44484e28887622c2b4443faf62509221ed34505d6135c0ae834100e601a49a588070e4207d44908279050e5cecc7d42fb85f6001414d4435b06209aa219c0bf0d0a133a218c341063a0d6438f82d6880b10c404984048863009c09d81870026037a0ecc66b03b110b62c4861e88430fb44978230883f4da414e4291828611dc148868f2f650b4e1e093510f85005600a82d28833005437e4415802a238a209c01511b1102e00a980088130054c1a4407802a5f82202c0152fc9100600a983a8667005419943f1802a526a1f3c01518090f6e00a8acc87b3005467c43bf802a38ca1ccc0151c610e3600a84b4870b005425c4371802a12ea1b7c01519450d9600a8d7886c300546b5435b802a365a1aac0151b310d2600a8d9a868f00547104327802a2cba191c0151b990c6e00a8ce6862f005472d4313802a380a187c0151ba90c0e00a8e668603005473442f7802a2c32171c01516350b7e00a8aee85b7005456f42d7802a2cfa16ac0151bbd0b3e00a8db6858b00546d442bf802a306a159c0151a5d0ac600a8d14855300546a642a5802a353a151c01518f10a7e00a8ab8853b005462f4299802a314a149c01518cd0a3e00a8b86851b00545b94289802a2d72143c01515410a1600a8b9684f700545f64279802a2fba13bc015178d09ce00a8bb884e3005421a426f802a3932136c0151b0509ae00a8dc284cf00545e84261802a334a12bc0151969095600a8d3a84a300547254249802a2d02122c0151c19090e00a8de0845700545a14209802a38d20ffc0151ce907ee00a8e7283f3005467d41eb802a31ea0f2c0151c1d077600a8df483b700546f641d5802a348a0e8c0151989073e00a8c488393170c2ee41c5816236ea0dec0692d1906de29f83e08047602c01181b3043609c4b7a41b38bce609a04dc09b2fcd008e01182e70cca5c1c48b40b7866210fa011c66501360804011822b009202da011c5d30bce00ac01141ab8e16487a0cec6c90d9604320cad6812cf1063e05796548313500c99440fb8cee0ce407d81ff113505ee31886b882ef0054b804171802a5a220a6c94b029a05c447a83bf253905c61e598ca81430054050414f802a2ea20a2c0152d1d04fe46280e901e241d2083c015020e36a209ec0151c1504ee00a8bea821f0054b38410784b6) (ReplayFast.packedGroup 6 0x36bc28d80950e1624a408b8091004606546d683191f0a1d9c3f380fb1b5e0b144518da32cea32aa04ac0950122008c0ca8dad024a042208bc0230122368207dc091004604c404880231b46144c27c80fb0c62008c04882c5022e13ec35f8da11f3e59e41f2876d0ee213143f1843b2b56045207dc023012203ec098c1951b5903ee0488023244e218c984812501f5045e0488023058a045c0c08af6824b008c04881810589045e09e8091004605ac16281171b5a56ec4ec8767261203ea08bc02301220cf46d08319004602440bb40fb81f6368a085c0b12b7902460c28091062a042c3ba87691f0a076a085c18504e605fc17b810b03ca0774b899369012a02ac0e8410b830a05fc0b782f6820f0cd4b8740fb80461e6c57b40918036073a011c13d0046041c04881810261024608388a30047045c0cd819500464c94198825d188a2abcb878c4280470654011809106160cc40854091832a008c0ae80911a4e096c6648bbd069a0aea011c09101f65aec01140fb81222dfc0928095027a041c1a983213126562499d871d10ea4dbc228976b04362ec407d8342824b04940b6802f04b65d2c5b5416d824a02445bf402380463472092c1250122041c12d8c870302603456b40918346024404a827504b6008c0b6409186625ff4083835305a2015c2dc878f08a21eec0488dea834706540d1819b1621068e0ca825b1992068c04a980d1779068e0ca810706a60b443de85b909e611443dc889d1bfd066e0c08107820e09140cac0110279041e083832b06620cb4197809503ca074422f82f6820f04f40ca8095020e259c1894107882604f40ca809506a6048c0f2850f2fea1bac376866b0bde041c4738272832b104c168878f03b505deb878da282df1e6c0ee413d827a36ac0bb816f161d04f60c2813c82ef060409e402386163e143b487bb04ba096c3b380b106a605dc04a819504e6041c01181ce832b21c40c08195198e2b1438e843e832b558c5878a9708662aba0bbc2e10b722b5c0c081d482db2ec40118cbc825f068c3b3411783ca060408b8daf16260c2c1978df32e1e37ea08bc18503c904266d0819515ed01de26499328043146401040118d9a04240248185025e1c440c095972b7601dcbe793cd0d721adc325837f033605b49108157083a004422883a10bbe185a008c4790a620044af4811682db1c44366810900921adc35c864b033604bcbe7816d06fe14d4acb93cd030a0604add8077036a1144abf85310392056c30b81ef02ee4cbc12741c982b23a3420e8116836b04bc3668109009213f438895bb00ee0e8434685df26c20ba42e884d9094221640da419b85f20ab20bbc1e930e905b638880770c39045e0f98116825f1b34084804900ee20b208bc095173e2efc5bf82b9152d042608485df0bca1c4410641098e22185c03bc0770e22187c366810900925fb42f285df03fa17a438886b102ee0512084c1090e22045c36d86b8822f1c4427e856f0d6d042603b87110c3d01de30786cd00ee0124acb84370306066c38897cd2e52192c1bf948302ee3ec4084945727d61bec00695e902d9042620e9125021261d203bd72902ee1c442f797ed0b4a01dcacb81830d6e19ac348845103022ab42888117025e038c25c419b815e1e4a03bd7290c9610e43078f712fda05dc3888fb1041a1adc2e781450e221b1403b8325011651fc0fa41778c96253a0b7c32f1bde0c2cb878df6826304c412d8ac4826304c412d8cbc826314a498b830b2e1e096c65f410b9be22c44b878df880fb01f44aa40ed87ca04e204ac0951aae06141b0409582162b9c07680951ae1042e0c0836081db0d8412d88a3193102566b3809519320d84198966b0eea4c243dc825d184a565c6b7848d2676568c1908d0281c30e0c8558380803705fc07080bf04f2024c00d828701da025438f825081db0a3c146834104024e0c3b382c704ed02fe00d80bf0216006c38f80ed02fe0b5c04a825082171c7c07a40ed80361c7c0fd40bf863a08040768fe3087a04c405f40ed803605fc21880490e3e5ed40fd40e18e1a006e18e801b01da0d7c07080f481db006c076831d29ea01240bf821932b660640fc83db0652145c35b866b021626a405484bd1f11042e36683ed04c2065400e40ed863a53d41b7995b06b5006e18e94f5009205fc085801b05be0d244498364803705fc18e94f50216012400d81fb05ae224c1cc401b8216024c18e94f5009205fcc0c80ed0036072415240ed82fe042c133828704f25ec4cab401b863a53d41998235009213e418c817f01da08ac00d83012c661dd435b86b9261e4f3431886d72e4203ee2e9861680370124108840d0bc226a400d80a9116259aa076c235063a53d402483190d9a1af40bf80ed02ee1adc26484c701f608841f6966111f1042e1a2981881db0c74a7a804902fe024c0cd810b00e20b6ccad981902de03b20cdc17f063a53d40248317064e656cc0c831b02df0bc410a882e82170c74a7a8049063205fcbd3816f021618ec3b3876b0ba64c243d0822f32b64d540cd828b04c60b7cb41836e845f5e9c3b3930905ae5a0c10cc71301e9085618e94f5009205fc2e98093039205bc1938893068d072616d8893056505de024831906761b3435e86b72f5205dc07dc01d01f6012435c93cd0c625c8430b85d32d360b8a0bbc66b05e6)) (q (ReplayFast.packedGroup 6 0xf9c0fc86b7067a19ac0bd80d281a301cc38f8093016a006c06881e90519034602480730e3e02d405b80930036656c17480d10392102406b82bf053a19c414c40d789f2102435e8093015e585c20c82790ed21dbc06f82130cd65ebcb3340d180e6006c38f809301ae1ae435b86310cd6034206fc51710ea1dd4377817d1e11034620480490d7a024c27c80d1054a07ac1a480af04c603f4b3340d18a2e11cc0688f8881a702bcb0b80d1acce1d9c2e988712e3a075205bc09300e6006c009829f07b60b6c14381bb04921af427c80af05ae1c7c06b86b900aa08ac31882df2cce098c19b80fc816b01cc00d8013046a037c12c841f0eea0964039801b01260afc188876901673e1414c40558866015435c40a1854609641ec81bb049207fc8d9827a813341fc48b906c802b0054228409781321c1a012c4bb1756565c012409596fa0974acb8b4c80f7565c61e40738026061a038c8a330e9015e10382010169004e0c08012804f13ec220958f012a138a009c17f004e004c0a2810f00ae5f1c0cc91273045015e02b825b0486004c12d849f03ca10d43b340578026129c049809701a6009c008825707b207e427c97fd0636127c0f2878f0ee210044378945244e1144140850f02c9009e00980f502fe096c01340138302004a00ac16904ba04c2009c17f002a01cc050817f0026009c049817f0092015c1ad80b300e1015e36684050126009c1ad825103f601c4198862f00ae144cbfa86eb082a5f8c2284073827600560bf8093069a0044813807b002a05c413c828f04f60cc4bfa82670a2656c4376866b0bde4d049b9807301a204ac205814e802b01ec0bf8093204e004c00a801101fe13e405b8481016224543b3877110e221bcb97863104aa076435a40b78126409c0098015002203fc27c84070c7a02dc3c787bb08e60d94159876926765fec02b848f05ce114409981e0802b101c10480150f1d05960b296db0ece18c4438898080f705fc03d40fd84261dba03dc093204e090c00882d509f203f4069834d059e02c47c2876d0ee21f8c437826b0a261ed408a807b08760dacad9846c80f70b3c00882d509f209ac058809301a63e143b687e3022a0c8c03d80fb047e4dea12ac25504da0b441354343a446201202fc40f0b46017c120884a86771d94164433380ee14ca196c59b06570b24a7282b8864f1fb41384277915a09dc932848b24f909de242844c806309dc0184325886e033218fcb6d08522dba187c6b90d6e0c3c30e431d863a0c7c57e431d864e097412d8ab515920c744518b34863f0614193431d864e565c58b8331063e2b7412d878f15920b4418e8aec863f2ccc18f886f244e3bfc31885d31f462a7218fc7711f1202a43508a9c863b2cc42198a9c862f4adc10d92968627502c489430f8c4616aa183c07f17a60bf45e4427784ee213c978430395222e0417e8b8282bf05840af85948603011407042ff8992258cab3853285fb02c4065842901e61d3c3a893090ed20b7616e966a85f7011407c838085ef0bdc17d929904364b6a17dc22f04324a8a17bd2c5251e05cc95c40f989f603e2178d229242e086c9084285a55a05cc975419f8a32067cac74277890a120c8fd414f829e0a14195878f04ed0b8e1d2838c85930e941c242c7874a0dda162c3a506e90aee1d2837085730e941c842b5874a16fa138c3a504e1008e1e1802285630f1401142ad8782008a154c42f00450a4e215802285170ef401142898792008a139c4ad004509be1dc802284c30edc011424d876a008a122c3b3004508c61d88022845f0ebc0114225875a008a110c3ab0045086e1d4802284330e9c0114215879a008a108c3cb004508361e3802283fb1e6c11241c98e0a07220bbc0b102ed0796b7e845c83bb0bfc17e41dbaa72110a0eac71f0c2d0186270806080bf017c25741d192a6024a0e7c2ed05f504ae25f812a83930d3c34341a3a8b605320cfc4fb12a2110498985b108de4e1c00695a082f311440cf801c82e70eec01141358bea1144aea801c825f1a0c4974031a5a24b148f284a5090e1144018801c817f02fc3aa8a8e817f03240658b6e81471d6c011407b85aa0b3c135830f06461af427c812f1f11016eaf684e2801300140288f3128ae0f3c00485910b6a016c03d81a302260e1c0e480bf243a04d401480a3039e05cca698178839f01442c883870b6a016ca2b83cf03460744089417989c605e406d40bf9e6216d403d81d102e6056c088846903ae0e7c051937108ca17dc0da80bf030d05ce0a98173039e13ec00d8186839f11c424d81ce83a31104a7141c98b2201441c380051e6216d402d9457079e068c089807b273a58b40498173036a07240e7d38b08c507263d494e283470144a0181a2836b16d403d88d4834716d402d9457079e61dc1d2807b036a039c07881a3229506d62da805b28ae0f3cc3b807b036a15741d281a2836b16d402d9457079e61dc1d2807b01d241fc0d1c5bf10624e34a928384833703a4838419598aa09746dc4177815e31620b7c25d317505b65aa825d1741057622094af09c505360a683e1004504f61c58022826331fc33b8c2c824b533430c4117811604261ef84550045041620e802281f70db4011409581461b9a048c2311351008e0488023058a03ec6d780951b4e2704082813c812b024401182c501f6) (q (ReplayFast.packedGroup 6 0x1c2c03c842307ca03b4067841b0bde1a6437c82e5026213f4092413187ca071427b82fd044a0ffa083c01b0356012418c8131195a041c64b41318206012419c812bae1e36e2092c2f902a9048e06584fb26d204e43bc83e30e7a1b740518178821f0e1c0a641018cc64b1207fd38f2e8500ce0b78032817f02fc18b8173045e4a2a05fd2d7253e086496040ab81fe02ac05f824d251503fe94f92e704424b0207ec21f18a903c61bc993c81cf0aac8fa40df928611942a880ad002e4e1a06cd019042240ca06bc53f029902fe05592a8815b154c1f54093812613ec0a1853b08c20534049814305fd02ae156821b25910266084853f013202ac130826f25d902ae84d92cf042a4b1a04ac2e52955021621c8079886e006a038c46330d501a603a8069002662040b88071010a2ebc19e961700f21d9a042c013310205c403a8069063201c4620833d02da5c3c61a4079a61259ac5d1407580d209740b8807116c60c34009988130ea005441084f90cd62d7cab188630da61c74bd7406980d209745b0801116bd01a60348013310205c40388015174a2ebc5d6833d04722df45d1867102d901a6009988102e201c45a88baf0aca2e8a02bc0ad0612121c24191dc802b03c400d801d086e006c00a9875012a257200ac069003a01e4042801b1146039c35283250112005402b976d0652004c06c80d7154501a600e801b086e005400980ab27fa01a403a81088157007400d8437002a02ac07580a90026037c05f40f1802a004c48b40eb80361c7435b40df8026108c06f8079122e005206fc0df0036108c04a801d30ea039e38e8011114620b43a188010fd617fc11993cd04ca0fd4c2140798156044c054807901d2006c009801d017e1c743f580e90aba044c0558109029a1f1c9f480eb056a4f9ca164079b0ee0424055907f0f8e03ac2ce813f20f6083415a882b01ba5444073807910624e340a6811305920aec23c844f2ce60492075d07301d2421a073c19b210502ae00d807f0226039c07880ab009203f44518013017603acacb86270652093c2f780d901ae2a6c553957d153103f603f80490226039c07880ab12ba1c7441683730212053445785ad085a0434189982c81d702ec10083fc81bf004c1838aa2817f2e645e9821d15450056009801b0092007421b801530ea565c05f80db01b2096c18f878316d90056009801b0092007421b88a3002a0fdc06b8a9b153210a40588aa30e3a43f206bc0d717822f3428a81fd0ef62f2443d886881af0c2c058970f17260b845eb40158036004c024801d114610dc06c8ba3174200441929597085202c400a86a521f5025638e892d003f22bc187401d803a007c00d809502260424aa4861d0c321c7438b870b0ba601240098aa317e22e645d58bf3061a151477f4095803a007c00980d700de02340228095265e0284077913b0afe0ab48a540d7803a007c00980d7265e034206bc0e901c643d4059d0eb049a43da04ac0e901c6015200ec0950026006c024801f003a037c07580fd01ae02ca07ec023042a439206fc01d01be14fc07ad0a7055a424a06fc53f12f1035e07582b121c502ce87f80eb21450256009932f0036012400f801d012a61d407e845b26ce01b42d9818f2bae14fc0ab8073218e430c94190ef21fe43948959106812b006c009932f0092007c00e95970166183c04a8101017e03d40504095a65e62240f8823d012902ce009932f045a62240f880df012b02fc05a401d803a4cbc07f401d803a01c406b84fd0e2e025449a401da42624841f7822d03b61624aae860f277e1784007800d309e0fac835853508c612c400e8451073a040405f80b320e2121483c410190ba0b949b940ff8f9a513403680fd242608b207ed875049e063c0c140f581b2096c0588b6c81bf08f4100847c81b32e8c54a8bad171e2e8418c810681af620406b8ba3171e2e84c67810681af09741fb815106165c3c5aa409583a2565cc40809501ae09741fb81510ce22d5206bcba3171e1acc5d0401f8026245c00f803f0ff60232069cdc501962c02068c0d101a6452c117914681a70834126914281a345248a28231229d02d605a913d228a08848a740b5816a44e41569146816b086c126913e81334294853824d2135007e04c80130ff602fc43f80e70176007c05a908f212e088485140b5816a086c1269090816b422c1569098813302643fd80b5016f02dc0118215227d02de89e82b1229d02d6a4f8551270e02cc8a7826f228902ce1308215228d02ae8a482152295026600d8013013241f200fc201003e1fec172976c8133026483d820d20fd0266054853f0ff602ac83b82ad013102ae9f4907f0c2e09349f59078814342bc85a82ad216d01ce03990e3044243b2039c24d055a437a02ad0e121ee0ab487a4049830a006a00ed313319a24fa00dc07300aa006c06c807300aa028405a8049063202dc0579617003a1d9c386921b042607ec1ae835a803b01cc02a80b50142012436680f506820d6417480b72c2e1d9c98480ab0a3e0074b19835a81571d9c0398341270607ea050c055016a02dc07a80a1236602ac0fd40a18276015605a80b7012601cc00d801300221c7c068812304a6028418280d300aa035c0f581470ece02ca06bd61704f2051c3b340d3824602dc039833f04a60b9cb2981010026004400d80a10e3e) (ReplayFast.packedGroup 6 0x6409e88590361010e0b6802b02ae05640668013028a57fc02194550042129405685b530e206f403881b7012d01c60388285041a0a2c95141bdb112052e1508118808705b4aff80190056055c0ac80cd0026051434685b10d3216cc0cf819b30e20bdc04b82a1008606dcb748aa30296081405a41b78e5a3cf20b6c02b02ae01142c4838700b7067c482816c805705340158109017e622c09f802f00b64efa015c14d0b12004c2e9814502125d841cb819d036e04cc015805b070e1104271938b0822044a004c00903e9016e0a2800f08ea125402d41b7829a01240b581b72a6a056c0a181f7002906ee0a18697004106de0279314813b02ec04e9302836b0514231412382464a4c94382312539048e09192b304424b52091c21905164afa00dc1230035047e08f801a81eb03d400d40d781ae006a049c09300350096012801a8147028c00d41ab8356006a0cfd9350035066e199801a80f701ec00d4199864a006a018c0310035063e299801a81f303e400d418785f6006a0c2d4bf0035060e0da801a8303067c00d417f927e006a03bc077003505f6255801a81c3038400d40cd819a006a0bdc4b100350086010801a82f3240c00d41718e92006a0b7c743003505b64a8801a82d71c5400d416988a6006a0b2c1e3003505561b3801a82a3060c00d414fa626006a0a3d5970035051628c801a827f13ec00d413d8e16006a09dc541003504e629f801a826714f400d41318a76006a093c4fd0035008e00d853f004504960de93fc820b0f7408240998132006a013c01b0a32009a091c4fd10a1047e224853281eb01e41eb84930a7a1c7428c84e3000a03d206bc717030a06ac06b871d028612941658ed511a6046208ec0f7067504665c48bf12ffa2f7207ac53d00f21c5c1eb81b70b2612640ac81cf0cc503ce931928124f60b4c8c140d78032022c0fa8019015a1c8c03c808b01ae0424004c00903ed02b638e801a80e34b8494c82ad25b501860ef80b918a9006600d80190a7e01c200cc019003601840a18951326a1a7ca2b9387329a005c049c1e3262612ac28c802f01590066030811d12ce050c00d8181003203cc0ac8227094a1a7c04940cfa5e64b4c12692f481270c04049809725e64b4c10d92b08033050c00c809928ae0d5c9c3401980e201840a1961b0032008c04c953528ae2392049c1cb29ad008e04980230e920ac49764023842a008c957409381ea4292038c14300e2006c28c871500420ccc2a0869f2ace024c9c3800d003203840a6407180e2033c08440fd897603b638b801a819f050c038806112ce006c0c0993501e6056406740d9852634f2068c4592711033e38b80cf012e4ae496d824d25c1033e06780d1043208c401a929c81a349948c692c50502012a067c20d045e025c96640718286089c0a1945705961a7c9d98071270d02b63958383015a1192038c7fb022501860a180610036146429f807112a2563c34f9567270e0034ad0814c817f02fc067901f042a3a82067c289041a3aaa05fc0d91d4901c6030801b0e2e018400d853f0a32060401789670286198cc3882691222033c0ac885901da14cc25282eb06420a5426c844726c61b640388553017e02ec08c932f01a2047c05c807301ca03f40f3407380e643fa08fc0bb25fa01cc02a822f21dd04669d6941c819f018400d853f0286056ca34814c80c3006c4b381430a32047c03084fb28aa563c34b869f28ae4e1c00b815b023212a406786610aa6653401783eb0931018608f89670286056ca348105029a515c29d82cb0d3e4e1c00b8019052e5d8c17982f5093201840569362823f048c0a18227326a1184acb80bb0146047a091c1430a32089c25084dd09b613642528697326a05644b380710cc609a4b64832101764bf408fc073221103ce0ac95a705420b940f898b881db09a407681432c3653bc29f829103e20b2c066985a81db14640a181192b1e089cb0d40cf8e2e033a05bd457036102be03990ee810b02ec04280cb015e060c0198049016e03b461a8c6500d257bc1708c2881db00cc02480b709ee021403c990d0ece4c24034825d08b657bc6e48d5b2f2e58cc08f8451010e1464ac78dbf070203ec03990e4816f23746d840af816202bc62640a3ab2e004497e403380660246451801a806701240b5801b01b601e421180331276114428880b7019604f4788914501220f94233841b08fe1fa427b879c8123028c03c80490066114405b813d003624ec065816b01b645141398f0f0a361c2c2118cad1b7236ccb6b801108f6048c3ba8dbb0bde1da4b0b8f890df21bcc61980a90d020242051c0490066114403c80b7027a032c288801b0a361c2c21196f70ef21ddc39e873b0146106c2f784c307ca1bcc409866b0922049c12d8c9a816f01240198451003602dc244801b009200cc22880b704b65bf43b393092c6632742948ce0816f32bc6d896d70eea09643b48c352cf2565c6e34033809205ac00d80db00f2108c0818033119232bc30d8db1016213dc12c8c352b2e371cb3c87670eda4c243a987e32dbe03cc26083ff06d602da019c103006603b4083c25b19a903b601996f70eea1da4b7e40cf89fa2492019c01b035601240838033195a325c65c83350a7219c464240338092006c0678dbb2b2e00ca067d3690ef21cf43ba87e101961454024801b0a36)))) (q (q (ReplayFast.packedGroup 6 0xf68eb82a705561d3491f402d80063f740ac918902ae475c92e8fd9002211e4016813107a6006402687c7093248fca5c92a4805b001c0ab800323ae44f402e925d002205640109293005a0394871402da5424a7c037918923ae11e401f80bb011a4a742b98597005a4a9424981af007a535491f403d9daa1f1c1608149058500b604182ae800f055c00191d7227a01747ee8159231249747ec801108f200b401f800700424a7c01e806f011a4a742b9805500864a94157859901071d8c03ec8332e85015609992a6808754cc24c403d807e00443fd81a0805b000c87180e52526001e0b880038022000c00c801c8007001c008815702b2004c23c808907a60084001802d00aa45f401e80e9221d00f68be812501de42fa016c003000e0f4c009925b005a44cc09280ef21b900b6001800724be0f4c01092610ae605648bc8157238e03dc008847900ba0b2419d8803054e20cc3e397430b3a48d2001c15702b211e4001802d007a476407b804324820aac031833a808711e40ac8157000e0f4c0108003005a004401e91d901ee01bc05382a7008644fc02e833a80870f4c8908618805b00b48c54003800e000c01ec479005b0b2440188330569000e23c8157002202241e9802100aa05648cb91a707e6000c8b79769007a1f3c39b802c8007056423c8157002202241e9802100aa465c8d3804323520fcc8b2815f00de163c001404380862132001d1a70afa0e5423c890922ea0aac03182c90ffe1ff49af875d00060b1202ac45705a600ec17187ff26be1d5c16385710b0a15f48fb80852461001e008815702b211e402a808907ae04e403e808308ae0b4c01d82e30ffe4d7c3ab82c70ae2161400391e1242e021604294ca800f00ec22b82e30ffe4d7c16385850ae2150c3fe93d90eae0b4c15c800700ca53248db808584ea06fa041d1ab08f20b2440188332c72464a03ec05507ae04e4957805507ae04e423c82c90ffa4f64948815708f2166c15c806523b5015602a813900e701cc106809280e701cc1178173251101ce05f929480ab055c0c784c9028a04ec05e8111055a4b3a023c00f002e0232020c0bd0222464c96783f1258d004604580190106021c0ab81590026012407080550272021435b80a10052559c00886b90d6e1a34132820b0cd6051405e80470082108405d8073043602ba023d715020602a4023881b02525f540bb40418476172c0a840118d6e559c0c784db09b200440b0808f0d1a19ac35c8631028a04bc081818508f2153cc2185710aa6163c055804103861a4c30b8235040e091c1fc807d040602d410780a9017a028c12f87990f123c0c17882ad04424852051c0cf07ee028a067c0b701f6043c0658d2a816f0c740658d368147028c07d81ed117a043a051c31d02c6098c16882b70f461da43cf891501e20482050c1570141010605e80a304360ab493391e1231e491490b80f700c60102051c0a324ea47b48ce92bf29024932051c221258d0216042805502720564045808701c200640ab8013019e051c05d81450146054408586172bb607bc0e980b6819f021402a813902b2022c04380e1030a004c3318097019e559c97b92f325624bd416c91ac819f198c06741139af604dc6dc404d89b20132050c449009a047a042c05502b2021405041118442086c97640a18272028205ed29102e2093495740a18b964bf40a88616810b020c043815900aa022c070801902ae004c02480bd01764bf4085811b25fa02ec211807f0066044404280a0822303043d88d9d043a394a085c0db034e0282079c25d046d02f62f38223034a0c840c4872d0536176c349405582b2022c04380e1030a006404180490042042c0798111017a540c01481410226027402a4141834a0652089c0a92b5e4bf205ec185022649bc8ca8497017a36ca089c1851b72125c92d917d08ae388a088c1590116021c070818501e6042c00c8049019a04446dc8173041a044c6bd81379c4638dc2018d30822700842e580bb25fa4392088c08b02b2021c0708021010615e4091410f95b20c7457c81ed15d1042e0458145015a04ec0ab81a881e7022c04180e3006a0aa407993eb012503ce04580350552038c04192d5252a086c9f592b481c7008430c40bf84364ad2049c123049a0ab4942405b80b64c44087405b835a07ca021d34f0591009e013818502b20532013c02702ae016a013c0270b1a11ac2208043027e05140ad8141026e024c002939f00a2058407c84e3072a0fa40868649001206fa049c02703ee11ac0ad81430029009e0a781590882010c01381d7072e02fc0494027829e054c2208043028a51542d8811102b205f40b2813f002e05849c3837b033a009c24c809f022501c608587df0fca4c243b882dc809b0514ab38f0a8087063c0ab81088057486c77f80e311810086021802b02b205b40c280cd036201c40458021009a161c2c5814a809b022c0ac8185023204f4045808902b206140a2804d088e3c2c34b80f2809b061420b865f009903ce36c86a3054218ac744985a804300ac0d880710116010c02488af004204340dd801480430334015815902da06140d88157004206dc2c582a100e2022c03f801308f212ec18180f3329248ca0dbc58726c506c605686b90b0e007a0c2c441030901c60158157028a01c40d4813a80e3010c0158157028a) (q (ReplayFast.packedGroup 6 0xb48da91f30072553a016c0650099005e002800302ae004400e815908f2005c016923922fe472c93292750e9a03dc032859b054e010a016c1570022000c00e811f002e16540478005031e1374252815908f200b4933923b230247343d2874d01ee019490582a70017525c0c58039001500b60ab80110006007408f80170b2a00140c7844709ba136c252819f02b200b491b917b0f4a1d34a7682c1240e642c1039821054249ac22c82831a8500b60ab80110006007400b83d5000a067c0ac84790b3600b43a682a7118e059c2b8803b24e6473c8c194fd00ca523201dc59b065a0194012915e805b11e48de80650659005e002800302ae004400e80190e9a48e491b824d247500160028017005a00ec117824d02f24a0a01dc017000a11e42d48067065500b600b85a900ce001423c832b005900de3ea938d059100b600b80050006055c008801d033e01140ac801308f2006412696e929661f04150802d22ca46dcca391f8805b0aaca408a931726032c88a4017800a000c0ab8011003a067c0228159002611e400b802d00325ba4a5987c1054200dc01d918f242e160c966403b855620d45498b930196444201bd1612362651c8f2402d802e00140018157002200740ac847907aa008401691e123c616742b980ff059100b623c8063055600b408e918e805b216c1a182c8802f00140ab801100060074252819f008a056423c917b2392499c2ce801707aa00840cd92690ae60094935858d0d5a06649b1402588b203fc1714017a9661f04903858324d500160088003003a055c0ac8005002e499200ec04500de0f440464017808a051423c8017011a01ac03787c123be463495f87a72589005e1e8877f23be0fec8c6400580060114008815702b211e403385a9000a47b400e83d5057200843eb801723dd00768f68389033e52cc3e0823101aa0a848f38b8902721ae2002c0030b52019c022801102b2004c23c80050556007415c839300325ba4a40911301962a4a00ec2ab0fb2488c7c14005800616a4033847924ea00141ea82b900421f5c93b80179066001e2b99742800b49d4118926f027249fa001c011002e0a9c00e8025002e001409c80070006055c0ac847907a6047c2ca808f005a477c1559264805b063403385a905721f4c073917f239600ec07b8728804b001409c80250006494a00bc005027200940019253000a04e4001815723ea06340028139000e000c0ac8011002611e4031802d0032469407b8017025a1d8c3c8803d265e2bac0618036807b4cbc0628037a26e216c8a7402d80c6063400280070006055c0ac847907a6047c2ca808f002e45fc8c6919d0b520ae4a31885a802f00ec10b4005804a001c001815702b2004c23c8021000a00b401b92d7249246548f38991002e15f403194bd0172017201bc02d000a008401280070006055c0ac804908f2011c02a8037234247c497780630afa0fcc02e40378092004c0ac81570006001c0128021000a00b402380550b4600dc8b191ef007a00ec2be83f3081e0b1488c87c501b6037411a81c6806f01240ac8003000e00940108005005a011c02a803700c6168c0c680b907e6026cbf3919f22a2023c01d80f704821ca43c681cc806f11e4024801302b2000c003802500420014016804700aa018c2d180370b46090420781cd0fde09c201bc063006e026c88991510afa017201bc0370afa15dc973403780c601748609113006e036c16282352665017601d80f7294a0b1202ad173249e494401d857d07e60b143e488392932083c05d80f321ad011e0088049054e005201ed16323de00ec2be83f3064e0b12016c00500420094003800302b200440ab801308f24cbc00b828b229e4ba4926805f25cd005e92492d9232a479c4c8914900c6168c07b8241286204b2002c021000a02b430f4005800a0084012800700060564009930d002e000cbf380c101d215fa00bd12d222645248a8914f00760fcc2ce8658800b055c00880472bfe03340108025000605640c280130092187c09983d7000a00f404e8118800b05840668185000a027c00b4005800a12641658014802f005c007814509964e2cafe85cd014a04ec378860b0496025417789a930b606e2012c00302b20614008815700260124036874d003205240af8595004a448443385af005a00840cc85ff0c3e035c0568697021a03d426f809f0afe00f43728055012e54f40344055a20603948a9403d845a0182016c01102ae1d3403c8018804b05640ab80110e9a052400c8595011e057c1538007000611e401291a124f247c407183d3094a4b0c2d98065005900960ab80110e9a009400c83d301c500960ab80110e9a05640a480190b2a057c153806d000e000c0c2804908f212940c7990b29da16cc16082bd09b6009401e926522fe01942d0804d81ee010ea2182b8804b081c034953d0ac2009433191f2807b081c047806d007a0194034953d0ac20094080403d854e00b41eb8139234900b601d80f7025a1d7ca1787570e521f54213854b03160ae490a86e52589001e001801102ae056423c925d23ae462407b803d00861d3400c802d250e001c03292a1025a1684a1787d50571001e02180112242001a016c1570022010c3a68019005a0f4c89080e28087055c008800324ba00f40ac918923ae03dc23c923f00c604b43b187910381) (ReplayFast.packedGroup 6 0x1402480790012371c013842907ca045403f8193083500267c283050092049c0a3936102ea174c0384007800e004c0248b011bca0cf40048de3001659e46dc400b8092004c58080030ece4c24069964c801301240098b0100f6371418a812a800f0124004814700ea001403c80090036051c076808b000e05340c181f3273a1b8c02d4009800a01e4004801315462fcc0018bf1061a0cbc12d84f9104200ac3a586730cda2f24ae788ff0baa5c3c2ec40038002000a004c08b029a0024003c00500f2045a002c001000a001ca2d839b0045001e0008003013200140058139000d002e00780130132002c000804524260e0c2c6836900fe055c0ac882900620a8413b827f1a7a2b8417e8d30801f004c0058005012200cc006c04912fe2c02005c001015a002c35b957f0131002e05686b900160114ad0400b800a0004a2d80ad000f056402040058002001c056800b006e001416686b68017001c0568001005a0422003c049001e0034003800128b60022003c00d02120114005800f000e0e0c0d992fc8017001c00580b3045e0834877400f801e0aa45e4400f800200341cd800108a200340008109008a055c0ac838300ae061c1b4813d00ed003600081a30009001e007803f0002001c00280110026005ca5e93e9026a00340ab815901760e0c90981870aaa1634886970500ee1e043938057002a00c200bc0072a72001200ac27704fe0362007c007021100360038017006e0012003c0010ff60e72000c021000200340078139000d003e010802f027a000400a8019028a04fc7b8801d033e05a42f889330889003600a8035001e4bf4006400f827e110400080212426005400c814503ba003c0bf817b02a61544250945500a64e1c01287fb05d608a2007c145088204fc0ee921328d2163407c949f001e08a417582ed126e00a40ae84450301003601a804902d6004c05d8151007200ec006809100662ab2006c001004251a422080150032051400681cf007900362208021000251a407c800d001e05148b58081039e3be4231403b80020084a348441002a00640a285bb007600f48b58ef9005100f6a3480f9001e04fcbe9855b0b620fac23190071db60934774403b800200540cb941f0b8100e6220813f0042557c30b4035804200041bf8551070200349c38021000200d404c4001804200040118001029900560108019007200040248015015a1adc1d18105242607da01cc001015a008400c815b009200540fa86b928ae51a408240279b8e2c0c17e8dba804300040098079019a00840a280490212053401d815b02861274021802706fa01440fb80eb00a2003c01e86632872197c14d856305d60fac31281330c2a17bc01c403d8f7e2a8c5e9803d1791010e03c814d019a16342c8837b02de0a840fb811315462f4c01ecb89032219c2013c0790092009c1c3403b80f20004084814d0026012401e8027007601dc249813d01ae01e40a6953503ee2eac5e48bf31546233c5cc403d9d0a05ba01dc153028a128c0008079029a0124013804f2ec2004ca9a83870aa600ec0d5803d0bde182c4078038807b01e4071403b80f200842f8813d0c3d00e65d58aa317a62f241858758806f011401a83830ca205ba016d3c90c3900761cd8145003a0384007800d270e02042a8837f08c605ea014c58d12560e0c007800d073602040da40258b6255fc00e9387001a038200ec0df0e55002e00590f4802f02b400b92df214a09149634017802e0a2413092bc802f426c11790a0802304fca9c400ba1da08c487f400786fe00d41c085510ec20422002c0730245000e0248450800305640ab8011000600740cf84a5031e047c26d84dd088e001400b8001000e1654a9a800b242a490c8c6874d29da0b0401c82a73216081caa798212589002e008800302ae00740cf8007023e1654a9a8001002e00140c7844709ba136c252815908f2002c3a694ed05820a9cc85820730420a84012916901a24862012c025231e4b3413e8042804b1ccc01e9190801749148b891ff27a24e4c1644007800200140018157002200740cf804502b20064a5987c10e9a47fc92391bf2486160c8b84001802e00140018157002200740cf804502b2004c23c8001004a001cb7494b30f820a84005824d225e481492b827d08b202da005d1c1249a44b490180f7031600e413e93d10f0e031c548400788f205640ab80030022007400280170002009400584a507aa00840cd8007249e4704926857300ca166c15c87d700f9001e003924b238600a42a185470b424954a0b925705920a0422c994e805300dca7e40078b360b243fe880327b220cc15c8065000e4712012d17322ba45d4032832d0499002e0008017000a055c0088003003a063c223819f023e056423c82a7003211dc25483d50b2a066c047953529de609401d800b01fa45da005c4a9054e53bcc12800b0b361ccc01691ae8003005c0ab8011000600740c7844709ba136c252819f023e01140ac84790f4a01b43a694ed0582023401482a73216081c0479821054200ec023859b05921ff49ec82b9000201940258733237215d4012404ba2b6553c8b3404788f2002c8d4916f04fe0664025400b801646dc032811c801709f400591f9008711646a1403b807647b48ce92290017019407b800a807700ec8b691a3007b09fc5c4403b8b36))) (q (ReplayFast.packedGroup 2 0x38dc185800e8007000c288800b000a001c09e807902aa02440248cb91b76032400496de8017001c0488049001a00444e78cb71f120ce40054011861a00340038091020e003e19780070122000c05889152e1e1d9c98496d719c10036003809100260032004c7750ef21da43f0873d09ee000c05885110026) (q (ReplayFast.packedGroup 1 0x1e400080070efa1ada003c005000602b403c816f0b1a007a001c013000a012403c800701220554005800300b22b42001c00b000a01e400381550006) (ReplayFast.packedGroup 0 0x28003015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37444 : (runProg 6 (evenMask 217) (s37444,get4 s37444 0) p37444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h20 h24 h60 h64 h76 h78 h80 h92 h102 h103 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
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
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R Z6580 u116 116),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z4564,Z7493,(R u93 Z1070 93)⟩,⟨Z1947,Z5424,Z1947,Z1947⟩,⟨(R u120 Z2818 120),Z5773,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4190 u20 20),(R Z6747 u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨Z1323,(R Z4726 u60 60),(R (R Z7720 u92 92) u116 116),Z1323⟩,⟨Z2194,Z5508,Z2194,Z2194⟩,⟨Z3026,Z5958,Z3026,Z3026⟩⟩,⟨⟨Z455,(R (R Z4302 u20 20) u60 60),(R Z7017 u108 108),Z455⟩,⟨(R u93 Z1498 93),(R Z5265 u60 60),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5586,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3293,Z6108,Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4443,(R (R Z7242 u92 92) u116 116),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1760 u102 102),(R (R Z5343 u20 20) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2530 49),(R Z5680 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3489,Z6368,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R Z6608 u116 116),(R u65 Z29 65)⟩,⟨Z1127,(R (R Z4611 u60 60) u102 102),Z7542,Z1127⟩,⟨Z2003,Z5442,Z2003,Z2003⟩,⟨(R u49 Z2895 49),(R Z5797 u102 102),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4216,(R Z6862 u64 64),(R u65 Z232 65)⟩,⟨(R Z1357 u92 92),(R Z5203 u20 20),(R Z7750 u108 108),(R Z1357 u92 92)⟩,⟨(R Z2237 u108 108),Z5526,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3046,Z5998,Z3046,Z3046⟩⟩,⟨⟨Z524,(R Z4336 u102 102),Z7086,Z524⟩,⟨(R u93 Z1531 93),(R Z5284 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z5611,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u120 Z3310 120),Z6152,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4478 u102 102),(R Z7274 u108 108),(R Z906 u20 20)⟩,⟨Z1815,(R (R Z5364 u20 20) u102 102),Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R Z5708 u102 102),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3566,Z6412,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R (R Z6650 u64 64) u108 108),(R u65 Z63 65)⟩,⟨Z1167,(R Z4643 u103 103),(R Z7591 u116 116),Z1167⟩,⟨(R u109 Z2110 109),Z5463,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2975,(R Z5822 u103 103),Z2975,Z2975⟩⟩,⟨⟨Z300,(R Z4243 u60 60),(R Z6910 u108 108),Z300⟩,⟨Z1404,Z5222,(R Z7777 u108 108),Z1404⟩,⟨(R u45 Z2303 45),Z5544,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6027 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u76 Z547 76),Z4366,(R Z7136 u64 64),(R u76 Z547 76)⟩,⟨(R u93 Z1581 93),Z5305,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u108 108),(R Z5631 u103 103),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3339,Z6204,Z3339,Z3339⟩⟩,⟨⟨Z934,Z4514,(R Z7325 u108 108),Z934⟩,⟨Z1832,(R (R (R Z5382 u20 20) u102 102) u103 103),Z1832,Z1832⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z5726 u103 103),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3619,(R Z6504 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,Z6692,(R u1 Z101 1)⟩,⟨Z1254,(R Z4682 u60 60),(R Z7692 u92 92),Z1254⟩,⟨Z2159,(R (R Z5485 u60 60) u103 103),Z2159,Z2159⟩,⟨Z2994,(R Z5851 u60 60),Z2994,Z2994⟩⟩,⟨⟨(R u8 Z354 8),(R Z4274 u20 20),Z6993,(R u8 Z354 8)⟩,⟨(R u29 Z1476 29),(R Z5244 u60 60),(R Z7805 u116 116),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R (R Z5563 u60 60) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,Z6072,Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4396,Z7179,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5325 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z5660 u60 60),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,Z6260,Z3427,Z3427⟩⟩,⟨⟨Z983,Z4535,(R Z7364 u116 116),Z983⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5402 u20 20),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 Z2764 120),Z5746,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3672,(R Z6548 u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,Z6588,(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),Z4584,(R Z7514 u92 92),(R u93 Z1083 93)⟩,⟨Z1980,Z5429,Z1980,Z1980⟩,⟨Z2831,Z5778,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z182 76),Z4195,(R Z6831 u92 92),(R u76 Z182 76)⟩,⟨Z1330,Z4731,(R Z7735 u116 116),Z1330⟩,⟨Z2203,(R Z5512 u102 102),Z2203,Z2203⟩,⟨Z3031,Z5966,Z3031,Z3031⟩⟩,⟨⟨(R u14 Z476 14),(R Z4309 u20 20),(R (R Z7026 u64 64) u116 116),(R u14 Z476 14)⟩,⟨(R u29 Z1502 29),(R Z5269 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z5596,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3297,(R Z6126 u92 92),Z3297,Z3297⟩⟩,⟨⟨Z830,Z4451,(R Z7250 u108 108),Z830⟩,⟨Z1765,(R (R Z5349 u20 20) u60 60),Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R Z5686 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3496,(R Z6378 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,Z6616,(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),(R Z4616 u102 102),(R (R Z7546 u108 108) u116 116),(R Z1142 u88 88)⟩,⟨(R u8 Z2034 8),(R Z5446 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2933 113),(R Z5802 u102 102),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z247,(R Z4222 u103 103),Z6885,Z247⟩,⟨Z1364,Z5208,(R Z7754 u116 116),Z1364⟩,⟨Z2241,Z5531,Z2241,Z2241⟩,⟨Z3050,(R Z6004 u108 108),Z3050,Z3050⟩⟩,⟨⟨(R Z533 u12 12),Z4342,Z7091,(R Z533 u12 12)⟩,⟨Z1553,(R (R Z5289 u60 60) u103 103),Z1553,Z1553⟩,⟨(R Z2457 u16 16),Z5616,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,Z6164,Z3319,Z3319⟩⟩,⟨⟨Z922,(R Z4483 u103 103),(R Z7280 u116 116),Z922⟩,⟨Z1820,(R Z5368 u20 20),Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z5712,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3582,Z6420,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R Z6656 u116 116),(R u65 Z67 65)⟩,⟨Z1193,Z4651,(R Z7605 u108 108),Z1193⟩,⟨(R u109 Z2122 109),Z5468,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2982,(R Z5827 u103 103),Z2982,Z2982⟩⟩,⟨⟨(R u8 Z308 8),Z4250,Z6946,(R u8 Z308 8)⟩,⟨(R Z1409 u92 92),Z5228,(R Z7782 u116 116),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),Z5549,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6035,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z554,Z4374,(R Z7145 u108 108),Z554⟩,⟨(R u93 Z1591 93),Z5312,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z5641,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3355,(R Z6212 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z959 u20 20),(R Z4519 u102 102),(R Z7344 u92 92),(R Z959 u20 20)⟩,⟨Z1836,(R (R (R Z5387 u20 20) u60 60) u102 102),Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R Z5731 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3635,(R Z6520 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,Z6723,(R u65 Z115 65)⟩,⟨(R u93 Z1281 93),Z4691,(R Z7700 u92 92),(R u93 Z1281 93)⟩,⟨Z2180,(R Z5491 u60 60),Z2180,Z2180⟩,⟨Z2998,Z5856,Z2998,Z2998⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4280 u20 20) u102 102),(R Z7000 u64 64),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1486 93),(R Z5249 u102 102),(R (R Z7819 u108 108) u116 116),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),(R Z5569 u60 60),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),(R Z6078 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4409 u60 60),Z7206,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5329 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z5666,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3452,Z6274,Z3452,Z3452⟩⟩,⟨⟨Z988,(R Z4544 u60 60),Z7375,Z988⟩,⟨(R u109 Z1917 109),(R Z5407 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2775 120),(R (R Z5753 u102 102) u103 103),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3682,Z6556,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z6596,(R u65 Z21 65)⟩,⟨(R u24 Z1096 24),(R Z4594 u102 102),(R Z7525 u116 116),(R u24 Z1096 24)⟩,⟨Z1989,Z5433,Z1989,Z1989⟩,⟨(R u120 Z2874 120),(R Z5786 u60 60),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4202,(R Z6842 u116 116),(R u1 Z195 1)⟩,⟨Z1343,(R Z5195 u20 20),(R Z7740 u64 64),Z1343⟩,⟨Z2215,(R Z5518 u60 60),Z2215,Z2215⟩,⟨Z3035,Z5978,Z3035,Z3035⟩⟩,⟨⟨(R u76 Z489 76),Z4318,Z7044,(R u76 Z489 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5275,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2395 45),Z5601,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u120 Z3301 120),Z6135,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4462,Z7262,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R Z5353 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z5693,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3505,Z6388,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3797,(R Z6628 u64 64),(R u1 Z39 1)⟩,⟨Z1146,(R Z4623 u103 103),(R Z7552 u116 116),Z1146⟩,⟨(R u8 Z2045 8),Z5454,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2946,(R (R Z5808 u60 60) u102 102),Z2946,Z2946⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z4227,Z6892,(R u14 (R u8 Z262 8) 14)⟩,⟨Z1376,(R Z5213 u102 102),(R Z7767 u64 64),Z1376⟩,⟨Z2253,Z5535,Z2253,Z2253⟩,⟨(R (R Z3100 u92 92) u116 116),Z6012,(R (R Z3100 u92 92) u116 116),(R (R Z3100 u92 92) u116 116)⟩⟩,⟨⟨Z538,Z4347,(R Z7106 u64 64),Z538⟩,⟨(R u29 Z1557 29),(R Z5295 u60 60),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5622 u60 60) u102 102),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3325,Z6178,Z3325,Z3325⟩⟩,⟨⟨Z926,Z4491,Z7311,Z926⟩,⟨Z1824,(R (R Z5373 u20 20) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R (R Z5717 u102 102) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3591,Z6430,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3850,(R Z6666 u116 116),(R u65 Z71 65)⟩,⟨(R Z1198 u88 88),(R Z4662 u60 60),(R Z7614 u108 108),(R Z1198 u88 88)⟩,⟨Z2145,(R Z5475 u102 102),Z2145,Z2145⟩,⟨Z2986,(R (R Z5835 u60 60) u103 103),Z2986,Z2986⟩⟩,⟨⟨Z340,(R Z4256 u20 20),(R Z6958 u64 64),Z340⟩,⟨Z1414,Z5233,Z7794,Z1414⟩,⟨(R u109 Z2318 109),(R Z5553 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3180 u64 64),Z6048,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z564,Z4384,(R Z7153 u108 108),Z564⟩,⟨(R u93 Z1595 93),(R Z5316 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),(R Z5650 u60 60),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3393,Z6220,Z3393,Z3393⟩⟩,⟨⟨Z968,(R Z4524 u103 103),(R Z7351 u92 92),Z968⟩,⟨Z1848,(R (R Z5392 u20 20) u103 103),Z1848,Z1848⟩,⟨Z2731,Z5736,Z2731,Z2731⟩,⟨Z3642,Z6534,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,Z6732,(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),Z4702,(R (R Z7706 u92 92) u116 116),(R u93 Z1293 93)⟩,⟨(R Z2185 u108 108),(R Z5496 u60 60),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3015,(R Z5866 u60 60),Z3015,Z3015⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4285 u20 20),Z7004,(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1490 93),(R Z5255 u60 60),(R Z7830 u108 108),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),(R Z5574 u60 60),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3242,Z6086,Z3242,Z3242⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4416,Z7218,(R (R Z748 u13 13) u16 16)⟩,⟨Z1730,(R Z5334 u20 20),Z1730,Z1730⟩,⟨Z2522,Z5671,Z2522,Z2522⟩,⟨Z3458,Z6286,Z3458,Z3458⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z4550,(R Z7379 u108 108),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1934,(R (R Z5415 u20 20) u60 60),Z1934,Z1934⟩,⟨Z2801,(R Z5759 u102 102),Z2801,Z2801⟩,⟨Z3708,(R Z6567 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z6602 u108 108),(R u65 Z25 65)⟩,⟨(R u24 Z1107 24),(R Z4600 u102 102),Z7536,(R u24 Z1107 24)⟩,⟨Z1998,Z5437,Z1998,Z1998⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R (R Z5790 u102 102) u103 103),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u1 Z213 1),Z4210,(R Z6850 u116 116),(R u1 Z213 1)⟩,⟨Z1353,(R (R Z5199 u20 20) u102 102),Z7745,Z1353⟩,⟨Z2232,Z5522,Z2232,Z2232⟩,⟨Z3042,Z5990,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z501 76),Z4331,(R Z7061 u108 108),(R u76 Z501 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5279 u102 102),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2409 109),Z5606,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u120 Z3305 120),(R Z6144 u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4468,Z7269,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1801,(R (R Z5360 u20 20) u60 60),Z1801,Z1801⟩,⟨(R u49 Z2577 49),Z5700,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3546,(R Z6399 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R Z6636 u108 108),(R u1 Z43 1)⟩,⟨(R u24 Z1154 24),(R Z4631 u103 103),(R (R Z7581 u92 92) u108 108),(R u24 Z1154 24)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5458,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2964,(R (R Z5815 u60 60) u102 102),Z2964,Z2964⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4232,Z6896,(R (R Z296 u72 72) u102 102)⟩,⟨Z1383,Z5217,Z7773,Z1383⟩,⟨(R (R Z2267 u12 12) u60 60),Z5540,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u116 116),Z6020,(R (R (R Z3104 u92 92) u108 108) u116 116),(R (R (R Z3104 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4357 u60 60),Z7128,(R u76 Z543 76)⟩,⟨(R u29 Z1567 29),(R Z5300 u60 60),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2475,(R Z5626 u103 103),Z2475,Z2475⟩,⟨Z3331,Z6194,Z3331,Z3331⟩⟩,⟨⟨Z930,Z4506,Z7317,Z930⟩,⟨Z1828,(R Z5377 u20 20),Z1828,Z1828⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z5722 u60 60) u102 102),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3614,Z6444,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3856,Z6676,(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4671,(R Z7688 u92 92),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2152,(R Z5480 u102 102),Z2152,Z2152⟩,⟨Z2990,Z5841,Z2990,Z2990⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4266 u20 20),Z6966,(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z5238 u102 102),(R Z7799 u108 108),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2322 109),(R Z5558 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3195,Z6064,Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4390 u103 103),(R Z7172 u64 64),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5320 u20 20),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2510 113),(R Z5654 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3417,Z6240,Z3417,Z3417⟩⟩,⟨⟨Z972,Z4530,(R Z7356 u116 116),Z972⟩,⟨(R Z1866 u108 108),(R Z5397 u20 20),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2751,Z5741,Z2751,Z2751⟩,⟨Z3651,(R Z6542 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,Z6739,(R u65 Z129 65)⟩,⟨Z1316,Z4707,(R (R Z7714 u92 92) u108 108),Z1316⟩,⟨Z2189,Z5501,Z2189,Z2189⟩,⟨(R Z3020 u60 60),Z5883,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4289 u20 20),Z7011,(R u65 Z434 65)⟩,⟨(R u93 Z1494 93),(R Z5259 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5579,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3261,(R Z6098 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z759 80),Z4428,(R Z7238 u92 92),(R u80 Z759 80)⟩,⟨Z1737,(R Z5339 u20 20),Z1737,Z1737⟩,⟨(R u49 Z2526 49),(R Z5675 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3464,(R Z6360 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z1042,(R Z4556 u102 102),(R Z7385 u116 116),Z1042⟩,⟨Z1941,Z5419,Z1941,Z1941⟩,⟨(R Z2808 u56 56),(R Z5766 u103 103),(R Z2808 u56 56),(R Z2808 u56 56)⟩,⟨Z3718,(R Z6574 u108 108),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3730,Z6582,(R u1 Z5 1)⟩,⟨(R u93 Z1076 93),Z4568,(R Z7494 u108 108),(R u93 Z1076 93)⟩,⟨Z1948,Z5425,Z1948,Z1948⟩,⟨(R u120 Z2820 120),Z5774,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4191 u20 20),Z6771,(R u76 Z175 76)⟩,⟨Z1327,(R Z4727 u60 60),(R (R (R Z7722 u64 64) u92 92) u116 116),Z1327⟩,⟨Z2197,Z5509,Z2197,Z2197⟩,⟨Z3028,Z5960,Z3028,Z3028⟩⟩,⟨⟨Z459,(R (R Z4304 u20 20) u60 60),(R Z7019 u108 108),Z459⟩,⟨(R u93 Z1499 93),Z5266,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z5588,Z2382,Z2382⟩,⟨Z3294,Z6114,Z3294,Z3294⟩⟩,⟨⟨(R u80 Z813 80),Z4447,(R Z7245 u92 92),(R u80 Z813 80)⟩,⟨(R Z1761 u102 102),(R (R Z5344 u20 20) u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2531 49),(R Z5682 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3491,Z6371,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,Z6610,(R u65 Z30 65)⟩,⟨Z1128,(R (R Z4612 u60 60) u102 102),Z7543,Z1128⟩,⟨Z2030,Z5443,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R (R Z5799 u60 60) u102 102),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4218 u102 102),(R (R Z6863 u108 108) u116 116),(R u65 Z233 65)⟩,⟨Z1358,(R (R Z5205 u20 20) u60 60),(R Z7751 u108 108),Z1358⟩,⟨(R Z2238 u108 108),Z5527,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3047,Z6000,Z3047,Z3047⟩⟩,⟨⟨Z525,(R Z4338 u103 103),Z7087,Z525⟩,⟨(R u93 Z1533 93),(R Z5285 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2424 109),Z5612,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3313,Z6154,Z3313,Z3313⟩⟩,⟨⟨(R Z907 u20 20),(R Z4479 u102 102),(R Z7275 u108 108),(R Z907 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z5365 u20 20) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),(R Z5709 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3574,Z6414,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R (R Z6651 u64 64) u108 108),(R u65 Z64 65)⟩,⟨Z1186,(R Z4644 u103 103),(R Z7598 u108 108),Z1186⟩,⟨(R u109 Z2115 109),(R Z5464 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2976,(R Z5823 u103 103),Z2976,Z2976⟩⟩,⟨⟨(R u8 Z302 8),Z4246,(R Z6911 u116 116),(R u8 Z302 8)⟩,⟨Z1406,Z5224,(R Z7778 u108 108),Z1406⟩,⟨(R u45 Z2306 45),Z5545,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6028 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u76 Z548 76),Z4367,Z7137,(R u76 Z548 76)⟩,⟨(R u93 Z1582 93),Z5306,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),(R Z5635 u60 60),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3341,(R Z6206 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z936,Z4515,(R Z7326 u116 116),Z936⟩,⟨Z1833,(R (R Z5383 u20 20) u102 102),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R Z5727 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3620,(R (R Z6508 u92 92) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R Z6708 u64 64),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z4686,(R Z7694 u92 92),(R u29 Z1255 29)⟩,⟨Z2170,(R Z5486 u103 103),Z2170,Z2170⟩,⟨Z2995,Z5852,Z2995,Z2995⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4275 u20 20),(R Z6994 u108 108),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5245,(R (R Z7807 u64 64) u116 116),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2328 109),(R Z5564 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,(R Z6074 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4400,(R Z7181 u108 108),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5326 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z5661,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3428,Z6264,Z3428,Z3428⟩⟩,⟨⟨Z984,Z4536,Z7365,Z984⟩,⟨Z1871,(R Z5403 u20 20),Z1871,Z1871⟩,⟨Z2769,(R Z5750 u60 60),Z2769,Z2769⟩,⟨Z3675,Z6550,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z6592,(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),Z4588,(R (R Z7516 u92 92) u116 116),(R u93 Z1088 93)⟩,⟨Z1983,Z5430,Z1983,Z1983⟩,⟨(R Z2839 u103 103),(R Z5780 u60 60),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z187 76),Z4196,Z6839,(R u76 Z187 76)⟩,⟨Z1332,Z4732,Z7736,Z1332⟩,⟨Z2209,(R Z5513 u103 103),Z2209,Z2209⟩,⟨Z3032,Z5968,Z3032,Z3032⟩⟩,⟨⟨(R u14 Z478 14),(R Z4310 u20 20),(R Z7030 u64 64),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5270,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2386 45),Z5598,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u120 Z3298 120),Z6130,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4452,(R Z7251 u116 116),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R Z5350 u20 20),Z1770,Z1770⟩,⟨(R u113 Z2555 113),(R Z5690 u60 60),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3498,(R Z6380 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3793,Z6620,Z35⟩,⟨(R Z1143 u88 88),(R Z4618 u102 102),(R Z7547 u108 108),(R Z1143 u88 88)⟩,⟨(R u8 Z2037 8),Z5447,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2934 113),(R (R Z5804 u60 60) u102 102),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R Z4223 u103 103),Z6887,(R u14 (R u8 Z249 8) 14)⟩,⟨Z1368,Z5209,(R Z7755 u116 116),Z1368⟩,⟨Z2243,Z5532,Z2243,Z2243⟩,⟨Z3051,(R Z6006 u116 116),Z3051,Z3051⟩⟩,⟨⟨(R Z535 u12 12),Z4343,Z7093,(R Z535 u12 12)⟩,⟨(R u29 Z1554 29),(R Z5290 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5617 u102 102) u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3320,(R Z6166 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z923,Z4486,(R (R Z7282 u64 64) u116 116),Z923⟩,⟨Z1821,(R (R Z5370 u20 20) u60 60),Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R Z5714 u60 60),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3585,(R Z6424 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R Z6658 u116 116),(R u65 Z68 65)⟩,⟨(R Z1195 u88 88),Z4652,(R Z7606 u116 116),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),Z5471,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2983,(R (R Z5829 u60 60) u103 103),Z2983,Z2983⟩⟩,⟨⟨(R u8 Z309 8),Z4251,Z6951,(R u8 Z309 8)⟩,⟨(R Z1410 u92 92),Z5229,(R Z7783 u116 116),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),Z5550,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6036,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z555,Z4378,(R Z7146 u116 116),Z555⟩,⟨(R u93 Z1592 93),(R Z5313 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2498 49),(R Z5644 u60 60),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3357,Z6214,Z3357,Z3357⟩⟩,⟨⟨(R Z960 u20 20),(R Z4520 u102 102),(R (R Z7346 u92 92) u108 108),(R Z960 u20 20)⟩,⟨Z1837,(R (R Z5388 u20 20) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z5732,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3637,(R Z6524 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R Z6724 u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1286 93),Z4692,(R Z7702 u92 92),(R u93 Z1286 93)⟩,⟨Z2182,Z5492,Z2182,Z2182⟩,⟨Z2999,(R Z5860 u60 60),Z2999,Z2999⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4281 u20 20) u103 103),Z7001,(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1487 93),(R Z5250 u103 103),(R (R Z7820 u108 108) u116 116),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z5570,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3234 u64 64),(R Z6080 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z724,(R Z4410 u60 60),Z7207,Z724⟩,⟨Z1712,(R Z5330 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z5667,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,Z6276,Z3454,Z3454⟩⟩,⟨⟨Z1018,Z4546,(R Z7376 u64 64),Z1018⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5409 u20 20) u60 60),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2778,(R Z5754 u102 102),Z2778,Z2778⟩,⟨Z3684,Z6560,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z6598 u64 64),(R u65 Z22 65)⟩,⟨(R u24 Z1099 24),(R Z4595 u102 102),Z7531,(R u24 Z1099 24)⟩,⟨Z1993,(R Z5434 u102 102),Z1993,Z1993⟩,⟨(R u120 Z2880 120),(R Z5787 u60 60),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4203,(R Z6847 u64 64),(R u1 Z200 1)⟩,⟨Z1350,(R Z5196 u20 20),(R Z7741 u108 108),Z1350⟩,⟨Z2229,Z5519,Z2229,Z2229⟩,⟨Z3037,Z5980,Z3037,Z3037⟩⟩,⟨⟨Z495,Z4322,(R Z7046 u108 108),Z495⟩,⟨(R u29 Z1507 29),Z5276,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2396 45),Z5602,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3302,Z6136,Z3302,Z3302⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4463,(R Z7264 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1791,(R (R Z5355 u20 20) u103 103),Z1791,Z1791⟩,⟨(R Z2574 u116 116),(R Z5695 u60 60),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3506,Z6392,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R (R Z6630 u108 108) u116 116),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),(R Z4626 u103 103),(R Z7565 u64 64),(R Z1147 u88 88)⟩,⟨(R u8 Z2048 8),(R Z5455 u102 102),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2952,(R Z5809 u102 102),Z2952,Z2952⟩⟩,⟨⟨(R u14 Z267 14),Z4228,Z6893,(R u14 Z267 14)⟩,⟨Z1380,(R Z5214 u103 103),(R Z7769 u108 108),Z1380⟩,⟨(R Z2263 u60 60),Z5536,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6014,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z539 76),Z4348,(R Z7118 u92 92),(R u76 Z539 76)⟩,⟨(R u29 Z1564 29),Z5296,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,(R Z5623 u102 102),Z2469,Z2469⟩,⟨Z3326,Z6180,Z3326,Z3326⟩⟩,⟨⟨Z927,Z4494,Z7312,Z927⟩,⟨Z1825,(R (R Z5374 u20 20) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R Z5718 u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3595,Z6432,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3853,(R Z6668 u116 116),Z88⟩,⟨(R Z1199 u88 88),Z4666,(R (R Z7617 u64 64) u108 108),(R Z1199 u88 88)⟩,⟨Z2146,(R Z5476 u102 102),Z2146,Z2146⟩,⟨Z2987,(R (R Z5836 u60 60) u103 103),Z2987,Z2987⟩⟩,⟨⟨Z343,(R Z4258 u20 20),Z6961,Z343⟩,⟨(R (R Z1434 u12 12) u20 20),Z5234,(R Z7795 u64 64),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2319 109),(R Z5554 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u64 64),Z6050,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4386 u102 102),(R Z7155 u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1606,(R Z5317 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R Z5651 u60 60),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3395,Z6224,Z3395,Z3395⟩⟩,⟨⟨Z969,Z4526,(R (R Z7352 u64 64) u92 92),Z969⟩,⟨Z1851,(R (R (R Z5394 u20 20) u60 60) u103 103),Z1851,Z1851⟩,⟨Z2734,Z5737,Z2734,Z2734⟩,⟨Z3644,Z6536,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z6735,(R u65 Z126 65)⟩,⟨Z1304,Z4703,(R Z7709 u92 92),Z1304⟩,⟨(R Z2186 u108 108),Z5497,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3016,(R Z5867 u60 60),Z3016,Z3016⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4286 u20 20),(R Z7008 u64 64),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1491 93),Z5256,(R (R Z7831 u64 64) u108 108),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5575,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3258,Z6088,Z3258,Z3258⟩⟩,⟨⟨(R u80 Z755 80),Z4418,(R Z7220 u108 108),(R u80 Z755 80)⟩,⟨Z1733,(R Z5335 u20 20),Z1733,Z1733⟩,⟨(R u49 Z2523 49),(R (R Z5672 u102 102) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3460,Z6288,Z3460,Z3460⟩⟩,⟨⟨(R (R Z1039 u92 92) u116 116),Z4551,(R Z7380 u108 108),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1936,(R (R Z5416 u20 20) u60 60),Z1936,Z1936⟩,⟨Z2802,(R Z5760 u102 102),Z2802,Z2802⟩,⟨Z3710,(R Z6568 u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R Z6603 u108 108),(R u65 Z26 65)⟩,⟨(R u24 Z1108 24),(R Z4602 u102 102),Z7537,(R u24 Z1108 24)⟩,⟨Z1999,Z5438,Z1999,Z1999⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R (R Z5793 u60 60) u102 102) u103 103),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4211,(R Z6855 u64 64),(R u65 Z221 65)⟩,⟨(R Z1354 u92 92),(R (R Z5200 u20 20) u103 103),(R Z7747 u64 64),(R Z1354 u92 92)⟩,⟨Z2233,(R Z5523 u102 102),Z2233,Z2233⟩,⟨Z3043,Z5992,Z3043,Z3043⟩⟩,⟨⟨Z505,Z4332,Z7082,Z505⟩,⟨(R u93 Z1527 93),(R Z5280 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),Z5607,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3306,(R Z6146 u116 116),Z3306,Z3306⟩⟩,⟨⟨Z883,Z4470,(R Z7271 u64 64),Z883⟩,⟨(R Z1812 u103 103),(R Z5361 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z5701,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3547,(R Z6400 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R Z6640 u108 108),(R u1 Z44 1)⟩,⟨(R u24 Z1155 24),(R Z4632 u103 103),(R (R Z7582 u92 92) u116 116),(R u24 Z1155 24)⟩,⟨Z2083,Z5459,Z2083,Z2083⟩,⟨Z2965,(R Z5816 u102 102),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4234,(R Z6900 u64 64),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1386,(R Z5219 u60 60),Z7774,Z1386⟩,⟨(R (R Z2268 u12 12) u60 60),Z5541,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3105,Z6022,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z544 76),(R Z4358 u60 60),Z7129,(R u76 Z544 76)⟩,⟨(R u29 Z1568 29),Z5301,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2476 80),(R Z5627 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3333,Z6196,Z3333,Z3333⟩⟩,⟨⟨Z931,Z4507,Z7318,Z931⟩,⟨Z1829,(R (R Z5379 u20 20) u60 60),Z1829,Z1829⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z5723 u102 102),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3615,(R Z6448 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3857,Z6680,(R u1 Z92 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4672,(R Z7689 u92 92),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2156,(R Z5481 u103 103),Z2156,Z2156⟩,⟨Z2991,(R Z5844 u60 60),Z2991,Z2991⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4270 u20 20),(R Z6970 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z5239 u103 103),(R Z7800 u108 108),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2323 109),(R Z5559 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3202,Z6066,Z3202,Z3202⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4391 u103 103),Z7174,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5321 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5655 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3418,Z6244,Z3418,Z3418⟩⟩,⟨⟨Z979,Z4531,(R Z7361 u64 64),Z979⟩,⟨(R Z1867 u116 116),(R Z5398 u20 20),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2754,Z5742,Z2754,Z2754⟩,⟨Z3663,(R Z6543 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,Z6740,(R u65 Z130 65)⟩,⟨Z1317,(R Z4722 u60 60),(R (R Z7715 u92 92) u108 108),Z1317⟩,⟨Z2191,Z5502,Z2191,Z2191⟩,⟨(R Z3022 u60 60),Z5935,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4292 u20 20),Z7014,(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),(R Z5260 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z5580,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,(R Z6099 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z760 80),Z4429,(R Z7239 u92 92),(R u80 Z760 80)⟩,⟨Z1752,(R Z5340 u20 20),Z1752,Z1752⟩,⟨(R u49 Z2527 49),(R (R Z5677 u60 60) u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3465,Z6362,Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4559 u103 103),Z7395,(R u29 Z1044 29)⟩,⟨Z1943,Z5420,Z1943,Z1943⟩,⟨(R Z2810 u56 56),(R Z5767 u103 103),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3719,(R Z6575 u108 108),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,Z6584,(R u1 Z6 1)⟩,⟨(R u93 Z1077 93),Z4572,(R Z7495 u116 116),(R u93 Z1077 93)⟩,⟨Z1949,Z5426,Z1949,Z1949⟩,⟨(R u120 Z2822 120),(R Z5776 u60 60),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4192 u20 20),Z6798,(R u76 Z176 76)⟩,⟨Z1328,(R Z4728 u60 60),Z7733,Z1328⟩,⟨Z2198,Z5510,Z2198,Z2198⟩,⟨Z3029,Z5962,Z3029,Z3029⟩⟩,⟨⟨(R u14 Z465 14),(R Z4306 u20 20),(R (R Z7021 u64 64) u108 108),(R u14 Z465 14)⟩,⟨Z1500,Z5267,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z5589 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u120 Z3295 120),Z6118,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4448,Z7248,(R u80 (R u76 Z822 76) 80)⟩,⟨Z1762,(R Z5345 u20 20),Z1762,Z1762⟩,⟨(R u49 Z2532 49),(R (R Z5684 u60 60) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3493,(R Z6374 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,Z6612,(R u65 Z31 65)⟩,⟨Z1139,(R Z4614 u102 102),Z7544,Z1139⟩,⟨Z2031,Z5444,Z2031,Z2031⟩,⟨(R u113 Z2927 113),(R Z5800 u102 102),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4219 u102 102),(R (R Z6868 u64 64) u108 108),(R u65 Z239 65)⟩,⟨(R Z1359 u92 92),(R Z5206 u20 20),(R Z7752 u108 108),(R Z1359 u92 92)⟩,⟨(R Z2239 u108 108),(R Z5529 u60 60),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3048,(R Z6002 u108 108),Z3048,Z3048⟩⟩,⟨⟨Z530,(R Z4339 u103 103),(R Z7088 u108 108),Z530⟩,⟨(R u93 Z1535 93),(R Z5286 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,(R Z5614 u60 60),Z2435,Z2435⟩,⟨Z3317,Z6156,Z3317,Z3317⟩⟩,⟨⟨Z920,(R Z4480 u102 102),(R (R Z7277 u64 64) u108 108),Z920⟩,⟨Z1818,(R Z5366 u20 20),Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z5710,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3575,Z6416,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3822,(R (R Z6652 u64 64) u108 108),(R u65 Z65 65)⟩,⟨Z1190,(R Z4647 u103 103),(R Z7599 u116 116),Z1190⟩,⟨(R u109 Z2116 109),(R Z5465 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2978,(R (R Z5825 u60 60) u103 103),Z2978,Z2978⟩⟩,⟨⟨(R u8 Z304 8),Z4247,(R Z6916 u64 64),(R u8 Z304 8)⟩,⟨(R Z1407 u92 92),Z5225,(R Z7779 u108 108),(R Z1407 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5546,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6030,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z550,Z4368,(R Z7138 u108 108),Z550⟩,⟨(R u93 Z1583 93),(R Z5310 u60 60),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),Z5638,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,(R Z6208 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z957 u20 20),Z4516,Z7327,(R Z957 u20 20)⟩,⟨Z1834,(R (R Z5384 u20 20) u102 102),Z1834,Z1834⟩,⟨(R u49 Z2688 49),(R (R Z5729 u60 60) u103 103),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3632,(R (R Z6512 u92 92) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R Z6712 u64 64),(R u1 Z103 1)⟩,⟨(R u29 Z1267 29),Z4687,(R (R Z7698 u92 92) u108 108),(R u29 Z1267 29)⟩,⟨Z2171,(R Z5487 u103 103),Z2171,Z2171⟩,⟨Z2996,(R Z5854 u60 60),Z2996,Z2996⟩⟩,⟨⟨(R u8 Z357 8),(R Z4276 u20 20),(R Z6995 u116 116),(R u8 Z357 8)⟩,⟨(R u93 Z1484 93),Z5246,(R Z7817 u64 64),(R u93 Z1484 93)⟩,⟨Z2329,(R Z5565 u103 103),Z2329,Z2329⟩,⟨Z3209,(R Z6075 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4402,(R Z7182 u116 116),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5327 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z5662,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3430,(R Z6268 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z985,(R Z4542 u60 60),Z7367,Z985⟩,⟨(R u45 Z1873 45),(R (R Z5405 u20 20) u60 60),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2771 120),(R Z5751 u60 60),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3679,Z6552,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,Z6594,(R u65 Z19 65)⟩,⟨Z1091,(R (R Z4591 u102 102) u103 103),Z7522,Z1091⟩,⟨Z1984,Z5431,Z1984,Z1984⟩,⟨(R u120 Z2868 120),Z5781,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z190 u72 72),Z4198,Z6840,(R Z190 u72 72)⟩,⟨Z1341,(R Z5193 u20 20),Z7737,Z1341⟩,⟨Z2210,Z5514,Z2210,Z2210⟩,⟨Z3033,Z5974,Z3033,Z3033⟩⟩,⟨⟨(R Z483 u12 12),Z4314,Z7039,(R Z483 u12 12)⟩,⟨(R u29 Z1504 29),Z5272,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2393 45),(R Z5599 u102 102),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u120 Z3299 120),Z6132,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4457 u60 60),(R Z7258 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1786,(R Z5351 u20 20),Z1786,Z1786⟩,⟨(R u113 Z2556 113),Z5691,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3500,Z6382,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,Z6624,(R u1 Z37 1)⟩,⟨(R Z1144 u88 88),(R Z4619 u102 102),(R Z7550 u108 108),(R Z1144 u88 88)⟩,⟨(R u8 Z2039 8),(R Z5451 u60 60),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2939 113),(R Z5805 u102 102),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z260 8),(R Z4224 u103 103),(R Z6890 u92 92),(R u8 Z260 8)⟩,⟨Z1369,Z5211,(R Z7756 u116 116),Z1369⟩,⟨Z2244,(R Z5533 u102 102),Z2244,Z2244⟩,⟨Z3079,(R Z6008 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R Z536 u12 12),Z4344,(R Z7100 u108 108),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),(R Z5291 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5619 u102 102),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3323,(R Z6168 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z924,Z4487,(R Z7291 u64 64),Z924⟩,⟨Z1822,(R Z5371 u20 20),Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z5715,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3586,(R Z6426 u116 116),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R Z6660 u116 116),(R u65 Z69 65)⟩,⟨(R Z1196 u88 88),Z4655,(R (R Z7612 u108 108) u116 116),(R Z1196 u88 88)⟩,⟨Z2133,(R (R Z5473 u102 102) u103 103),Z2133,Z2133⟩,⟨Z2984,(R Z5830 u103 103),Z2984,Z2984⟩⟩,⟨⟨(R u8 Z310 8),Z4252,(R Z6952 u108 108),(R u8 Z310 8)⟩,⟨(R Z1411 u92 92),Z5230,(R Z7784 u116 116),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5551 u102 102) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,Z6038,Z3158,Z3158⟩⟩,⟨⟨Z556,Z4379,(R Z7151 u64 64),Z556⟩,⟨(R u93 Z1593 93),(R Z5314 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2502 49),Z5645,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3359,Z6216,Z3359,Z3359⟩⟩,⟨⟨Z962,(R Z4522 u103 103),(R (R Z7347 u92 92) u116 116),Z962⟩,⟨Z1838,(R (R Z5389 u20 20) u102 102),Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z5733,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3639,(R Z6528 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R Z6725 u116 116),(R u65 Z117 65)⟩,⟨(R u93 Z1287 93),(R Z4699 u60 60),(R Z7703 u92 92),(R u93 Z1287 93)⟩,⟨(R Z2183 u108 108),Z5493,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3011,(R Z5861 u60 60),Z3011,Z3011⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4282 u20 20) u103 103),(R Z7002 u108 108),(R u8 Z366 8)⟩,⟨(R u93 Z1488 93),Z5251,(R (R (R Z7822 u64 64) u108 108) u116 116),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5571,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3235 u64 64),Z6082,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4414,(R Z7208 u108 108),(R (R Z746 u13 13) u16 16)⟩,⟨Z1723,(R (R Z5331 u20 20) u102 102),Z1723,Z1723⟩,⟨(R u113 Z2520 113),(R Z5669 u60 60),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3455,Z6280,Z3455,Z3455⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z4547,(R (R Z7377 u108 108) u116 116),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1930,(R Z5410 u20 20),Z1930,Z1930⟩,⟨(R Z2785 u102 102),(R Z5756 u102 102),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3691,Z6564,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z6599 u64 64),(R u65 Z23 65)⟩,⟨Z1102,(R Z4596 u102 102),(R Z7532 u108 108),Z1102⟩,⟨Z1994,(R Z5435 u103 103),Z1994,Z1994⟩,⟨(R u120 (R Z2887 u116 116) 120),Z5788,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4206,Z6848,(R u1 Z201 1)⟩,⟨Z1351,(R Z5197 u20 20),(R Z7742 u116 116),Z1351⟩,⟨Z2230,Z5520,Z2230,Z2230⟩,⟨Z3038,(R Z5986 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z499 76),Z4328,(R Z7047 u116 116),(R u76 Z499 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5277 u102 102) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2397 45),Z5603,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3303,Z6138,Z3303,Z3303⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4466,(R Z7265 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1799,(R Z5357 u20 20),Z1799,Z1799⟩,⟨Z2575,Z5696,Z2575,Z2575⟩,⟨Z3519,Z6396,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R (R Z6632 u108 108) u116 116),(R u1 Z41 1)⟩,⟨Z1148,(R Z4627 u103 103),(R Z7578 u92 92),Z1148⟩,⟨(R Z2051 u56 56),(R Z5456 u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2953,(R Z5810 u102 102),Z2953,Z2953⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4230,(R Z6894 u108 108),(R (R Z294 u72 72) u78 78)⟩,⟨Z1381,Z5215,(R Z7770 u116 116),Z1381⟩,⟨(R Z2264 u12 12),Z5537,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R (R Z3102 u92 92) u108 108) u116 116),Z6016,(R (R (R Z3102 u92 92) u108 108) u116 116),(R (R (R Z3102 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u76 Z541 76),Z4350,(R Z7120 u92 92),(R u76 Z541 76)⟩,⟨(R u29 Z1565 29),Z5297,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2470 80),(R Z5624 u102 102),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3327,Z6184,Z3327,Z3327⟩⟩,⟨⟨Z928,Z4495,(R Z7313 u108 108),Z928⟩,⟨Z1826,(R Z5375 u20 20),Z1826,Z1826⟩,⟨(R u113 Z2617 113),(R Z5719 u102 102),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3596,Z6434,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R (R Z6672 u64 64) u116 116),(R u1 Z89 1)⟩,⟨Z1200,Z4667,(R Z7619 u116 116),Z1200⟩,⟨Z2150,(R (R Z5478 u60 60) u102 102),Z2150,Z2150⟩,⟨Z2988,(R Z5837 u103 103),Z2988,Z2988⟩⟩,⟨⟨(R Z347 u72 72),(R Z4260 u20 20),Z6962,(R Z347 u72 72)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5236,(R (R Z7797 u108 108) u116 116),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u109 Z2320 109),(R (R Z5556 u60 60) u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u64 64),(R Z6058 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4387 u102 102),(R (R Z7157 u64 64) u108 108),(R u76 Z593 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5318 u20 20) u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z5652,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3399,Z6228,Z3399,Z3399⟩⟩,⟨⟨Z970,Z4527,Z7353,Z970⟩,⟨Z1857,(R (R Z5395 u20 20) u103 103),Z1857,Z1857⟩,⟨Z2742,Z5738,Z2742,Z2742⟩,⟨Z3647,Z6538,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z6737 u92 92),(R u65 Z127 65)⟩,⟨Z1307,Z4704,(R (R (R Z7712 u92 92) u108 108) u116 116),Z1307⟩,⟨Z2187,Z5498,Z2187,Z2187⟩,⟨Z3017,Z5868,Z3017,Z3017⟩⟩,⟨⟨Z406,(R Z4287 u20 20),(R Z7009 u108 108),Z406⟩,⟨(R u93 Z1492 93),Z5257,(R (R Z7841 u64 64) u116 116),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z5576,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3259,Z6092,Z3259,Z3259⟩⟩,⟨⟨(R u80 Z757 80),Z4424,(R Z7221 u116 116),(R u80 Z757 80)⟩,⟨Z1735,(R (R Z5337 u20 20) u60 60),Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R Z5673 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R Z6292 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z1040 u88 88) u92 92) u116 116),Z4552,(R (R Z7382 u64 64) u108 108),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨Z1937,(R Z5417 u20 20),Z1937,Z1937⟩,⟨Z2804,(R Z5763 u103 103),Z2804,Z2804⟩,⟨Z3715,Z6570,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z6604 u108 108),(R u65 Z27 65)⟩,⟨(R u24 Z1111 24),(R Z4603 u102 102),(R Z7539 u108 108),(R u24 Z1111 24)⟩,⟨Z2001,(R Z5440 u60 60),Z2001,Z2001⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R Z5794 u102 102) u103 103),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4212,(R Z6856 u108 108),(R u65 Z226 65)⟩,⟨(R Z1355 u92 92),(R Z5201 u20 20),(R (R Z7748 u108 108) u116 116),(R Z1355 u92 92)⟩,⟨Z2235,(R Z5524 u103 103),Z2235,Z2235⟩,⟨Z3044,Z5994,Z3044,Z3044⟩⟩,⟨⟨(R Z510 u78 78),(R Z4334 u102 102),(R Z7084 u92 92),(R Z510 u78 78)⟩,⟨(R u93 Z1528 93),(R (R Z5282 u60 60) u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R Z5608 u102 102),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u120 Z3307 120),(R Z6148 u116 116),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R Z904 u20 20),Z4471,(R (R Z7272 u108 108) u116 116),(R Z904 u20 20)⟩,⟨(R Z1813 u103 103),(R Z5362 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R Z5706 u60 60),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3555,(R Z6408 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R Z6644 u108 108),(R u1 Z45 1)⟩,⟨(R u24 Z1158 24),(R (R Z4639 u60 60) u103 103),Z7588,(R u24 Z1158 24)⟩,⟨(R u45 Z2084 45),(R Z5461 u60 60),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),(R (R Z5820 u60 60) u103 103),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4235,Z6903,(R (R Z298 u78 78) u102 102)⟩,⟨Z1401,Z5220,(R Z7775 u64 64),Z1401⟩,⟨(R u45 Z2297 45),(R Z5542 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6024,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z545 76),Z4362,(R Z7130 u108 108),(R u76 Z545 76)⟩,⟨(R u29 Z1569 29),Z5302,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2477 80),(R (R Z5629 u60 60) u103 103),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3335,Z6198,Z3335,Z3335⟩⟩,⟨⟨Z932,Z4510,(R Z7321 u92 92),Z932⟩,⟨Z1830,(R Z5380 u20 20),Z1830,Z1830⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5724 u102 102),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3616,(R Z6496 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R Z6687 u64 64),(R u1 Z99 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4675,(R (R Z7690 u92 92) u108 108),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2157,(R Z5482 u103 103),Z2157,Z2157⟩,⟨Z2992,Z5845,Z2992,Z2992⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4272 u20 20),(R Z6982 u92 92),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1468 29),Z5240,(R Z7801 u108 108),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z5560 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3205,Z6068,Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4392 u103 103),Z7175,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5322 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z5656,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3422,(R Z6252 u92 92),Z3422,Z3422⟩⟩,⟨⟨Z980,Z4532,Z7362,Z980⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5400 u20 20) u60 60),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2757 u56 56),(R Z5744 u60 60),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3668,(R Z6544 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z139,Z3886,(R Z6741 u108 108),Z139⟩,⟨Z1321,(R Z4723 u60 60),(R (R Z7716 u92 92) u108 108),Z1321⟩,⟨Z2192,(R Z5506 u60 60),Z2192,Z2192⟩,⟨(R Z3023 u60 60),Z5954,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4296 u20 20),(R Z7015 u64 64),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),Z5261,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),(R Z5584 u60 60),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3291,Z6102,Z3291,Z3291⟩⟩,⟨⟨Z776,Z4432,(R Z7240 u92 92),Z776⟩,⟨Z1753,(R Z5341 u20 20),Z1753,Z1753⟩,⟨(R u49 Z2528 49),(R Z5678 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3467,Z6364,Z3467,Z3467⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4560 u103 103),(R Z7490 u92 92),(R u29 Z1051 29)⟩,⟨Z1945,(R Z5422 u102 102),Z1945,Z1945⟩,⟨(R u120 Z2815 120),(R Z5771 u60 60),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3725,(R Z6576 u108 108),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,Z6586,(R u1 Z9 1)⟩,⟨(R u93 Z1082 93),(R Z4580 u60 60),(R Z7513 u92 92),(R u93 Z1082 93)⟩,⟨Z1950,(R Z5428 u60 60),Z1950,Z1950⟩,⟨Z2828,Z5777,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z181 76),Z4194,Z6810,(R u76 Z181 76)⟩,⟨Z1329,Z4730,(R Z7734 u108 108),Z1329⟩,⟨Z2199,Z5511,Z2199,Z2199⟩,⟨Z3030,Z5964,Z3030,Z3030⟩⟩,⟨⟨(R u14 Z466 14),(R Z4308 u20 20),(R Z7025 u116 116),(R u14 Z466 14)⟩,⟨(R u29 Z1501 29),(R Z5268 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),(R Z5595 u60 60),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3296,Z6120,Z3296,Z3296⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4450,Z7249,(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R Z1763 u102 102),(R Z5347 u20 20),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2553 113),(R Z5685 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3495,(R Z6376 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,Z6614,(R u65 Z32 65)⟩,⟨Z1140,(R Z4615 u102 102),(R Z7545 u64 64),Z1140⟩,⟨Z2032,(R Z5445 u102 102),Z2032,Z2032⟩,⟨(R u113 Z2928 113),(R Z5801 u102 102),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z244,(R Z4220 u102 102),(R (R Z6873 u64 64) u116 116),Z244⟩,⟨Z1360,(R Z5207 u20 20),(R (R Z7753 u64 64) u108 108),Z1360⟩,⟨(R Z2240 u108 108),Z5530,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3049,(R Z6003 u108 108),Z3049,Z3049⟩⟩,⟨⟨Z531,(R Z4340 u103 103),(R Z7089 u116 116),Z531⟩,⟨(R Z1552 u78 78),(R Z5287 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2456 u64 64),Z5615,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3318,Z6160,Z3318,Z3318⟩⟩,⟨⟨Z921,(R Z4482 u103 103),(R Z7278 u116 116),Z921⟩,⟨Z1819,(R Z5367 u20 20),Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z5711,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3581,Z6418,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R Z6654 u116 116),(R u65 Z66 65)⟩,⟨Z1192,(R Z4648 u103 103),Z7602,Z1192⟩,⟨(R u109 Z2121 109),Z5466,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,(R Z5826 u103 103),Z2979,Z2979⟩⟩,⟨⟨(R u8 Z305 8),Z4248,(R Z6926 u116 116),(R u8 Z305 8)⟩,⟨(R Z1408 u92 92),(R Z5226 u102 102),(R (R Z7781 u64 64) u108 108),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),(R Z5548 u60 60),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6034,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z551,Z4370,(R Z7139 u116 116),Z551⟩,⟨(R u93 Z1590 93),(R Z5311 u60 60),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),(R Z5640 u60 60),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3352,(R Z6210 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z958 u20 20),(R Z4518 u102 102),(R Z7343 u92 92),(R Z958 u20 20)⟩,⟨Z1835,(R (R Z5385 u20 20) u102 102),Z1835,Z1835⟩,⟨(R u49 Z2693 49),(R Z5730 u103 103),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3633,(R Z6516 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,Z6713,(R u1 Z104 1)⟩,⟨Z1278,Z4688,(R (R Z7699 u92 92) u116 116),Z1278⟩,⟨Z2179,Z5489,Z2179,Z2179⟩,⟨Z2997,Z5855,Z2997,Z2997⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4278 u20 20) u102 102),Z6996,(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1485 93),Z5248,(R (R Z7818 u108 108) u116 116),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z5567,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,(R Z6076 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4403,Z7185,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5328 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R Z5664 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3451,(R Z6272 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z986,(R Z4543 u60 60),(R Z7370 u108 108),Z986⟩,⟨Z1894,(R Z5406 u20 20),Z1894,Z1894⟩,⟨(R u120 Z2773 120),Z5752,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3680,Z6554,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z6595,(R u65 Z20 65)⟩,⟨Z1095,(R (R Z4592 u102 102) u103 103),Z7523,Z1095⟩,⟨Z1987,Z5432,Z1987,Z1987⟩,⟨(R u120 Z2869 120),Z5782,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z194,Z4199,(R Z6841 u108 108),Z194⟩,⟨Z1342,(R Z5194 u20 20),Z7738,Z1342⟩,⟨Z2212,Z5516,Z2212,Z2212⟩,⟨Z3034,Z5976,Z3034,Z3034⟩⟩,⟨⟨(R u76 Z488 76),Z4316,(R Z7042 u92 92),(R u76 Z488 76)⟩,⟨(R u29 Z1505 29),(R Z5274 u60 60),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R Z5600 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3300,Z6134,Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4458 u60 60),(R Z7259 u116 116),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1788,(R Z5352 u20 20),Z1788,Z1788⟩,⟨(R u113 Z2557 113),Z5692,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3503,Z6384,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R Z6627 u64 64),(R u1 Z38 1)⟩,⟨(R Z1145 u88 88),(R Z4620 u102 102),(R (R Z7551 u64 64) u108 108),(R Z1145 u88 88)⟩,⟨(R u8 Z2043 8),Z5453,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2942,(R Z5806 u102 102),Z2942,Z2942⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4226,Z6891,(R u14 (R u8 Z261 8) 14)⟩,⟨Z1370,Z5212,(R (R Z7758 u64 64) u116 116),Z1370⟩,⟨Z2247,(R Z5534 u103 103),Z2247,Z2247⟩,⟨(R (R Z3099 u108 108) u116 116),Z6010,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R Z537 u12 12),Z4345,(R Z7101 u116 116),(R Z537 u12 12)⟩,⟨(R u29 Z1556 29),Z5293,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5620 u102 102),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3324,Z6172,Z3324,Z3324⟩⟩,⟨⟨Z925,Z4488,Z7307,Z925⟩,⟨Z1823,(R Z5372 u20 20),Z1823,Z1823⟩,⟨(R u113 Z2614 113),Z5716,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3589,(R Z6428 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3843,(R Z6664 u116 116),(R u65 Z70 65)⟩,⟨(R Z1197 u88 88),Z4656,(R Z7613 u108 108),(R Z1197 u88 88)⟩,⟨Z2136,(R Z5474 u102 102),Z2136,Z2136⟩,⟨Z2985,(R Z5831 u103 103),Z2985,Z2985⟩⟩,⟨⟨Z320,(R Z4254 u20 20),Z6954,Z320⟩,⟨Z1412,(R Z5232 u60 60),(R (R Z7786 u64 64) u116 116),Z1412⟩,⟨(R u109 Z2317 109),(R Z5552 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3179 u64 64),Z6046,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z557,Z4380,(R (R Z7152 u108 108) u116 116),Z557⟩,⟨(R u93 Z1594 93),(R Z5315 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z5646,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,Z6218,Z3392,Z3392⟩⟩,⟨⟨Z967,(R Z4523 u103 103),(R Z7350 u92 92),Z967⟩,⟨Z1845,(R (R Z5391 u20 20) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2720 113),(R Z5735 u60 60),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3641,(R (R Z6532 u64 64) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R Z6730 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1292 93),(R Z4700 u60 60),(R (R Z7705 u92 92) u108 108),(R u93 Z1292 93)⟩,⟨(R Z2184 u108 108),Z5494,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3012,Z5862,Z3012,Z3012⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4284 u20 20) u103 103),(R Z7003 u116 116),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1489 93),Z5253,(R Z7823 u108 108),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z5572,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,Z6084,Z3237,Z3237⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4415,(R Z7209 u116 116),(R (R Z747 u13 13) u16 16)⟩,⟨Z1729,(R (R Z5332 u20 20) u103 103),Z1729,Z1729⟩,⟨(R u113 Z2521 113),Z5670,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3456,Z6284,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z1037 u88 88) u92 92) u116 116),Z4548,(R Z7378 u108 108),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1931,(R Z5411 u20 20),Z1931,Z1931⟩,⟨Z2787,(R (R Z5758 u60 60) u102 102),Z2787,Z2787⟩,⟨Z3696,(R Z6566 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z6600 u64 64),(R u65 Z24 65)⟩,⟨Z1105,(R Z4599 u102 102),(R Z7533 u116 116),Z1105⟩,⟨Z1996,Z5436,Z1996,Z1996⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R Z5789 u102 102) u103 103),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4207,(R Z6849 u108 108),(R u1 Z207 1)⟩,⟨Z1352,(R Z5198 u20 20),Z7743,Z1352⟩,⟨Z2231,Z5521,Z2231,Z2231⟩,⟨Z3041,(R Z5988 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z500 76),Z4329,Z7054,(R u76 Z500 76)⟩,⟨(R u29 Z1509 29),(R Z5278 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2398 45),(R Z5605 u60 60),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u120 Z3304 120),(R Z6142 u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4467,(R Z7266 u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1800,(R Z5358 u20 20),Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R Z5699 u60 60),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3525,(R Z6398 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R Z6634 u108 108),(R u1 Z42 1)⟩,⟨(R u24 Z1152 24),(R Z4628 u103 103),(R Z7579 u92 92),(R u24 Z1152 24)⟩,⟨(R u120 Z2073 120),Z5457,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2963,(R (R Z5814 u60 60) u102 102),Z2963,Z2963⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4231,(R Z6895 u116 116),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1382,Z5216,Z7771,Z1382⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5539 u60 60),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u116 116),Z6018,(R (R (R Z3103 u92 92) u108 108) u116 116),(R (R (R Z3103 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u76 Z542 76),Z4351,(R (R Z7121 u92 92) u108 108),(R u76 Z542 76)⟩,⟨(R u29 Z1566 29),Z5298,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2471 80),(R Z5625 u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3328,(R Z6192 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z929,(R Z4502 u60 60),(R Z7314 u116 116),Z929⟩,⟨Z1827,(R Z5376 u20 20),Z1827,Z1827⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5720 u102 102),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3613,Z6440,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3855,Z6674,(R u1 Z90 1)⟩,⟨(R u24 Z1203 24),Z4670,(R Z7620 u116 116),(R u24 Z1203 24)⟩,⟨Z2151,(R Z5479 u102 102),Z2151,Z2151⟩,⟨Z2989,Z5838,Z2989,Z2989⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4262 u20 20),(R Z6964 u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5237,(R Z7798 u108 108),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2321 109),(R Z5557 u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,Z6062,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4388 u102 102),(R (R Z7162 u64 64) u116 116),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u80 Z1642 80),(R (R Z5319 u20 20) u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2509 113),Z5653,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3413,(R Z6232 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z971,Z4528,(R Z7355 u108 108),Z971⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5396 u20 20) u103 103),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2743,(R Z5740 u60 60),Z2743,Z2743⟩,⟨Z3649,Z6540,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,Z6738,(R u65 Z128 65)⟩,⟨Z1311,Z4706,(R (R Z7713 u92 92) u108 108),Z1311⟩,⟨(R Z2188 u108 108),(R Z5500 u60 60),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3018,(R Z5872 u60 60),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),(R Z4288 u20 20),(R Z7010 u116 116),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z5258,(R Z7852 u64 64),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5578 u60 60),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3260,Z6096,Z3260,Z3260⟩⟩,⟨⟨(R u80 Z758 80),Z4426,Z7224,(R u80 Z758 80)⟩,⟨Z1736,(R Z5338 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R Z5674 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3463,Z6352,Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R Z4555 u102 102),(R Z7383 u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨Z1940,Z5418,Z1940,Z1940⟩,⟨Z2807,(R (R Z5765 u60 60) u103 103),Z2807,Z2807⟩,⟨Z3716,Z6572,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R Z6606 u116 116),(R u65 Z28 65)⟩,⟨Z1114,(R Z4604 u102 102),(R Z7540 u116 116),Z1114⟩,⟨Z2002,Z5441,Z2002,Z2002⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R Z5795 u102 102) u103 103),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4214,(R Z6857 u116 116),(R u65 Z227 65)⟩,⟨(R Z1356 u92 92),(R Z5202 u20 20),(R Z7749 u108 108),(R Z1356 u92 92)⟩,⟨(R Z2236 u108 108),Z5525,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3045,Z5996,Z3045,Z3045⟩⟩,⟨⟨Z512,(R Z4335 u102 102),Z7085,Z512⟩,⟨(R u93 Z1530 93),(R Z5283 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2420 109),(R Z5609 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u120 Z3308 120),Z6150,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R Z905 u20 20),Z4472,(R Z7273 u108 108),(R Z905 u20 20)⟩,⟨(R Z1814 u103 103),(R Z5363 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z5707,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3564,Z6410,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R Z6648 u108 108),(R u65 Z62 65)⟩,⟨Z1161,(R Z4642 u103 103),(R Z7590 u108 108),Z1161⟩,⟨(R u45 Z2089 45),Z5462,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2973,(R Z5821 u103 103),Z2973,Z2973⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4242 u60 60),(R Z6906 u92 92),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1402,Z5221,(R (R Z7776 u108 108) u116 116),Z1402⟩,⟨(R u45 Z2299 45),(R Z5543 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6026 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z546 76),Z4364,(R Z7131 u116 116),(R u76 Z546 76)⟩,⟨(R u93 Z1580 93),(R Z5304 u60 60),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2481 80),(R Z5630 u103 103),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3337,Z6200,Z3337,Z3337⟩⟩,⟨⟨Z933,Z4512,Z7323,Z933⟩,⟨Z1831,(R Z5381 u20 20),Z1831,Z1831⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z5725 u103 103),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3618,(R Z6500 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R Z6688 u64 64),(R u1 Z100 1)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z4676,(R (R Z7691 u92 92) u116 116),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2158,(R Z5483 u103 103),Z2158,Z2158⟩,⟨Z2993,(R Z5850 u60 60),Z2993,Z2993⟩⟩,⟨⟨(R Z352 u103 103),(R Z4273 u20 20),Z6992,(R Z352 u103 103)⟩,⟨(R u29 Z1472 29),Z5242,(R (R Z7802 u64 64) u108 108),(R u29 Z1472 29)⟩,⟨(R u109 Z2325 109),(R Z5561 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,Z6070,Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4394,(R Z7177 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5324 u20 20) u60 60),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z5658,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3424,Z6256,Z3424,Z3424⟩⟩,⟨⟨Z981,Z4534,(R Z7363 u108 108),Z981⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5401 u20 20),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 Z2762 120),Z5745,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3671,(R Z6546 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z141,(R Z3963 u60 60),(R Z6742 u116 116),Z141⟩,⟨Z1322,(R Z4724 u60 60),(R (R (R Z7717 u64 64) u92 92) u108 108),Z1322⟩,⟨Z2193,(R Z5507 u60 60),Z2193,Z2193⟩,⟨(R Z3024 u60 60),Z5956,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4301 u20 20) u60 60),(R (R Z7016 u108 108) u116 116),(R u65 Z452 65)⟩,⟨(R u93 Z1497 93),Z5262,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),(R Z5585 u60 60),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3292 120),Z6106,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4435 u102 102),(R (R Z7241 u92 92) u108 108),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1759 u102 102),(R Z5342 u20 20),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2529 49),(R Z5679 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3488,Z6366,Z3488,Z3488⟩⟩,⟨⟨Z1065,Z4563,Z7492,Z1065⟩,⟨Z1946,(R Z5423 u103 103),Z1946,Z1946⟩,⟨(R u120 Z2817 120),Z5772,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3726,(R Z6578 u116 116),Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37444 ok37444)
