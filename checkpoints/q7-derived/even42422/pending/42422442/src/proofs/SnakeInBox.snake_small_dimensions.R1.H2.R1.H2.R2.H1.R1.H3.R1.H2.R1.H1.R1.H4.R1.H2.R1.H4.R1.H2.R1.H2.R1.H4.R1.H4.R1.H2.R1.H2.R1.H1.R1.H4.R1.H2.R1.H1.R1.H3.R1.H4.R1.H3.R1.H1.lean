import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s28000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 963875879145439248) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 936833944174329870) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 96766553096206) (lf 15369543845) (lf 15369543845))) (node (node (lf 40133852209159) (lf 107214061027344) (lf 40133852209159) (lf 40133852209159)) (node (lf 90673421184014633310388236) (lf 9371720694350722990108) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614661) (lf 16845684774) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449747505) (lf 8560172038198548529174) (lf 7449747505) (lf 7449747505))) (node (node (lf 5435957257) (lf 900827139401121836) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 9297969756748374245422) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 1130533262130511942) (lf 16309199059) (lf 16309199059)) (node (lf 140753864818872) (lf 130853024677926) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 3825410071) (lf 1135030264486920288) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 698134917183275016) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 96766150443016) (lf 8389369885) (lf 8389369885)) (node (lf 3195157) (lf 9076870048736472842308) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 1135030259721961488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231119024) (lf 1044920335634071572) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911047) (lf 1153035863346249742) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 123158389325840) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 936845489918836784) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 7305658340891777351716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 819754099167117364) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 9371909855430677545006) (lf 134702591025301) (lf 134702591025301)) (node (lf 990909030104334484) (lf 1107999867945271376) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445872513900345000124) (lf 8560226095687728234544) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269899) (lf 1143997876691730448) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 1044920334828765192) (lf 2056381) (lf 2056381)) (node (lf 193520556802128) (lf 17180983304) (lf 193520556802128) (lf 193520556802128)) (node (lf 3309861) (lf 127557308317776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3162487) (lf 10000343173) (lf 10000343173)) (node (lf 15637880997) (lf 9371720692151699734552) (lf 15637880997) (lf 15637880997)) (node (lf 14295834821) (lf 10403102742) (lf 14295834821) (lf 14295834821)) (node (lf 16040943819) (lf 8560027921910960783380) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 963853888912908312) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221903) (lf 8264925065921484406828) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906414733) (lf 891813891691561016) (lf 15906414733) (lf 15906414733)) (node (lf 2023543) (lf 8560181053094384680996) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 1008906383028650038) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258007) (lf 9298167918430513791028) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1130537662458789992) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067261) (lf 8560172056890246201400) (lf 17249067261) (lf 17249067261))) (node (node (lf 532505) (lf 900814488306286608) (lf 532505) (lf 532505)) (node (lf 8389140541) (lf 1130500272888872972) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 7674638245168773726220) (lf 1990885) (lf 1990885)) (node (lf 3375413) (lf 135255903092846) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 8265006119719660945432) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 11007123492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523735087) (lf 7231862349700968775702) (lf 8523735087) (lf 8523735087))) (node (node (lf 95667109314694) (lf 954848888547205148) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737416605713) (lf 9298023798844391161900) (lf 35737416605713) (lf 35737416605713)) (node (lf 1504262754050588686) (lf 16845930564) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 140204310421719) (lf 101166210285606) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615582834835) (lf 1144019866924638272) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405158271937331252) (lf 8265096213702441074752) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827027) (lf 8707502788712033533960) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 8560181070686570725444) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 864790088797028368) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 1107970729880502284) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 1153051256375050252) (lf 7047258181) (lf 7047258181)) (lf 3473729)))) (node (node (node (node (lf 155659) (lf 3408215) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 954873077803057168) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575929) (lf 1130531059349127182) (lf 4362575929) (lf 4362575929)) (node (lf 7047274567) (lf 1153018271159943182) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205138888510980100) (lf 100060054863888) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 7895990175650529263644) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 1071947981182058534) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047094321) (lf 8560181045397803286550) (lf 7047094321) (lf 7047094321))) (node (node (lf 1204243) (lf 1135001675037114412) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 9297978763947629002798) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 1130538759688732742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089211) (lf 1153052357631524902) (lf 2089211) (lf 2089211))) (node (node (lf 31337759285257) (lf 1144052852273938499) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581241) (lf 1130493675550572552) (lf 1581241) (lf 1581241)) (node (lf 15101304989) (lf 101164197019656) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 127556637229126) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 6420169582758764707864) (lf 12416508069) (lf 12416508069)) (node (lf 581699) (lf 1098963531162615828) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 135249460641806) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 139646432993296) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 8265042150715703230492) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027415749) (lf 1044931880975925296) (lf 14027415749) (lf 14027415749)) (node (lf 68727329169461) (lf 7305703376888051138596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83417800140907063963435012) (lf 963869287243235380) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 7084369478396991160372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653250196) (lf 15838961772) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1720444884832141422) (lf 127555160834096) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 846763051944411276) (lf 819740897712504848) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056383) (lf 1130534357481406472) (lf 2056383) (lf 2056383)) (node (lf 123709958095056) (lf 6051171644292049518604) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227943) (lf 135253889826896) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 15637880969) (lf 7895990173451506008088) (lf 15637880969) (lf 15637880969)) (node (lf 15369674949) (lf 1130533258909286422) (lf 15369674949) (lf 15369674949)) (node (lf 8389501035) (lf 8781478922788425629716) (lf 8389501035) (lf 8389501035))) (node (node (lf 774704907278172292) (lf 1134990677303123992) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959783715651750) (lf 8264952087519248678956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062970472298791052) (lf 16845832248) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13798732086116386258998) (lf 127554355527716) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6641530511650192507012) (lf 1144014371850010678) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322647) (lf 9298023804341949300790) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108003719927611542) (lf 1130537662727225452) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249067201) (lf 8560181064089500958776) (lf 17249067201) (lf 17249067201))) (node (node (lf 794689) (lf 1135001672419213328) (lf 794689) (lf 794689)) (node (lf 4094009373) (lf 1130512367516958732) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 8707691942095406694412) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 17181884534) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 8265042148516679974936) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 1130533259848810532) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 9076536757075279380502) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140973577) (lf 1008892084880957468) (lf 1140973577) (lf 1140973577)) (node (lf 11879702701) (lf 9371846803936382615596) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 1071964473856475204) (lf 5436416017) (lf 5436416017)) (node (lf 16577896633) (lf 8707745999584586399782) (lf 16577896633) (lf 16577896633))) (node (node (lf 118209782161559) (lf 1144024264971190339) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 9371909865326282195008) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 6789068426640514777096) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 1153030369411907652) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 1008905279020367888) (lf 1400995) (lf 1400995)) (node (lf 532543) (lf 698140415144149006) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 7674521152677973508110) (lf 7852564549) (lf 7852564549)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1144024264971190288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197744817) (lf 140747891392526) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986798663) (lf 1153029266276384782) (lf 7986798663) (lf 7986798663))) (node (node (lf 10268778631) (lf 109955995164688) (lf 10268778631) (lf 10268778631)) (node (lf 130304007577741) (lf 7084360458003596869660) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 1130538757541249062) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657385142991847472) (lf 114359276273686) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14161191059) (lf 819750800632234030) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 9371810776238875213870) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544200348022960848916) (lf 16846028880) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14020088513050675347548) (lf 107763951239216) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715094446217) (lf 810731499300257808) (lf 101715094446217) (lf 101715094446217)) (node (lf 499755) (lf 1130504670667014152) (lf 499755) (lf 499755)) (node (lf 2072797) (lf 8781541966586139164680) (lf 2072797) (lf 2072797)) (node (lf 3440927) (lf 135253218738246) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 15637815463) (lf 8264843990133075312664) (lf 15637815463) (lf 15637815463)) (node (lf 1630403) (lf 792718756635082774) (lf 1630403) (lf 1630403)) (node (lf 7047258185) (lf 1153051256509267982) (lf 7047258185) (lf 7047258185))) (node (node (lf 1155085) (lf 783715955561054232) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 9298122869240100470812) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906463885) (lf 1071953478740197424) (lf 15906463885) (lf 15906463885)) (node (lf 16443662549) (lf 7305739405685070168100) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235091) (lf 1008913530995081268) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 9371765743541136310324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1540278906820018198) (lf 16846323828) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 141304358953199) (lf 135251742343216) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8117414155484147122316) (lf 963856087935844368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 698136016963354636) (lf 1400987) (lf 1400987)) (node (lf 140752589652176) (lf 8707502790911056789516) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375405) (lf 130857453863016) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279761125512) (lf 8264952076524132401176) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5839069255) (lf 1130538756467507222) (lf 5839069255) (lf 5839069255)) (node (lf 15906726061) (lf 9002902902068126203924) (lf 15906726061) (lf 15906726061))) (node (node (lf 3154255887) (lf 783715955829489692) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 7379517379178834346028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747527) (lf 1107986673805738040) (lf 7449747527) (lf 7449747527)) (node (lf 16577880279) (lf 135250937036836) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 954868679756505152) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9371846809433940754486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1130538762373087342) (lf 761931) (lf 761931)) (node (lf 141304224555201) (lf 127555697705016) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 4362313745) (lf 864786790262095888) (lf 4362313745) (lf 4362313745)) (node (lf 12953559213) (lf 1044920335097200652) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 108861046964236) (lf 1925315) (lf 1925315)) (lf 3277113))) (node (node (node (lf 10134610055) (lf 107212584452112) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 9298167903037351002136) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874311) (lf 792724804284579878) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017663150) (lf 7674638250666331865110) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5435957263) (lf 1144003926019784732) (lf 5435957263) (lf 5435957263)) (node (lf 105564995961004) (lf 9298122878036193493036) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223433) (lf 140754334285892) (lf 6510223433) (lf 6510223433)) (node (lf 17248985321) (lf 8560181054193896308774) (lf 17248985321) (lf 17248985321))) (node (node (lf 7896026202252887867526) (lf 1008922877850550356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 9298167929425630068808) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 6789077433839769534472) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 130855037943876) (lf 3178761) (lf 3178761))) (node (node (lf 10773132750418740527108) (lf 900819985864507408) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341879) (lf 792718756098211854) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 8560027918612425900046) (lf 16443580645) (lf 16443580645)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 1144030862041055248) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305118384) (lf 891797948303196180) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 8560226076996030562318) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 117653516083216) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707655931444491223180) (lf 8264961085922410414108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560226109437932765320) (lf 882802294390292528) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443662547) (lf 130851950936086) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 1008901984982138926) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 8265096203806836424750) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319253) (lf 1071971070926241872) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852565098911132447113276) (lf 8707755012281399296048) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101165338640520) (lf 954846689523597328) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564861) (lf 936833943771676680) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 1153035862943596552) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 9003056051943247773766) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 7084324427007554584600) (lf 12416589989) (lf 12416589989)) (node (lf 46734143692805) (lf 1130511268676403222) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908965) (lf 1153003977911222292) (lf 1908965) (lf 1908965))) (node (node (lf 9887652997285959254020) (lf 864780748853870616) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524510351) (lf 6641611587432091074604) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906611409) (lf 1130538758212337712) (lf 15906611409) (lf 15906611409)) (node (lf 16443547861) (lf 7305793448880598712356) (lf 16443547861) (lf 16443547861))) (node (node (lf 86321931657349) (lf 1144013269854871604) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 9298023803242437673012) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 2097403) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106302) (lf 9003083061446384140336) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 237585) (lf 783720896249823248) (lf 237585) (lf 237585)) (node (lf 1548349) (lf 738675560435449868) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 90169349013516) (lf 843843) (lf 843843)) (node (lf 3359023) (lf 130857722298476) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 9371765728147973521432) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 1130500274499485732) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484269) (lf 130851816718356) (lf 16980484269) (lf 16980484269))) (node (node (lf 9597698182) (lf 864776894858919964) (lf 9597698182) (lf 9597698182)) (node (lf 3288719405) (lf 7379562415175108132908) (lf 3288719405) (lf 3288719405)) (node (lf 5033746447) (lf 936856485035114564) (lf 5033746447) (lf 5033746447)) (node (lf 17114783927) (lf 1153051257985663012) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832447000599) (lf 1008913531800387648) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 8265042170506912530496) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 8707493781512778776584) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 17181376568) (lf 3187075) (lf 3187075))) (node (node (lf 6509764625) (lf 1008901980485435408) (lf 6509764625) (lf 6509764625)) (node (lf 12685058205) (lf 1071941932861472780) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 127552744914956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522875))) (node (node (node (lf 13355901063) (lf 94568939094032) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 7084324429206577840156) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 1130512369261789222) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976913) (lf 8560117995003019984918) (lf 7449976913) (lf 7449976913))) (node (node (lf 3288473613) (lf 810742501865848876) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 6715425586424339398702) (lf 12148170899) (lf 12148170899)) (node (lf 15034097864) (lf 13288562758) (lf 15034097864) (lf 15034097864)) (node (lf 140753999134952) (lf 114360350015526) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1677910037) (lf 1135024762163740739) (lf 1677910037) (lf 1677910037)) (node (lf 12416639129) (lf 9298167937122211463254) (lf 12416639129) (lf 12416639129)) (node (lf 8389402717) (lf 1153011673687425032) (lf 8389402717) (lf 8389402717)) (node (lf 3195149) (lf 8707908145663846449220) (lf 3195149) (lf 3195149))) (node (node (lf 12148121765) (lf 1135007169977434128) (lf 12148121765) (lf 12148121765)) (node (lf 12953575607) (lf 882790748645785614) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 91268994875406) (lf 15906676933) (lf 15906676933)) (lf 3359055))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1008911876090232848) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 10403037198) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041038983332) (lf 8560081961807954444302) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 40133852209157) (lf 98966985670672) (lf 40133852209157) (lf 40133852209157)) (node (lf 90673421238059478307651596) (lf 6715398554930970476572) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 1044926383417786406) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726417) (lf 8707745990788493377558) (lf 7315726417) (lf 7315726417))) (node (node (lf 44533509398537) (lf 963864884029186092) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579237) (lf 9371756733043346669614) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 1071965573368102982) (lf 14295916691) (lf 14295916691)) (node (lf 1024123) (lf 134151559610406) (lf 1024123) (lf 1024123))) (node (node (lf 31337759301641) (lf 1144037461594194016) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515701) (lf 698136016694919176) (lf 1515701) (lf 1515701)) (node (lf 15101305045) (lf 8707655911099364409352) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 1153055658179723332) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 127005875298439) (lf 1144037459110920208) (lf 127005875298439) (lf 127005875298439)) (node (lf 1153027620096901296) (lf 1130531059751780372) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911015) (lf 127552879132686) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 138549404860432) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 9298023790048298139676) (lf 26941189349415) (lf 26941189349415)) (node (lf 1925323) (lf 1130517867491098672) (lf 1925323) (lf 1925323)) (node (lf 2007157) (lf 91270471270436) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 864790095440904244) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 9298167915131978907694) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364884) (lf 1130538760359821392) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445872513899808129212) (lf 8707800048277673082928) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 774704900767711248) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 1130531058946473992) (lf 1564851) (lf 1564851)) (node (lf 141302345490641) (lf 1153051256106614792) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326245) (lf 129756331606096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 15637717129) (lf 6715398552731947221016) (lf 15637717129) (lf 15637717129)) (node (lf 15369576645) (lf 16845553686) (lf 15369576645) (lf 15369576645)) (node (lf 16040943787) (lf 96766955749396) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246853) (lf 1008889885857701912) (lf 10537246853) (lf 10537246853)) (node (lf 131403384971431) (lf 9371729710346070769708) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472298791108) (lf 1130512370469748792) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 69826975260727) (lf 8707755005684329529380) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117110136316053) (lf 1008913531129298998) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 9371954894725486215220) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 1108013062084804712) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304359002337) (lf 8781532985775163473976) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 794649) (lf 954857684640038928) (lf 794649) (lf 794649)) (node (lf 4094074925) (lf 882790748511567884) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 96766418878476) (lf 1876163) (lf 1876163)) (node (lf 3391797) (lf 17181818990) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 9298023787849274884120) (lf 11611234443) (lf 11611234443)) (node (lf 1035937878814244998) (lf 16845668388) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909359) (lf 7305649325995941199894) (lf 909359) (lf 909359))) (node (node (lf 9346855575561) (lf 963859940924637212) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477613) (lf 9371810775139363586092) (lf 4362477613) (lf 4362477613)) (node (lf 1504262754050555918) (lf 1044942876092203076) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 9372058511608756486326) (lf 7305793449980110340134) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118207768879251) (lf 954873085252239432) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405154423445291032) (lf 9371900858127027437632) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827019) (lf 8781289765007005958152) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 8781541999571487998020) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 900818886352863248) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 1130538755796418572) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 1153055654421626892) (lf 7047258149) (lf 7047258149)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 963880277192015888) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 1071941932995690510) (lf 4362543153) (lf 4362543153)) (node (lf 7047274535) (lf 7674674275065304383502) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205143286557491204) (lf 105564055535632) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739125901) (lf 8264925057125391384604) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 1130534359494672422) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657385143260479568) (lf 8707754997987748134934) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1543675923) (lf 1144008874291871788) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 9371765740242601426990) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 140750777180230) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 101166881374256) (lf 2056435) (lf 2056435))) (node (node (lf 3825410057) (lf 702645106632753168) (lf 3825410057) (lf 3825410057)) (node (lf 12953526425) (lf 1130494775062216712) (lf 12953526425) (lf 12953526425)) (node (lf 1810645) (lf 107761266884616) (lf 1810645) (lf 1810645)) (node (lf 3490077) (lf 129755660517446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 7084252369413516525592) (lf 11208532105) (lf 11208532105)) (node (lf 614467) (lf 1130538756333289492) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 17181032462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 734172511369134104) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 9298059818845317169180) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906513099) (lf 1130531061630828592) (lf 15906513099) (lf 15906513099)) (node (lf 13724936101522781798452) (lf 96768029491236) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 83418980840614172431630340) (lf 963869282075697204) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 7379517383576880857140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 16846258284) (lf 1761367) (lf 1761367)) (node (lf 1720444884832141374) (lf 129754184122416) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 990878240020267148) (lf 864776894657298448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 1130537656016338952) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 6493893502061884063756) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260711) (lf 17181573200) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 828759099600830600) (lf 8264925054926368129048) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295801989) (lf 1071941933532561430) (lf 14295801989) (lf 14295801989)) (node (lf 8389500973) (lf 1153022669609173012) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 1144003925751349272) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 9297969755648862617644) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970471896088716) (lf 1130531062167699512) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13798700558169410289718) (lf 129753378816036) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822122132367603810436) (lf 1144014369366499382) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 9371810780636921724982) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 140754334613612) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358772929) (lf 8707755016679445807160) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1946361873) (lf 1144008871808172048) (lf 1946361873) (lf 1946361873)) (node (lf 8389107757) (lf 936833944040112140) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 7305793435686459179020) (lf 1892547) (lf 1892547)) (node (lf 3506487) (lf 1153052362329145452) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134560903) (lf 83565232717840) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 9371846792941266337816) (lf 15771984011) (lf 15771984011)) (node (lf 44535120453701) (lf 1071946881670430756) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654017663206) (lf 7231871356900223533078) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 26939175854089) (lf 1008913529384468508) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751783085) (lf 8265096202707324796972) (lf 106114751783085) (lf 106114751783085)) (node (lf 794705) (lf 1130534361507938372) (lf 794705) (lf 794705)) (node (lf 17249001705) (lf 9076680881059448520742) (lf 17249001705) (lf 17249001705))) (node (node (lf 819738705199775878) (lf 1144024269602144328) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 9298167925027583557696) (lf 12416639157) (lf 12416639157)) (node (lf 2056403) (lf 81372987424776) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 114362363281476) (lf 3514795) (lf 3514795))) (node (node (lf 1466531) (lf 1135006070465789968) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 738675560569667598) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 82472901722126) (lf 7852564517) (lf 7852564517)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 963886874261880848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115557171377) (lf 140754333843470) (lf 106115557171377) (lf 106115557171377)) (node (lf 7986798631) (lf 108861181181966) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370119) (lf 116559171977232) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 8264952078723155656732) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 140748629696550) (lf 128107132035209) (lf 128107132035209)) (node (lf 1657384043480219696) (lf 8781587010278994346006) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 14161207443) (lf 864786790463569966) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 7896107279136445759534) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879316) (lf 1044949473161969744) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088513050675347516) (lf 1153029268558086192) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84122707067016) (lf 819738698689216528) (lf 84122707067016) (lf 84122707067016)) (node (lf 516147) (lf 882790748243132424) (lf 516147) (lf 516147)) (node (lf 1810589) (lf 114358336749576) (lf 1810589) (lf 1810589)) (node (lf 3473695) (lf 17181491270) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 9297861658262689251352) (lf 12416508041) (lf 12416508041)) (node (lf 1663171) (lf 792716006044074006) (lf 1663171) (lf 1663171)) (node (lf 1621353597059760200) (lf 1153052356020912142) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 24740957921293) (lf 810737553325326360) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 9371909845535072895004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832771269) (lf 1130534360165761072) (lf 14832771269) (lf 14832771269)) (node (lf 16980549861) (lf 101166076067876) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626131) (lf 1135006073083625524) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 7379562419573154644020) (lf 1499191) (lf 1499191)) (node (lf 1540295949585891350) (lf 16510050422) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141304358887615) (lf 17181311024) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 188431) (lf 1008892084880637968) (lf 188431) (lf 188431)) (node (lf 2056363) (lf 698139315498287116) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 8781289767206029213708) (lf 843877) (lf 843877)) (node (lf 3391789) (lf 134155988795496) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 1044936280432230536) (lf 7379517368183718068248) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6912811079) (lf 140754333909014) (lf 6912811079) (lf 6912811079)) (node (lf 16980484325) (lf 114359142055956) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154239499) (lf 810737553593761820) (lf 3154239499) (lf 3154239499)) (node (lf 1450033) (lf 8264961094718503436332) (lf 1450033) (lf 1450033)) (node (lf 5436399631) (lf 1130538758749208632) (lf 5436399631) (lf 5436399631)) (node (lf 16577880247) (lf 17181212708) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910035) (lf 963875879145463872) (lf 1677910035) (lf 1677910035)) (node (lf 9076626847213796245654) (lf 9371900852629469298742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 140754334629998) (lf 680011) (lf 680011)) (node (lf 17248821441) (lf 129754720993336) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509797393) (lf 900815587817930768) (lf 6509797393) (lf 6509797393)) (node (lf 12953559197) (lf 1130531059214909452) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 1153030365653811212) (lf 1925283) (lf 1925283)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 89620666875920) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 9371954879332323426328) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453641) (lf 882796796832153638) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654017630382) (lf 96767089967126) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 44533509398543) (lf 1144000075715338268) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466419) (lf 9298167914032467279916) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 936857584546742342) (lf 5436416017) (lf 5436416017)) (node (lf 17248985273) (lf 8707755006783841157158) (lf 17248985273) (lf 17248985273))) (node (node (lf 963870386017198214) (lf 1135023662652096579) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953526455) (lf 9371954905720602493000) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956932425629850) (lf 7305586267904576503816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 134153572876356) (lf 3211529) (lf 3211529))) (node (node (lf 10773348927599370608674) (lf 954863182198259728) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 516143) (lf 792711607997562894) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 1153011674090078222) (lf 15638241477) (lf 15638241477)) (lf 3293511)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 12282290311) (lf 1008923970718318608) (lf 12282290311) (lf 12282290311)) (node (lf 9445602264933595545776) (lf 936833944576983060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257863) (lf 8707800029585975410702) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490004101) (lf 117660831105040) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486540) (lf 7379562406379015110684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044945627757707400) (lf 1130511270421233712) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662515) (lf 134150485868566) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 1008913530592428078) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573461) (lf 9371900848231422787630) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 1130534362313244752) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224719085) (lf 8781541988576371720240) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101165338624136) (lf 963853888912556048) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548467) (lf 1130517864806744072) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 127552476479496) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 8781713137456840015942) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 7379472332187444281368) (lf 11879620745) (lf 11879620745)) (node (lf 11953940559313576148996) (lf 891797948437413910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908937) (lf 6125057704176870785044) (lf 1908937) (lf 1908937))) (node (node (lf 95118293049483) (lf 864774695835664408) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524477583) (lf 7084333445201925619756) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513037) (lf 140749300785200) (lf 15906513037) (lf 15906513037)) (node (lf 16443416757) (lf 107763145932836) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339658901) (lf 864791188510081078) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 9371810779537410097204) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 1130533264412213352) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445881521099733975230) (lf 1153052358302613552) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 532509) (lf 810742494416699408) (lf 532509) (lf 532509)) (node (lf 4362575925) (lf 1130493675819008012) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 8707601870102859120652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408175) (lf 134156257230956) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 7181017131) (lf 7379562404179991855128) (lf 7181017131) (lf 7181017131)) (node (lf 118210990497927) (lf 882795697320525860) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135037413930598572) (lf 17181081620) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95667109314694) (lf 878307490923020316) (lf 95667109314694) (lf 95667109314694)) (node (lf 35737416622097) (lf 7822284272944942678060) (lf 35737416622097) (lf 35737416622097)) (node (lf 7449665551) (lf 1130517868833275972) (lf 7449665551) (lf 7449665551)) (node (lf 16577781975) (lf 96768163708966) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 1135012670153392192) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558581) (lf 9298059838636526469184) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 8781280757807751200776) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 1153051259327840312) (lf 3195139) (lf 3195139))) (node (node (lf 6510092313) (lf 1135002771930857488) (lf 6510092313) (lf 6510092313)) (node (lf 16980091061) (lf 1130534357749841932) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 94562496643088) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 7379472334386467536924) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 936839992360697894) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976881) (lf 1153022669743390742) (lf 7449976881) (lf 7449976881))) (node (node (lf 5435957261) (lf 810742495423397932) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 7084360467899201519662) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 16845946950) (lf 1728595) (lf 1728595)) (node (lf 140753999134904) (lf 8560226090190170095654) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 13745439023113) (lf 1144031961552699459) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 9371954913417183887446) (lf 12953526453) (lf 12953526453)) (node (lf 6510321693) (lf 7305658325498614562824) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 9076843027138708570180) (lf 3244301) (lf 3244301))) (node (node (lf 11611185285) (lf 1144014369366392848) (lf 11611185285) (lf 11611185285)) (node (lf 12953575599) (lf 1130511268139532302) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 1153012773601722382) (lf 15906676901) (lf 15906676901)) (lf 3408207))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 1135012667535654928) (lf 1368103) (lf 1368103)) (node (lf 1144019871287656622) (lf 16845488142) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892455) (lf 8707655914397899292686) (lf 1892455) (lf 1892455))) (node (node (lf 40133852274697) (lf 98960543219728) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421238059478307602444) (lf 7084333436405832597532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 1130531060959739942) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726385) (lf 9076680872263355498518) (lf 7315726385) (lf 7315726385))) (node (node (lf 5436219409) (lf 1008900885470511148) (lf 5436219409) (lf 5436219409)) (node (lf 64325255864371) (lf 7379517380278345973806) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 1130534361642156102) (lf 16309215443) (lf 16309215443)) (node (lf 1040507) (lf 135251071254566) (lf 1040507) (lf 1040507))) (node (node (lf 1677893641) (lf 1144037459110920259) (lf 1677893641) (lf 1677893641)) (node (lf 12416622745) (lf 1130485978969063432) (lf 12416622745) (lf 12416622745)) (node (lf 1843421) (lf 8781442887394336833544) (lf 1843421) (lf 1843421)) (node (lf 3162391) (lf 114362497499206) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1144052852273938448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 1071941933398343700) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 129751902421006) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 138546787147792) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 9371810766343270563868) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 11812429872) (lf 1663115) (lf 1663115)) (node (lf 68727329415221) (lf 8707610890496253411364) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465157) (lf 864790088998453300) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 9371954891426951331886) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 15570526312) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9335178535360133824700) (lf 8781587024572645507120) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1946329101) (lf 783712100156669968) (lf 1946329101) (lf 1946329101)) (node (lf 1564843) (lf 1130533257969762312) (lf 1564843) (lf 1564843)) (node (lf 141302345474257) (lf 1153052355618258952) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162407) (lf 130855843250256) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3277175) (lf 13221568645) (lf 13221568645)) (node (lf 12416589961) (lf 7084333434206809341976) (lf 12416589961) (lf 12416589961)) (node (lf 13490495621) (lf 1044920335768289302) (lf 13490495621) (lf 13490495621)) (node (lf 9224444023324234301610) (lf 7674674278363839266836) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988677) (lf 1008913529116033048) (lf 11610988677) (lf 11610988677)) (node (lf 131403384938639) (lf 7084360466799689891884) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280788394124) (lf 936849887965347896) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 69826975031351) (lf 8781541981979301953572) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108525670533) (lf 1135007172595253302) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 9372080995515052818484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 1130538761970434152) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304359002305) (lf 9076680890955053170744) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 532497) (lf 963864884028997648) (lf 532497) (lf 532497)) (node (lf 4094074909) (lf 1130511268005314572) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 8707655913298387664908) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 135256305746036) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 9371810764144247308312) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 1044925283906158628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735087) (lf 90170020102166) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 963856087936163868) (lf 1140973581) (lf 1140973581)) (node (lf 3288702993) (lf 7896107278036934131756) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 1130531062973005892) (lf 1712209) (lf 1712209)) (node (lf 17249001717) (lf 107763280150566) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615582834823) (lf 963880284506996808) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937331224) (lf 8265105220901695832128) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056415) (lf 9002650693891923230728) (lf 2056415) (lf 2056415)) (node (lf 3416479) (lf 9002902928456405270596) (lf 3416479) (lf 3416479))) (node (node (lf 1351843) (lf 954862082686615568) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 140747891376140) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 6493920524759159963662) (lf 7315693637) (lf 7315693637)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109418018) (lf 1008916274136809488) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11806208975238779568176) (lf 1130534357884059662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986864231) (lf 1153022669206519822) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205143287027277830) (lf 105557613084688) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390243469) (lf 9297942725255005323292) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 1130537658029604902) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657385143260479536) (lf 8781541974282720559126) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10134659219) (lf 1144008871808360492) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 7896071250339426730030) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 140754334302278) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 8707691961886615994416) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 774702701744422928) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515673) (lf 792718755695558664) (lf 1515673) (lf 1515673)) (node (lf 16980353237) (lf 1153029265873731592) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 130855172161606) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 7379400274593406222360) (lf 15637733541) (lf 15637733541)) (node (lf 680003) (lf 747682760361295894) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 8781695092272004923406) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 702645109250031640) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 9371846795140289593372) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415693) (lf 1062946279485440048) (lf 14027415693) (lf 14027415693)) (node (lf 13724904574675183108148) (lf 8707655926492527198244) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321931657363) (lf 1008905283517022260) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 8264961099116549947444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 15973179502) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884832075838) (lf 130853695766576) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 990895282651873428) (lf 900805692213133328) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 1130538755527983112) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942032) (lf 7674485122781442850828) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 8781695128555888640080) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 1044936280432230564) (lf 9297942723055982067736) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670170696942895236) (lf 1130534358420930582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980484331) (lf 107762072190996) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154255887) (lf 1143997876692082712) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715651726) (lf 9371756731943835041836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970472298741900) (lf 1071957876786708536) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13798732086115580952630) (lf 130852890460196) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7822230218758660702340) (lf 900825483422752832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 7822320307239519846454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1130537662861443182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050849) (lf 8781541992974418231352) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362313753) (lf 810743593928343568) (lf 4362313753) (lf 4362313753)) (node (lf 8389107741) (lf 10403020812) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 107761535320076) (lf 1892515) (lf 1892515)) (lf 3178809))) (node (node (node (lf 11208302727) (lf 89620398407696) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 8265105198911463276568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 140748495478820) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144045712696983726) (lf 7305658333195195957270) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361898505) (lf 1134996726765027356) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460911) (lf 9371900847131911159852) (lf 12953460911) (lf 12953460911)) (node (lf 6510223377) (lf 1130537660042870852) (lf 6510223377) (lf 6510223377)) (node (lf 17249001657) (lf 1153029267886997542) (lf 17249001657) (lf 17249001657))) (node (node (lf 963853893275631750) (lf 963886874261880899) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107974297) (lf 9371954901322555981888) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 1153002877594271752) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 127556503011396) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 1144013269854748688) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 747682759824424974) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 6493992582353198022670) (lf 6778560549) (lf 6778560549)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 12282355879) (lf 1008922871206674448) (lf 12282355879) (lf 12282355879)) (node (lf 141300197728433) (lf 1130494775867523092) (lf 141300197728433) (lf 141300197728433)) (node (lf 6912794663) (lf 8781541969884674048014) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004103) (lf 116553870237712) (lf 13490004103) (lf 13490004103)) (node (lf 6936768500368374268044) (lf 7084369465202851627036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249747652) (lf 140754334040102) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986913395) (lf 127553416003606) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 900815593925050414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 8265042160611307880494) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 1130531063778312272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050675216444) (lf 108863462883376) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 101165338640532) (lf 864774695634010128) (lf 101165338640532) (lf 101165338640532)) (node (lf 417835) (lf 1130511267736879112) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 8560226073697495678984) (lf 16980353181) (lf 16980353181)) (node (lf 3490079) (lf 8707908146763358076998) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 15637880999) (lf 9371648634557661675544) (lf 15637880999) (lf 15637880999)) (node (lf 1728707) (lf 1130500273559961622) (lf 1728707) (lf 1728707)) (node (lf 15638257865) (lf 6789077440436839301140) (lf 15638257865) (lf 15638257865))) (node (node (lf 80999653353768227677749252) (lf 819744752580083736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943849737030778894) (lf 9298167905236374257692) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15906513093) (lf 1130537658700693552) (lf 15906513093) (lf 15906513093)) (node (lf 16980549845) (lf 8707691955289546227748) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108525670547) (lf 1135006070465912884) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 7896071253637961613364) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419007622332438) (lf 16846340214) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310388959) (lf 8781713125362212110384) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 157234323701774) (lf 1134992876326060048) (lf 157234323701774) (lf 157234323701774)) (node (lf 2056347) (lf 1130484879725854732) (lf 2056347) (lf 2056347)) (node (lf 827427) (lf 6051198665889813790732) (lf 827427) (lf 827427)) (node (lf 3440941) (lf 135255500439656) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 1044936280432214152) (lf 8264961083723387158552) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 56630687899719) (lf 747687708499165220) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127590573) (lf 127553281785876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 385039) (lf 819744752848519196) (lf 385039) (lf 385039)) (node (lf 35737416622125) (lf 9297978762848117375020) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747471) (lf 891820488761327684) (lf 7449747471) (lf 7449747471)) (node (lf 17114783975) (lf 8781695104366632828964) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691192343) (lf 1008911880586788928) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 9371954895824997842998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558312547454173258) (lf 1130538762775740532) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 1157564759124213952) (lf 130854232637496) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 6510092317) (lf 954858784151683088) (lf 6510092317) (lf 6510092317)) (node (lf 16980123837) (lf 1062934733606715404) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 114358605185036) (lf 1990851) (lf 1990851)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 85766403489808) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 9372080980121890029592) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 1130511269750145062) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712696983726) (lf 7231952421693516349462) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1140957193) (lf 783720904101576748) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 9371954890327439704108) (lf 3691421747) (lf 3691421747)) (node (lf 6510223377) (lf 1130517868967493702) (lf 6510223377) (lf 6510223377)) (node (lf 16443580601) (lf 8781541983078813581350) (lf 16443580601) (lf 16443580601))) (node (node (lf 963870385950048390) (lf 1144030862041055299) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639129) (lf 9372081006510169096264) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 82472499068936) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 135253084520516) (lf 3260681) (lf 3260681))) (node (node (lf 10773348923200854310916) (lf 963870381587218448) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341871) (lf 828747553117241358) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 6494001589552452780046) (lf 15638241445) (lf 15638241445)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 1135024762163740688) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231151800) (lf 10403086356) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 8781587005880947834894) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490135177) (lf 123156241842192) (lf 13490135177) (lf 13490135177)) (node (lf 8707709974640019669132) (lf 7822284264148849655836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747592) (lf 891809493645049904) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577880275) (lf 17181098006) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509587) (lf 1135002774548742190) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 8265105211006091182126) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1098992668690514000) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445872513900345131228) (lf 1153030368069730352) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286299) (lf 1008889885857349648) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 10402988040) (lf 1548459) (lf 1548459)) (node (lf 139653010940118) (lf 129751499767816) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227941) (lf 9003083073541012045894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3195253) (lf 4630814725) (lf 4630814725)) (node (lf 15637815461) (lf 7895981166252251250712) (lf 15637815461) (lf 15637815461)) (node (lf 97926681115941660810297348) (lf 1130512368188047382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 7305649324896429572116) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246859) (lf 954852741401444376) (lf 10537246859) (lf 10537246859)) (node (lf 131403519221927) (lf 7379481350381815316524) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906611397) (lf 882806692436803640) (lf 15906611397) (lf 15906611397)) (node (lf 139104664330421) (lf 1153029267752779812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108525703317) (lf 900819991971561526) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508503) (lf 7896107282434980642868) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1071984265065775208) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099197104318) (lf 7305793459875714990136) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 794653) (lf 819749693805658128) (lf 794653) (lf 794653)) (node (lf 4362575917) (lf 747682759690207244) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 1153011673955860492) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 135255768875116) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (node (lf 3154468875) (lf 7822284261949826400280) (lf 3154468875) (lf 3154468875)) (node (lf 127008023044231) (lf 891802896575283236) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 6125057705276382412822) (lf 1957999) (lf 1957999))) (node (node (lf 11678113930) (lf 900827138327379996) (lf 11678113930) (lf 11678113930)) (node (lf 4362477615) (lf 7896071249239915102252) (lf 4362477615) (lf 4362477615)) (node (lf 1504262754050588742) (lf 13154607172) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577781943) (lf 8707655927592038826022) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 1135012667535679552) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813337) (lf 9371846814931498893376) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 1152998479547695112) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 1153052358839484472) (lf 3219847) (lf 3219847))) (node (node (lf 6510092305) (lf 1144009971319816208) (lf 6510092305) (lf 6510092305)) (node (lf 12684992669) (lf 1098963530625744908) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 130851279847436) (lf 7315726437) (lf 7315726437)) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 107213926793232) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90671650296583557193433100) (lf 7895981168451274506268) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874249) (lf 1130517866820010022) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944145) (lf 7305793441184017317910) (lf 7449944145) (lf 7449944145))) (node (node (lf 44533509398541) (lf 864785697394393132) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308953267) (lf 7822230230848925761582) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 1044943975603830854) (lf 5839167571) (lf 5839167571)) (node (lf 135256306679992) (lf 127554489745446) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 31337759301653) (lf 1135030262339436640) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 9372081014206750490710) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369941) (lf 1153012773199069192) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 9003074065242245660740) (lf 3293453) (lf 3293453))) (node (node (lf 15369347237) (lf 900825483422728208) (lf 15369347237) (lf 15369347237)) (node (lf 17114341567) (lf 891797947900542990) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 6789194530728616263694) (lf 16443547845) (lf 16443547845)) (lf 3457359))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 30239724199943) (lf 1144019866924613648) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581121) (lf 1044920335231418382) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 8781442890692871716878) (lf 7986815079) (lf 7986815079))) (node (node (lf 9739988966106397196292) (lf 100066497314832) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577771) (lf 7379481341585722294300) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 1130533259983028262) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315529777) (lf 108861718052886) (lf 7315529777) (lf 7315529777))) (node (node (lf 82209907429028706310520840) (lf 1008913530458210348) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 64324987412517) (lf 8264961095818015064110) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 1107994370387132486) (lf 14430134419) (lf 14430134419)) (node (lf 2072827) (lf 17181229094) (lf 2072827) (lf 2072827))) (node (node (lf 3825410069) (lf 1144052854756982908) (lf 3825410069) (lf 3825410069)) (node (lf 12953526425) (lf 738675560167014408) (lf 12953526425) (lf 12953526425)) (node (lf 16980386013) (lf 1153018270757289992) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 8707800060372300988486) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 6346382606463792283672) (lf 11879637157) (lf 11879637157)) (node (lf 565315) (lf 1130534358286712852) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 130851414065166) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 139648916504592) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060967) (lf 7896107269240841109532) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 16845766704) (lf 15772246155) (lf 15772246155)) (node (lf 68727329300533) (lf 8781397866791225835556) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46732801187861) (lf 900827139937992756) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 9372080992216517935150) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 16846225512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 1153035865627951152) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038557708) (lf 810733698323546128) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564827) (lf 1071941932593037320) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942032) (lf 1153055654153191432) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211559) (lf 134154378182736) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3342711) (lf 10000375941) (lf 10000375941)) (node (lf 15637815433) (lf 7379481339386699038744) (lf 15637815433) (lf 15637815433)) (node (lf 117111478853765) (lf 1130531059885998102) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941613) (lf 101165002326036) (lf 1941613) (lf 1941613))) (node (node (lf 11611119757) (lf 1134996726496591896) (lf 11611119757) (lf 11611119757)) (node (lf 7010555477762724118670) (lf 7822230229749414133804) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062963874826322060) (lf 12349300792) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13798732086116386390070) (lf 114360215797796) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 117110136348821) (lf 1135007169977540662) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 8265006136212335362102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 1130534364192292972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249067233) (lf 108863999754296) (lf 17249067233) (lf 17249067233))) (node (node (lf 794641) (lf 1008900880973791248) (lf 794641) (lf 794641)) (node (lf 8389107765) (lf 891797947766325260) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1153018271025725452) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 17181868148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 7896107267041817853976) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 1062939682415673380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203773485231) (lf 8560027923010472411158) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 26939175854093) (lf 1008895937198424092) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477585) (lf 8265042159511796252716) (lf 4362477585) (lf 4362477585)) (node (lf 663625) (lf 1130533261996294212) (lf 663625) (lf 663625)) (node (lf 16577896681) (lf 8560172046994641551398) (lf 16577896681) (lf 16577896681))) (node (node (lf 118207768879239) (lf 1135017070347386952) (lf 118207768879239) (lf 118207768879239)) (node (lf 1405158271937314840) (lf 9298122889031309770816) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1826971) (lf 1152999579059339272) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 9076689904751377694788) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 963869282075574288) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 698139315632504846) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 6493929531958414721038) (lf 7315693605) (lf 7315693605)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1135017065582231568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115691389105) (lf 1130538755930636302) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927719) (lf 107761669537806) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205143287027277828) (lf 107215269134352) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130304007577765) (lf 9371729701549977747484) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 1107976778201088038) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657385143260282928) (lf 1153030366324899862) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12013707411) (lf 810743601377476654) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 8265006131814288850990) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879364) (lf 13959913552) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072701) (lf 7305793455477668479024) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 783709901133381648) (lf 101715094462601) (lf 101715094462601)) (node (lf 499763) (lf 1130500272620437512) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 108860778528776) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 134153707094086) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3260777) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 7895909108658213191704) (lf 11879637129) (lf 11879637129)) (node (lf 1614019) (lf 1130494776001740822) (lf 1614019) (lf 1614019)) (node (lf 7047274569) (lf 1153049057485979662) (lf 7047274569) (lf 7047274569))) (node (node (lf 7453250302387237781643) (lf 774708756306296856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 8265105201110486532124) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906463941) (lf 1130533260654116912) (lf 15906463941) (lf 15906463941)) (node (lf 16980549875) (lf 7231952429390097743908) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516071190675) (lf 1008905279020490804) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 9297978767246163886132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1540295949585891398) (lf 16846274670) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 14093884496544902529086) (lf 134152230699056) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 990895282651873420) (lf 954848888546885648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056371) (lf 140747891343368) (lf 2056371) (lf 2056371)) (node (lf 140752589668560) (lf 78074720927756) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326247) (lf 129757942218856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881714614408) (lf 9371729699350954491928) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630279) (lf 1130537656955863062) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 108861583835156) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 139279) (lf 774708756574732316) (lf 139279) (lf 139279)) (node (lf 8781505959783715618958) (lf 7084369473998944649260) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436432399) (lf 1130534360702631992) (lf 5436432399) (lf 5436432399)) (node (lf 17114783987) (lf 134151425392676) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230220957683957892) (lf 900827140743299136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 9298059833138968330294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1108016360619688046) (lf 761939) (lf 761939)) (node (lf 17249050817) (lf 114361557975096) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509797401) (lf 819750793317302288) (lf 6509797401) (lf 6509797401)) (node (lf 12953559221) (lf 16845471756) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 8707745985290935238668) (lf 1990891) (lf 1990891)) (lf 3211577))) (node (node (node (lf 13355786375) (lf 83567380201488) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 9371909843336049639448) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 140754334023716) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407344877742) (lf 91269531746326) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288473615) (lf 1134992876326379548) (lf 3288473615) (lf 3288473615)) (node (lf 12953460909) (lf 8265105209906579554348) (lf 12953460909) (lf 12953460909)) (node (lf 663569) (lf 1130538759554515012) (lf 663569) (lf 663569)) (node (lf 16577798329) (lf 108862791794726) (lf 16577798329) (lf 16577798329))) (node (node (lf 963870386017198226) (lf 1008922871206674499) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526455) (lf 9372081002112122585152) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 6124994647185017716744) (lf 2056395) (lf 2056395)) (node (lf 3383707) (lf 129755526299716) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 864791188308672528) (lf 55528894341157) (lf 55528894341157)) (node (lf 516151) (lf 1130494775464869902) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 90169483231246) (lf 15906709733) (lf 15906709733)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 11745419399) (lf 1135023662652096528) (lf 11745419399) (lf 11745419399)) (node (lf 141300197695665) (lf 1130500273425743892) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040927463) (lf 114358739402766) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268778629) (lf 117653515821072) (lf 10268778629) (lf 10268778629)) (node (lf 8707709976289488486564) (lf 7379517370382741323804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936859236700815496) (lf 1130504673351368752) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577896691) (lf 129752439291926) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 900827139535339566) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 9371846805035894243374) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 1130533262801600592) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050138345532) (lf 8560181059691454447664) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 828746454143238280) (lf 900803493189845008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11585104751533025017898) (lf 891797947497889800) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101321431) (lf 8707800026287440527368) (lf 15101321431) (lf 15101321431)) (node (lf 3211553) (lf 8781695123058330501190) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 15637733513) (lf 6715389545532692463640) (lf 15637733513) (lf 15637733513)) (node (lf 1613893) (lf 882790749182656534) (lf 1613893) (lf 1613893)) (node (lf 1908967) (lf 82473304375316) (lf 1908967) (lf 1908967))) (node (node (lf 9887652990688889487364) (lf 819738699561877528) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524510375) (lf 9371954881531346681884) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027366541) (lf 1107982275759226928) (lf 14027366541) (lf 14027366541)) (node (lf 16980549813) (lf 9076626836764408348708) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136283283) (lf 1144013272338382900) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930775) (lf 8265006135112823734324) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116164807) (lf 2097307) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099734106334) (lf 9003074054247129382960) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 237593) (lf 1144000075715018768) (lf 237593) (lf 237593)) (node (lf 9224227824150015983770) (lf 698140415009931276) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942183) (lf 82472767504396) (lf 942183) (lf 942183)) (node (lf 3457325) (lf 17181769832) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 9297978751853001097240) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 792723704772952100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 129752305074196) (lf 15906676909) (lf 15906676909))) (node (node (lf 95667109314694) (lf 864780749122306076) (lf 95667109314694) (lf 95667109314694)) (node (lf 26941189365777) (lf 9371765739143089799212) (lf 26941189365777) (lf 26941189365777)) (node (lf 7449698375) (lf 1130512371275055172) (lf 7449698375) (lf 7449698375)) (node (lf 17114783959) (lf 9003074047650059616292) (lf 17114783959) (lf 17114783959))) (node (node (lf 5838675991) (lf 1008911876090257472) (lf 5838675991) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 9372080996614564446262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 7674476113383164837896) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 135252279214136) (lf 3162371) (lf 3162371))) (node (node (lf 4362280977) (lf 963865983540641808) (lf 4362280977) (lf 4362280977)) (node (lf 12685058221) (lf 1130533258238197772) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 8707800028486463782924) (lf 1990819) (lf 1990819)) (lf 3473723))) (node (node (node (lf 11208417415) (lf 107212852920336) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 6420241642551826022428) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 891803996086911014) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976937) (lf 101165136543766) (lf 7449976937) (lf 7449976937))) (node (node (lf 26939175837705) (lf 878297596391964716) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282405043) (lf 9372080991117006307372) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 13288824902) (lf 15101206729) (lf 15101206729)) (node (lf 17248886969) (lf 1153030367398641702) (lf 17248886969) (lf 17248886969))) (node (node (lf 1253401) (lf 1008923970718318659) (lf 1253401) (lf 1253401)) (node (lf 1515703) (lf 9371954912317672259668) (lf 1515703) (lf 1515703)) (node (lf 6510321749) (lf 1153003977105915912) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 17181474884) (lf 3293449) (lf 3293449))) (node (node (lf 10773348927598900822020) (lf 1008906378532012048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1040447) (lf 1130504671069667342) (lf 1040447) (lf 1040447)) (node (lf 16443613413) (lf 7674593210272011567118) (lf 16443613413) (lf 16443613413)) (lf 3457353)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 1144031961552699408) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231151792) (lf 16845537300) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577847527) (lf 9076734911060837531662) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803497552822404) (lf 123151745310736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 7896071240443822080028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249731208) (lf 1130512369932877872) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16309182643) (lf 7231871364596804927524) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 1144009973803499566) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 9298122879135705120814) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364932) (lf 1130537660848177232) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445872513900345131196) (lf 114361021104176) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269907) (lf 1134990677302771728) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 16845438984) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 130851011411976) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 1153052359779008582) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 12416491657) (lf 8264916047727113371672) (lf 12416491657) (lf 12416491657)) (node (lf 11953940565910645915652) (lf 936833944711200790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 90169885884436) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988683) (lf 954846689523949592) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155279) (lf 7822203208151649861676) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832672909) (lf 1130511270958104632) (lf 14832672909) (lf 14832672909)) (node (lf 9298262528114529304756) (lf 108862657576996) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516071190661) (lf 900827140072210486) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239992635415) (lf 8265096207105371308084) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068439) (lf 1130534363923857512) (lf 135804653068439) (lf 135804653068439)) (node (lf 9408965512754617893054) (lf 107764488110136) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 204817) (lf 864785690750451728) (lf 204817) (lf 204817)) (node (lf 4362575901) (lf 792718755963994124) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 1153012773467504652) (lf 1925349) (lf 1925349)) (node (lf 3506479) (lf 17181802604) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 7181033515) (lf 7896071238244798824472) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575462789314) (lf 1130512369127571492) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1040495) (lf 6789140491931134230550) (lf 1040495) (lf 1040495))) (node (node (lf 11678113926) (lf 954852741669879836) (lf 11678113926) (lf 11678113926)) (node (lf 3288719377) (lf 8265006130714777223212) (lf 3288719377) (lf 3288719377)) (node (lf 1504246260973486094) (lf 13154345028) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577650871) (lf 7231952430489609371686) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546404981246148614) (lf 1144019869408149568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 7896161332227578953792) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 78074452492296) (lf 1810587) (lf 1810587)) (node (lf 3227907) (lf 108864805060676) (lf 3227907) (lf 3227907))) (node (node (lf 10625756967207180632080) (lf 819754091852234768) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 16980091053) (lf 1130537656284774412) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 17181016076) (lf 7852597349) (lf 7852597349)) (lf 3408193))) (node (node (node (lf 1122313) (lf 95668450738192) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 8264916049926136627228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101424440460528091144) (lf 11141341222) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449944113) (lf 107762206408726) (lf 7449944113) (lf 7449944113))) (node (node (lf 3288473609) (lf 864785690951942188) (lf 3288473609) (lf 3288473609)) (node (lf 8929043885775664726162) (lf 8264952088618760306734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 1130531063107223622) (lf 14430150867) (lf 14430150867)) (node (lf 140753999036600) (lf 129753513033766) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1677910025) (lf 1135030259721961539) (lf 1677910025) (lf 1677910025)) (node (lf 12953526453) (lf 9372081019704308629600) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 7674638242969750470664) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 1153051260133146692) (lf 3457297) (lf 3457297))) (node (node (lf 15369412773) (lf 954868679756480528) (lf 15369412773) (lf 15369412773)) (node (lf 12819292335) (lf 1130512367651176462) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 7674638246268285353998) (lf 16443547813) (lf 16443547813)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p28000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71445c50f3861e425a7f5c1c51472299452e8a63079613bc382857d0c96197c7f550ef87fe0d3270cc5d7004d36b6086816c8c8713bc87744bfa1ca12442478095013602746d685b11c32438c17690f7097e104487984ef019a388225fc4bf0c863f4a879c1bf038e292a877c0d10cc63872321c19d085e130405e864309de43b67d28fa10cee3e8a321c6431fe31c2406f4643a022190c0134e1b85661c147f84643821e0edc321826c9c3316c40d7c19d035d1ece87987b29c0b17e481641af8b2606ba0fac1e1006a09ec0fa4dad813a38146d64dc1821a05326d6d0e3207a16c26d5cdab1b8236b407c8dfe9c0b12442478095013a43d487183fb07fa43dc26080df1e41380e70c80f1020a380c3418e049c33386407781b31ce138666ff8e1b0d0a3862790d0ed21de3c84077867b1c3543de05280d6a1eb027486e90e29e4b06fc51f4f219e463c9433b8f20a16b0e5c85a884ea1e7214c43050e5813a43947ea85b0844b079c3138224a1cb439424790f18ea616ba877c68101e219f470150eda1da03c40828e06a1db3c940778e1ca1d7162451550e7871210822d8c1c721cd16be2d885570b5d1f9643487d9872e1f943ec50e990c61f2642487c8a1cf06fc0dc8a30a1cb02747ea8a2aa1c7071c0df81c514c1438651590df833a06ba86ec38908311cce39990db87f619b2515c1c5037e06e45154dc181de03946e05089838e422241ec84d1079436605280d89b5703c407d81051b55435e398866aa1ab07a41318026a1a70cec10850d187f61062867c01b0bb14336214806708ad20fe419883ea1970bdc1db50c9873e0ec414a50c783ce188c2ec50c58422430e3388770a18302243cdc79b109a1dca85fc671105542f628790bb90aa20164248804a1731c0c7f550b78bb21c2c34e8572a16b217c3e950b387ce1032858c3c10e2510ee213843aa15f212c3f850ad8abe15c42624005800a02da855c1e103e91c4e3818712a15301ac04f50a781ea040407f8dc09c6b06140bf818b1c6942960dd8994a1470b1c33747118e061c42850c2170cdd427e38183c70e2542663859098a13b109c2f084770875426e3bd879ca1331a642b94039861a178c01c81f6a12f078c0318339041e42561b190938f4a212c3e646bd8d7a1c82848c58b08821312846c5992119423e2bb85a0a11b1c243a5908b87fa1cf2844d0891462074453050898396075c55047238b221c8a211c7070e421c8c34b85f70bb11086211839908411d7600f801901b11d6e005875d0eb5119e03c8466a10f3f8440e501985d64062233c4310a821894233508588061cfa841c5e303e942062008738a0ff1aec37e507d8862121c30d8464a0f70bdc1a75079809e053283bd0690f9d41d6425882aa0e709bc178473f8e121cfa3e8c8330fa141c621781e500a2009a837c4ff0ae541b624187a28f0321343c0506b981a302c2b947ed90361fb2834c84d0f35419e24387a38c3641823b1c7630f4502be0d080aea0cb02b406c506388621182830c43108c5417e31482c8a0af10c482b505d83f6009a82dc4df1ff31da43c947fd9ff21ff282cc63d0cd5415e3148462a0ab079c112505389ee16a23c5c5890f1541461ee81ac828b051409a8026a09f04c40a08026835b163c0d6504d8b161482825c625209310c42335047870e0f441778418a08b10c43148466a07b067481e504383ce18a411248438e8e1d243a08b6a8fd71fac3bdc8430ef541062c7813d0a5140ee0ce903a8ff3217c3fc478390661e0a81fc7070e451fa642687e8900f217c40347698ed21ff2407c8530f65202e411880e8ecf1d9c40547cb901e208c3e5502f833a40ba81ec59320770f4c0d750398fda206c3d04fd58b263f52817c595205d40de1c490358c761bfa39cc7090e7140ce3f4884d105940c60d080d8a05f0f840d7502d8c7a196a80bc2ed202d40ae42e868ea0531f144248854a04f187c33550258b92173c33545bf8b7a16fc33550238cbe1ca4810c69110bb217442f8834a03f1c1432f88518792192c42b868f10731da441c43c98792214280ecfe1109d406e0dc8a108e531c1432f8728a0330f4420c5017870e10627ecc37d1fb140561ab83ab05a1404e06181aea02307a40f583b6a01f1e9442587e6a01b12942b94ffd8e063ff23c4c8530f111dbe3b7840ca0170f5c13082e903f2402425d8296a01307e41eb82948f87214c3e15007886610d42b9500589fa14ca7f4cfe90d253f76325828290a316043258716906f09841eb83b68edf3f9c3ef47658e060f2c325868f106a20dc3b787650ff221447ee500387b204ec7e95001835e06ac1ec814c9fff0dd40cc4ffd8b021c527fdc143033520962fe844c8ce71e64338c84b0f49037e33885c70ce5037606e801701bd1f8e434840d0edb1db43f1472d8e0a1cb23acc759104a16ea7f8cff10e593fe641d88649fef0dd47fac0911fe705940cc4ff190ca1ef641d87bc8f73217c3dc4fef821a009a7f6c4ff0a453fae34787171fd320dc7f3c85310a13f9603480d88f1b217c3c64fe390ce1e5641187949fc3217c42e4fdf90ba21943b78769109e1ff47eec7170aa213827edc37b1fb30f3c20c4fd787ae0a5a7eac19d018e1e2e1ee81ae8ed71dac3c541ad833a04f40d64fd3833a06b27e8c09d03353f3e16e86630d213f3632283b10ae5) (q (ReplayFast.packedGroup 6 0x6aa078c0f101f636a288cc5990e8e16142d651138ac2148a888cebf08d63aea885c5e121fd420e53081bb1461404e3788420a00306e4554475b8c521192069c0d30eb53f7e3818fde9fbb01648854fcd88ea4442701c19d1c05217e0ce900090a31c0c42848538c1645c2426c05922b1212e3868fcc90930f2c7ee484580aa45a241dc33b228d20ce02c912e8b6b018c2da4829885e446215cc0670571208e21491129043019c8a7481b83c2420a35ec7070d7920662c990128e331c0c38c41f383c207ca0f8c1e103e107de0f081f6887f109c21f421383c6084a105c1e30415115e2148456841f078c107420d83c60832397c7050e5d1cae382872a87931c0c1e447158e061c5238bc7030e2d1f5e41187d6902f208c41047ff90461ffa3b0c81b0ec11df640d877c8fef20ec3fb477f90761dfa3e2c8490f891f5642987d48ebf214c3af481190be20423e3c85f0f8d205641988448ef321343bc475790961d5a2ddc8290b75155640a85549027205c2aa4811902215523ebc8190aa91f564098554872f1f5c1cb475f8faa0e5a005c75f00151d5e3ab800a8ec31d8400551878b9e196a8a1c19d22854616310845ea263019c898433188620cc287dc1e521f507d62f381f48e471c1c391501987f64062845c70921151e2e0ce878a822b067c08a46a18e161a82136c1e904d91cde38487368e771c2439d473d8e121cf20d4c19d035106ae0ce81aa836306740d8420383ca080a322c70d0c891c8638387208e3f1c1c38f471d8e0e1c72232c43108c90bfe0f582fe8a1310d428447258e0e1c927fec3cd1ff9457e312915e815707a4055504380f6410a8c1c3ab074a0d3a8c0c4ff0a8542fe2f082118c16078c85f8210853f0c6c1db429985320e7414f517f890a41828bec06f209145ee312906088c310c42958460a2f301bc8bbc62120c141d630390bf22291e9630487a520ea43fa3edc6230cd51ebe3ed87ae8fe315642a147a583c610a43d287f10422115c199852b02e145d62cd9084a2e7101c1b35171811e42fe85f8632a1cb003c06d48038b26439225ec853100512be25e84aea2df079c12850f980f64112088c1110ae5146e28d90f8887b109c21e516d83c608423f9c1e30c161fca055c63f015545ae0718088a23b078c88e51698c1644ba8b3c0f7011145962ef90fea1af18f486b5163a186021a143c53d050d458630d846920c1457e21880790a8211920bec06302f945762c58522a2b7186c231c43100de118a8a3c0590c26451a8acc33b212a023a8abc01f01c145562cc85ac8fa7217c3e98396a2a718e42ec512f83c644ba8a8c0ff0119453e19c9130a29b010404f514b8c76027a8a4c4310c36122c2315147811e1a5489bc6cb226e1eba294c6df06a5149629285590a51451636f8548889b10bc22651438b1e06aa8a0c5690ac6150a893c39d058d1e1642587848b6b16d42d987f386720842047c1e3011d042e085815e8a6f172c2e68026857310a41a191132262449c3f942878a6e15ca055c2b9050e02ac136513f82d20662257c4af0ae544f631e913b8cd644e636785d8a26f1f6c4234827909a209c2dd484190962102869c1e300b2023e30990d2811b0234000808ea26b109c018843c8d9b18f433746c98d9a16dc364513383c6184c1a18210a263078c30a8210a18b078c0c18339218a0232897c2a5041d44b615080e0a2570b0406e5129906218ca884d0952211449e40d87aca24b158c26151238bba18ca890c61f0dc6173c33a511fa15e20aa88ec2a7041d152e31d849c8a9315242b0854aa0af01ec82b511b89fe151a88cc6970bfa1762412c42f1049445e02b815f0006022a88ac3432211444e308852d08ad444687f805b10621dde045835590361dda1a9c35307460d5201cc1e1007144260f19108a21f0044006816aa21b00340b6510b83c6083c861808aa213182c031821088bf10c422f417d83c6042c0be83390422057c3d5878790661e1a198c07508c50cb6198839b0659441e2c191058b2e16a2881c13d0b1e148a880c4f721d52b2e0b98b3907962b120b9c3c107760ef4565416f82e600640b750818db2420287ac10d029143ae2c185a8a1cb007c05e90009fd7215c3dbc83b0f6d380e0d5810d200112fe04a809b013a123c24890e5097e0e6c1cc839d073e380c122822f21ea16bc20a8a2b07c20f6451585890b52165c2cc856105a60bc47f582d121b243aa7f5d0250b7e3fac22086be9fd7409437e861f0dc643bc6d685231fd543fe3048632a1fb09641594e03897e027470190f5a1ea438a87dc601040543e628b8572a1eb0f4c2d850e18cbe3c8627782e50ec9380e24785af0ea612fc1cf90e50922123c04a809b013a438451588b907c20f642218f210406380a790c443145616247908dab0356036428e801f20013c8651585890b52166486c844109821afc2e485cf0cd63c82701c24d073e28ac2c485a90b2e43d486c86fd0982380c1a58172a1eb28ac2c490eb1b55438625f8491091e025404d809d046643846d5839f14561624875c0d9003e110480050e1873a0e6486c82c721c2130479050e18b5e1d1c06f44bf8922123c04a809d097e43d42d7875321d616a48708a2b0b2e43647e98dad0982380a87ac48f097e16bc872809d05a643c451585890b5216643a684411fd706fc7f548b9837e) (ReplayFast.packedGroup 6 0x48863a7842095532aa49108fd524b149a64278fe124cf0fdc9265265881a1f74931cfe1249949862fc844ca4bf1f5c42c5221838a06ec910525d838a0724506502985ea40a292dc65f205543a6362834721d21caa92cca9b037227f2814c6a92051495e0a1852290bb217434552558b121e2c7e98047017604b4013525396b2071c4fe5029878e40a438a52519fc21cb2927c5030229493632f872ca4970ff42cc841d0dd21cea924c387248f02440cc524587fa1d249224fe99fd21c42922c3d124870e2c20e522396e6071c5084aa9a4462aa2800d001038e06f44d65001a0022832920d02f0b2a0a4481f4aa9955228340de9220a47f04ec1954aa98372071c7ea8aa8a47b07e4194520387a20bac901523b89fe1512911d22324731d4c91bc38b246b0bbc21052338b0e47e2733ce67099148c6330902aa45f0e2c2105223a446265c0dc8fd5145948b67ef872ca457216440b85a0a45303540da522787fa48963a4841ea44706dc0df92219faa26b2815d02b0e59487e1fc8373083148760e281c1132d486e38286c505ea3ac290cc3f906e6107290bc62508bd48563fe84dca4271d4c20f505b82ba114482d81b4a05340a418a44e18e5a1ff4270521189fe147a907c1471fa5483680e8714a4171adc39052098fae219a903c8050a1d481635a8720a4070fec20f520188a21b1427e852ea3ff16248cd51fd8d8a1caa8fdc75323ed47e62cb85aaa3ef160c2d550e78ea6439a405c80b10cd47d63128462a3e70dcc8a751f1842a0b1a8f7c589207539b62c490de9af701e48314d7387f20dc420e4d6f9cda35cc03380651add35ce7368d7b00c635ca736c05700b2016c73651ed8bda467a8f5c18d1b5946ae8d8830f235547a602a80eb010d479e0c491990f3602328f2c7710ce220828f1c0ff0111478629591569fdf01c47f751df8c2a083a8eed19f01ee430217fc10f05fd39760398e5ca2af01c48ab8174a3b700bc07b90c12379476616280e0a3af03d404651d585660e5e3de8396a38301648e08088a3a7166439d51d180ea45da8d1c50d2345473e0188fcca39b208419c9094a3970d5441891c98c1618ca8e3c52b08bd471606a898ea3871f4c3d8828283e30c340f851b98c0246e234dc69b05fd47063b987e9087546fe404852ea37b178c8cf51bb8062022a8b5c02b00aa45aa8dcc051089944a61aa9128a32b013c8ca511d8c1e44728dbc07b20d946d63078832a3630c3c8d851b380f21e8a8d0c61b23414696307802b01c646928d8c5eb03ed46be2f6843aa35b128c32251aba0ee0d8a076c60f00b203b48d2c2ad0112430c10751a1890e0cc2872d0e5013d467e01a82752155466601d830d03ed4646031833922d9462e4028554a0eb00f4236907503ed452617b83ff06a1451e2ab8546a25b058c08a50bf87f63f6a83ad069105a43fa822c5610b513b56186803920ee0d9a761c04305313b065058157132d3ade1e88419074a0a6a758c7e50e5d002e3bd800a9d5f01bc8a44ea9867242fa753c13b1d430f64731c5931fa5156e03490d8899b0b0487b44c7898e156c26647e78ce2397c898801f0fcd397e30a80670ce244b41074e5d858a188c82a4e41a33239926dac6af0bb101766da805d23163b1a31fc37108310a2e1db826d851618fc1364e3f85ee0c9a71ec2690bb137c608a80269b6b46946da4db98d123b1a136c0a704d936d602e8db51b7208dc7604db59d8e1a246da805c9b73017403690449b6b01b411790451d5121ae35d851e8fd7185c36645e58bca028c01b8279016e1fac21d47f38a3e0532084c593233503c603187f281a71884824405da28e18ec8a38ec701a6017476386891d5501768a38ec700ba034e6f884d31d8237c404a886a80bb37bc06991471d8e017475080951b710176078805d048a3abc2f0809508d241d475b84d320963ac202ec05d08d20ce485f8eba81e3121473140d39bde451c76380d31cbe091404a8469090a412c72e40d3a28e025404e84691d8e36d407891911d8e3a848cf805f1d8e034c0b883331c7e45b2069c05f1d8e04240868e3f041e017c0f18ec709a63ae471e84270bc200ec31980d3105938fe338882b09a63ae471dc5e10c6503c66da80f11d8e46442608ec709a63b0a6dac245228e025423484851d663b1c4358db51b73135482486211d4d36d602f8ebb0bc2214c2338ed081e33b1c7318245228e025404e8ec7090a03c2435c4d52092188476a47e7866605c2078c0f11b5a38fc0c38eb281e303c40b6886b10de04240868ebb1b7238ec6da8e4100be028c01b87e69b733aec435886f00763a8c6dc8ec900be46828c5c237231546a62ef8632a34f00dc84e51a589a63b1a8d1c5e90879468605187e69d43134c750519f8c161854760518ba31637c28cec1bd039226b44fe919b87a63f4a8a3d1471bdd46662968ed0a32f164c0d547e78fce4272734c5b30875399e2b185a89cc7134c75f4e5f89a6398a72ece671cbe39847348e5d0bc2017c4295147a326451c76384d30366398a8cac51d1049464e0379062a323134c76040af894a02ba8c7cc5d18be15ca80ac3ff20294636035816ca223444476347e78eae1f9a8c5c689045e37b28b4c05f22d14626305820ea2e321847f383c8a29f1d4c210514780d6418c8a38ec69d871a0c76151479d7e134c6f74da98b12))) (q (q (ReplayFast.packedGroup 6 0x6840cf842f004e174c2e683b1074e19bc963d031058d4b16378873aa58715c42af843709954b062b8819f0abe06840f38027085e132a95fc05b0c121784894808891ef067c0d088f711ea009a95ec27717711af62c683db0d794aee10a837504a54ae621a84310a89190638686410ae54a8e0f481e7058d4a0e817804716e507560ea81db1315497e1928b329c3709640688e1aa4bb137c90ec7691019386e16b839187ea386a142c5690ac6151a140c28507220a0252dc1c7141f06f44d544c789f2131a4d6c58f141d0d064d6921d0681283e3a686b5228527f63818a0e86830d044d68a5b037e27f2289c57d0d521c6485d8512a4a716242d5514387c21c82289c4fd0a253cd616c86611e693f8e1fb8fe2935b0d044d69142a49716549414b738b2a2dca8a1d25d24a52dc62fb865b0b9e1afa599c5ff04052b662ca924a84370dd410d824a859f1b5c2cd873a85970b3c1d282ca955304f48a14a0987b24a8a4d6c341155226b450489fd15b21d345b885ae95b3162493f8b5d15b24a7459983c3169a2d6a508c21506a528261a089ad141207142c4927f1421283e92f8716941307141a08aa91382283c5045281827a1482507c4e5038a0b8c9408a0f0e9a2dc2504caa9038a270494e89e307d216242d485af0ac21d34507864b249a21847f3909f0d461aa48818a08a56f192c1719274a56b059c0cc529f8b321d1c201873ca53b1624801524b82762dca921c74d0b5d406e2c385990e8616b2800c3e924c92dce1f08fd296e326b458ac3e1205e12ec3914a9b8cca0aca4d6cb15153607144d64b15837206ec4fe4ae787fa1d2c9564a478b0e4a7a4cbc50702290d064cb8aa9068240041e9901b148e071c5738b7105ca0e1c80b92a5162a2dcc911c3f304b2033470dc6611c3546761c5874f0839291e80d900107a627045078595233a1d3c523519da00228342ca919d0276278c81780b107a6490c3d88fe1070e405c95289d32552488a921c3c3250a274c80bc3fb202d406e800901b141a27042bc864b07961c5c42b87b72486274c55e9284a487406c506857913820f2c3258717109e3f841c5900107a60fec20e874924ce488a80dc38b20020f4c0e38ae70c960f2c55e901b162a0fec20e874915562dca80dc2e50796192c5bac3f304b2033494287b10f724a7255ec0b120790d061a08aad8b0a49fa3b2c74b07aa161c925872086832aa44cb8abd0682406c55683d30b1247bc50882e50ea62c4c2d783fb09ca12ec58b9171019a198c3b28b74952f0fe45894341932e0d041fc9243132e0d0454b8aa9132e2af495989ad24d20f22959c3cb169b192c555c3f7019e13bc9164a97967a2a5c5554b3d87aa1d446b94aab941e06e45554a9787f2490a1a0c3f71552265c55e834113e206e41728a9707a606b42c491ef1fa62d34058811702762cac1e18b3d169e1d448b8864716260fec58282590cc24a2e066928505661ee43d84b3d8786192c2be86a90e2e215442b87c50f6e21249428395160a0c541fd835916790d0632f8340a50f0fec921c3d316270e2c3a9841c95cb0fec553c38b25150d065548997157a0d045728b13154d45c61ea903e96272af439688611fce033c4e983fb162626b41e99016967b0bb420c4b1387f60f2450783d50ea24a1a572c2d324dd2a9e8aa8aa70372282c2cb8ae50ea21cb48b88a0e954f2a9c2cb85850ea616aa553d15516262a9c1e9875315d30fec943434187ee1c145548997157a0b6412c8ae901aa45541598a0b0f761efc3de81b90f2a219455381b50e5e0f4c2c48fd3068204ec3af83c316792ba612c82d907ee165c56880cd15ca1d443968a0f10c2192c1e58fe720561c5c27285750b512b962d585af0b12161c27289ad10a2283a568c3f71c352af64e081b914f60f4c2c492b115d21d4c6b9924315a20fec55e80cd0cc245548fc8ae4a2ab0fdc3629154a5631624957c74b254d4ab61e7837d08394aae12c80d5056549ce9398854a5531984396c3f70e594a9e2cc85aaa54b0ff43a2841ca45b197c91652a3827606a2950c0d51c0d4a7e3a8903ea53709648e152638d3a1422918c2d9246145560ae872f1fc73f8c0da4a2d8e9645524cbca2d0ea6265a535c7d30f6209fa534c3cb0af2299e3258a3b87ee498a4cbc997037e070c5064a2d945a0f4c5549219147606fc0e189c1141a27c41c4858923de47e41f78421083a02c45238a0b05a60bb41d183fd13a6284412c86610d8a1cbc430880f250a0a0442483c303da283c4f186b70651294e1bf841c948f191c325903f141d28ee5168aa91476265e53481c7132d28ee1e9921914a60fbc51d858923f2299c0ae83890842107416982ed07fa265c5238a6b019a0964330929b05654a7633182b2945b28b40df81b7135928b651681b9132d4a6e0da92998f2a1efa94bc58323f14a5610a82c8a5270f24948c84f1fc24a3e1f8924ca51b0e741cc839b042a0b24398834ea5170f4c20e52898bfe17ec392528785da107a942c25905b20a0a941c3e1207d4a063259274a4ff16643a385aaa4fb0f840d6527b8bfe1bf240bc81709d6168293cc5970b5949de3a6920aa4eb0fac92d52638e2e498c4275273900a144a938c22121dd16ee3b085ba8e570fac395463f87f218fa937c38b229d49b61e386a90e2949ae1e89241245d49660fc82f9064d) (ReplayFast.packedGroup 6 0x4b340058445178e134c8188bb0888b249c2b8855f098a2e0c636842f073e0ec40f68295194a249c969819f0342111443c8026888b0e7c1d881ed052a329449392d3088a2702636c00b0ae2159c2af856d1a2631b48c74d13924e2e825c1cca504ea249c0058b83174231b6269903117d53086217839f0abe0eb42b68c6d218d2e862b8819f0abe06849704b8384ea15c40cf855f03424b8462e487b845a31da08cc571033e157c0d08bd1023209d443d411997a22e846898cfd25a6046243dd2e118c9046602d8473005602243b9877909920462005c9270dc232949718d1300161a0469e400b924e15c42af800b09890476357872080171b849718bd10342067c2188b8303ce009c4938ca507620e7c838829518ca078413a804f18422e849698bd100520674222844b23a2301c4e189a310f6015405184c9023a002a971c1a1033e10c45c181e7004e249c05a83b1073e0eb42b685ef25c618f4863822d052a196c85684450eb61b4435786a0a5cb337423c8d0ea5c7249c6878ca50d0234b2970d07109894b7604490c322394b6e0278c1aa5a3306c0c48cc4a2c731ec23c8c72a27701648b1911ca0db346423c8ce89707249c2b8855f17061312636c6af0d421bac3904b83a0da249c3708ca5033e06845e88ba11a26320c5c18ce320e2093a5c1c05901ee00ac23c80890ee61dc43f48671087616cc419820f25b6301a493c6e11a4a23741d8839f074e31b414a913b174e249c5cb822d0592136c96a8b82a587136c5f6513b91ba44ec65292d107620e9c16681a1033e0e7c636829503ca07ec116802725ae2202493c1e5033e0684493525f85924b5289dc39f076231b414a88dd074e4b5411682c8a1bb00ac0188bc298db32945ce80ff11ba02d425a8b9d0c760ec41d390dd18da0b3286ed13b073e0e9c86e513b994a426e84d82dd05b226fa84dc9b905c6274282ec5ed23b931b68d08b93068130a684d80b692cf1bdc37a872091bb02d431e88dd1852259a5dcc02f00562ee2614c5ef0cb6185c1cf8567074e157c33587410e421b9c39d49678dc234924b1c04d24bd237637088dd1a49249e218905c91bb185c05a863d073e0ec414a92dd0ace0e9c49392c30ada185c0d0819f073e0ec414a9071016a17ec0f2863d0abe0eb4378851f0d42176433580150de20ec43a0900911b9249e30b80b50c7a0e7c1d882950bf64b740d0819f20e207942af83ad0ada1bac37786e70a3e1c8489d802711ba0cac636866b03321b5c36c817491bb067c0ce814f0c76258c4b389271852237289dc61703ca005489d52dd8342067c838846922ee476e5ce8b9399ba11bc67b46e1816a1b848ed92dd096a11a48bb8b9325bf11ec66e4b93972e11b45c952dd973a1b8495fc47d1a1d417e1d883a70342038482f8330a57b136c5fc46e18dc2476e652867f1a5944a633f8d028dc302d45ce91db179a4afc37081a1033e41c466e85e103ca18b467b84310c4245dc01390d7257a01346998cc7183a181c0c4912923ad1b8631e85fb03ca159c1d38cf7086218842ec90490cd61b8439d52bfa3b606840cf907119ba2e746528bcd01ee00ac95f51db979a2e7465291db18c14b6e15092d4a5b31a2433f8d18a3b7476c33f805900aa34b463f92c118054b4e08180f717954b4607580f717614b1630f90d6a5871cec33552bd816a17ec0f2863d075a15b45ee849b0c42176486b86f30d41386602790f49a9f353c311861f191d353e6a78627191132b602d845698db067c0ce804d0295319e31e90c698b707940f3824c97bb10bc218849a97ab181c3194bb3833e06842ea8e188a6f067c0d08536958f1b3c96286a091ef2fc426d8cb08bcb136c5f84527993a134465040b5816a3292197c79b010d02d669488f70ae2157c65680b511ee0e7c1d8829b065e09e401481a12586316c0fa879d0ef6132406c8b828993028c07380b6865f2e04022804300822f543428bd1065e1bc45f2432f97662ee45e1839f0abe0eb42b68bdd065e149c56340b5979a319c47b84c9257a31b405a8685023340c460340b580b610a407b82790052028c34285e519c601440278c65184207840fa87990f3a1e843ab877b06aa02d408c80868bcb03dc23785e498db31b43428cfc98db15c42af862120c2120426544c98ae2157c2648c6d0bce467c3d0835518ce23dc01481a120ce4b448ee916b00b601648eccbfd23b231da968c5e7233e1e841aa80f7005233dc02d846f010e33740278c1d1a6e062437b8cc6a59b33dc2398d0e98db15c40cf855f03424b349688c6c98531aa40938c2898db01fc12586f718d94b361168c60a58306848ec52bd8ae2157c2644ac78a1a0c4c5634c5b98b601440228b8698b72e4c0218c5a995b01142654c678cf634b2085c05702f6042a47bd2d311ed2f5663392bd17a923de65692c1073e0ec414d8571033e0e9c2af81a1099610bc01381e705924b5496b88f718ce4b345ea4c6784ea09e463352d7a5ae0aa41528c88a5af15c42b3855f0ada2fb4153906aa5ab06840704cada5820e7c1d8829b0ae2067c1d3855f034232b45df8cb118ae09ec265842f004e079c1648c7111ee0ab40708bf0a5a715c40cf855f03424b4683884caa59f31cc1528bf8a59b2ef45d88bb9054a09dc47b52cb87620e9c85152c9a1860222960d2c10abe15c426552c1a582)) (q (ReplayFast.packedGroup 6 0x2c02980ed00fa01cc0388d290c7a0ae45d888290c3e435c5f24bb1805602243b88671215e3104694863d10462ec48c482a1176634ca5d8c65d1a52353c64790d719250ae667e8bd1190631140158615057202246a1877117622eca5dbc68918e120a65e88bb7177a2f8423a82b880fb03b403e882919f9301e38d907108451c6e2b383a7075a15b4350871b0e7520a65fe8c9d178e34a465d916b0ee219c48b48c7700164174894407d8016014c05a807d08ea301c5e6802b01121dc41aa90af106230c45f888290cfe302a414c07717d22fc432e8689105130c600580771a52134c26d882920ba312a414c0531a52006c411910b105212d466e4829840a353c6948cd91a32348431e882922ca3472603cc0700562f32603cc0308ea002c02980b501121dc43388ca522d231fa419c5e1087501f60058053016a32a45e88c07005630c404487710ce201f4622807719061854419407d980e002c076807f02a2417c03e50718c7a1cc4336505f9a52136c69e905d8c4618f48504d13986233f465dc47d08f633cc25a8cd4986311d469248f791ee32725e5c60f223a083c1568bf081db0e9c0058075076201ec163807900a602d469480ed01fa12d45e58cb1193231c45f88ca9177e11ec8d24bcb979630c4605867f180d30c661887710ce232dc42291b51a7932de641867f19112f2e69484b5174f4b7c69240ed801602d40768ba7257e34925d3c07500f201ec0298bcb17a231146038c83170e2e9a5e5c05300f601e403a868902b7300461f8bcb18f630c401580a3054a056a618c08d22d6344a076c3a7001601d41d8807b058e01e46948c7117e232a45df8c31194200ac23e80ed22d632c43b8863d0c4219c488a8cb70cda1cc465d4ccd98f60a946004c6d98da3332689c17f176d31b626d8bf492cf13444b384db1a31236e0ce81b9038a236a43bc1c710ed30860ce889d11cf06e44734bd9945642944c54bc3833e06842e885d3004d2ee623883409767187c3374bb1854219c41074ba7805645ac051815b82b61dc25d0c2a503060ce48f490c304152e6623d8340972f11bc1a049c1833e06840f3807b004d1d5e2f6803d218242aa2dcc0590111056e0f18671041e082c2dc815b0ead21de0ce8877033a27025c6c1b713652e066508d19223a31ea52dc581079a1c5a3f0c96709a11ede3db87e092cf13544a7c4d31a0513462b885670abe15b4600906b09a22ff2480cbed1912135463d487d82ae310243bc1bb039226ca0fed0d7084507ee0dd89a881fb188436640b5801602d45df80f501ca2e340348bf0816b03fc07c80ef170201a45d8400b81fa002c05a809d073e06741d381fb083228aa0fdc0fd001602d404e819d071228aa07ec00b016a027404d819f033a068407e802710e606dc43640fd801602d404e819d10e206dc43b40b5816a002c1d8839f074e21f414a81fd03f619440f2823f0a6e2ecc2ec80fd0832223a07ec0b5001603f425a839f076221f414a81fb0a6e07f40f28bb30ca21764218823f048632941d3841912ce0b9c4a7487d816a002c07e84b5194a067c1d381a110fa07942fd80430486080c013843114b63f6c480896781f2259a480c94f05c2240252dc3a71fb6223e0ce88770376223a43ec00b194a296c07c887d194a09d4630487d833e06740d08879134621f401381b7012e263252dcca506822e5c96a8bb101de296a5cbc0b5001603f425a83b1074e2e6416682c920be2e5a5ccc0b5001603f425a83b1074e40c48bb82c7172f08dc4b34a5b801632941cf83a725aa2ec452d82a5177a08cc20c909a94b7067c0ce81a11102269443f81b7004e025c4c749c194b6280a4b3cbc317a211b45e347ed99ba34942368cf68fd731ac26d8bea883f1d3c20f44458cfe2f6207ec571001603f42af81e712cd03f681880fc823315c42b3855f0ada2f1c13a918e81fb03f41d88ba10232002c65280b5074e0b1c22289c125ae1fac5c1803504ea2e1c8de879d0f421dec3f68b97234e4b3a5cbc4c917fa011429b917e970f301c1528c82970731541528bea9383329422283a707620b1c07e839f17420a5400589c10b9a23d413a8c5d22fe42b24e0c00b0ae2157c4b3c4c511bb067c0d0842f008a009a222c3a707620b1c07e8119001632945e38bbd176203cc1528431033e0684222887f004d11162b8855f008a131207ec11920621114818857111ba04640058ca50abe13141d383b1058e03f40cf81a1008a14dc01385d310fe19bc96b492787620e9c92f48dd8ae2157c21784c48dc3134c5fc444589a62ec208ccbcb194a03e408c41f188da0d0208cd03118f62f2c0058ca50762067c1cf83a703420b1c60082a5110221fc0138043052a3b1c13a89b880170ec41d381a1124e002c2228cf311ba346408c82c901c2136c6004119924e11145cc800b19e6016c4b38ca525a62f2c3708119033e06840f389c11d8e09d411a8cc503e22e0c013842f19b211bc82e4b8380b62e0c027846f19b107c66628c1b25a20cbc0f84b8384ea02248ee87730bda41a466c81f125b5270665289270dc2002c116811892cf067c0d08bb920e24372222c9270ae2067c2af81a1088a259c9708b8692cf0e7c1d881ed052a111465280b50dc2249c00581190bde259c5cb84d1174d259e31e865b215a30841cf855f12ce092a222c9270016) (ReplayFast.packedGroup 6 0x67c162802703ca2f0c076807d1a52130430d866f02b50b16076807d1a5213042188015138232941d883a700a601e403a87eb058e0ae496b815b04820b1401880890ee61dc43f4867108762e042d9820f17da135464442c5986e31cc6748cbd0c1e431215cc61b0d99056e3f5815b0d0233645c080312591056e6358ce9005e0ae2076c0fd194a005400580b501da014c00e8cf3138201e403a815a81db002c00d801d016a329400a8d2900fa17bc1d883a7092e0b1430d89c100ea0b1c4e992d70c7a19b407685d8858b002c02980b501fa329403e8d29178e07f401580890ee219c41624497a15a002c02980b501fa329403e8d2909062f1c01580890ee219c416286170c3a01cc0388c771876342c86b91331a0d0b160298d03223a31dc03987e081fb03f40158bcd1a5203f411a844f00fe125a11ac4b50976437207ecd29046a12ec162844f194a005407e896700e606840cf81e7004e10bc227807f0a4d03f61d883a70592037422784d10fc203f463d42c5846a3294694807d0bde18f430b871b0cb612ec13782930ec634a426084bb0c2e18f402d866f05421ddc16287eb0eae1b863708cd88fd7040c47b47779a52130425d805b0eee040c63d8bb123be403c8d7477780b602243ab877118e619c48ef476380b63b1c08180890ee219c4269866f17d60a8416291df18a91c6e6948235002a1c6a24bc3410982125a38dc19d0342196406446a1803a433a11ac00b1a5201f411a861d00e201cc00d85ef0c2e007431e85d900b602d40448771215e19c4337866b0542477c61688230d9e323a30ec6170c7a0ec41d390a30016006c2f78617003a18f42ec83ad0ada187435086af045a432432d461d803617bc30b801d227908d665282351a5a136c601423580b602d404487710ce2002c0398d2d223a31fa0fec01b003a17bc31e86170bb219ac076c567074e0eb42b68ac6818b34a40ce81a1019209bc1498c570bda012e21d903921550056652800d00160124023804b005201f407681fd002a031430e82350e36016c63687770fde1d8c3f547efa57a33a23bbc00d0016011c61284db17cd1d8e3b181890eee1e8238dccd5183231745fe8cc10bda03ac8f3461d801a43640054527892e0d02062c00d0016012c5c9401580fa07f430e800d0016005469485ef0c7a031486341fd8a4e03b4006800b00260054694807d0bde07f40068c771912249c961452781da0034005804b00fa34a410280591726149c49392d70e361dc4338911d041e1854681471b805202240758c028a4f00340058013002a17bc0fec63d0c2e1764062c0c50c7a004c00a839f0abe19ac0fe871a81fb016410280eb01121dc4338911d129e2e02076c00d001601f403f80ed040a03f430d804b0a4e337215cc2b90111149e02592e500b200a429387730ee21fa4338911d0876012469485b30bda083c63582a10fdd149e29380888fdf004c00a85ef073e157c31e85d90cda301c062c0c50cb503b603e800d20ce03b4293c1031a1d03b603e800d001601240768c7f0096149c11a8cdd18c2331c2f691e68ec717b48cc41218ec6264409089a68ec7049c091898a8a4f0034005804718390ae63b987e9235d03f6006800b0092067c2b3856d20fa092c1c686ef06ee05ac2a340ed801a458403ecd2900fa03b42608ba681db349403e8d29057203b40188bb081db0ae4076807d1a521d8c07e805300ea12ec65087ef18f503f63b180ed01fa149a3f7cc0101d64b2442240fd9a520ec41d392c701f9149e3b182b900fa149c40d8ca08a4f1fbc96b852700aa2edc0758088976f1dc43389189196d1fbe06585278cfe149a3b1c2b901da01f43b187ef00f640c40748bf08fdf2edc03d80eb0fdd2ede03d92c11036328447bc0eb1801206e25d8d288ec701f407684311382011c15c8d290ec612ec60d476380fa0ae46948bd10ec51fbe81885270cfe2fc23b1c1850119149e2b885670abe15b4818906a85730ae403e804b09ca01fc222c49f06810ae603e82b90ec603b421889c10a4e11123b1cd29033a068408180c90ec640e440d4445888a0222293cd290ee61fa4344881a888b01645db42b980fa34a434482b881db01f403f8d2901da111429380310fde13942608bbc8fdf2ec469445279a5206740d088f70d1212ec0648bbf04de0a4c3f785271d8d2f463b987e9177f20cc5d84bbd89320d0247bcd29001a23dc3f488330d122ec247bc8f70ee6478a47bc1a100b6016402a91d8888b34a464e805b088a0ae404487730fd2206e25d84c11942427464c47639a5209bc149881b18ad149e3b1881a888b34a425d84ef194103b603e8d2901da111465884bb0a4d111669481030cfe12ec68c40ed80fa03b447b91291a52016c04487730fd219fc4198444976312ec2608cd891ef34a4018867f088920a62608cd4888b130467440ed81da23dc039903081db0ec41d382c901da327465884db01ba2fc215cc03109823262076c07d1a5212ec96c407d801601f403982b901da32dc63840ed801601f403982b91a5203b46898829176200ac2228bbe9763002c02980b501121dc433891890cc634b2414c00b00a602d46548bd1190634f401592dc857303b46948d1300fa34a431e800b00e201cc0768053016a0ae44148bc718ee30ec01580890ee219c48c4911505422ecc6834829816a)))) (q (q (q (ReplayFast.packedGroup 6 0x17443354c1d8c4619b260dc2f7069930664278fe110350cd685d871085570cd41554c0798222ebc0718be485570fb419d82ab1d61065e08b819698073d6474e8c01830636825fec63b04a12fe6035817097eb3cb479486771e552fc61e0871497db1aec0a1832c97d707b41944be9842a0d3a22dc16708b615225f3c5590ad2132a5e5c25917952f8619f82ae97ab192c12c827e97a3031c0d44bcf819a2a2a5e6c4ff22052f2e17987d2906f067c17c8836970f162c5c34bc7804603625dbc3ab073a0ec45db4bc387560e741944bbf8dae45d24e0c58b0882270428f4bbd8266009a5dbd0111c7a0eda5d8c6a30e252e9e35085d90046036a5d0c01f02e12e7634e85d89727127c8be8494970f11042614b838cd217625c0c4412081099613291ac958f0f74063829a948f199c8d6476387b21d8a4e0c5690985259e0a18524929f1104292493d8c761c0218cc31905391b4e36986dd0bb1249e1ec8fd292030fbc82d48f787ea48c246dc0591741223e2f690749007003c401456d8b1e15b2076c1bf01d922062ef8bd490fb0f548ce421b8122086a43dc4ff250107560ee81d490ef0f6491f484587be4902414c3d72479208e02f912e90370fc48fe4819807a46ba3f7c06723bd1fae2be926c8fc30f5495247778076468a3b8c06b23d51d8e2c7920e8eb7019441147578ede427a38dc19d10310c6e1e981ac852717ec1494235863608d2370c3d5148d1a6e2ca91428c3b01ec3ad405180a243ea2f2c4eb24b5178e10a90ee8ae31664200873a8adb051c29bc6bb0a45149e1ee925489ab2f3c5e6857289a30ffc8f8449787d6198416e902a8917155c2b086bb24ad10ee1d5839b03f20a5a1d6c6590e450e9e36a9138852701241498202858b13f492e8530857300bc2f18fcc846b043c34d421180b246220fec49122b5056e035810d031a05c208cc63d0207188433540ed836e070c4d940e1801a4182062c441093d02d633586d7242d025619c8210802b01c4070400b802a002c5ce407d870e092a005c5271a52067c0d08095001612ec260807d03ce009c2188237092d01f604a800b21b2025400585271a52135403e8469098203140d0819d019209bc25d83b1033e0e9c16380b501da2e0c43f8881004d03b603e84691a52149c04a800b0976135426081a1033a032413780c5075a012c245843b19c502d60ad804b0205025604a807d994a01f400580b5074e01b41d88069058e0464076806f0ace15b403585451a522e1c0fe823501223b0211acc2d054a2fa20fec7ed096a0b142388cf6823301bc2b3856d00d615144eb809110fa263a076c07d001601bc2b3856d00d6151469481fd01da090c08c40ed80de03b208cc00b00de01a41d3806d07620b1c05a92d7046a274c4eb8451023101f62938d290ace15b425d84d509820ae429b806f00da01a4035854500ba0eb43f6861700f90eb60d0819d019209bc02584d0857334a429384c109aa12ec15c83ad013e125c21889c1071a093224bcd2903420674064826f09aa1fb4062849718ca338c025c5ed00950eb62938d29034206740648651097601bc03680690bc90ae669484bb046e118c15c81fd00d201f215ccd290a4e12ec26a84c1034206742318249046e067c1cf8567074e157c1d6856d013e05dc15c80270ae21bc4375851f0652150c1a7814f02ea06522b8c39f074e106c46d888e85730e7c2b383a70abe0ae42d3841b0ae10ae669484d5033e159c1d383ad0ada1bc43758543069e05d430e90f705420ae438d8c410dc231fa38dc93d09e6221a370c3390686334230ecd290342067406486510bcb4b2c03e457190ee3082293c00d007e002a26ac19d03420a4c06444d18dc2335224bc19d03420324137843b0bc2012c6dc443b8d123362025c03d0095031662b8c99007a0312162cccd19410ae663d8ec71a42331461f8cf31a3a18448794235816a0ec41cf89b904860a5203ec07d0ae2159c2af856d1a32340c269906a80fb0ec41d382c900f9056e66c80f317f1040e76380f317d503f601e85ed215503b664e8cb100d2179200acd2901da00545c984b5259901f606e87e109a2136c679401581da11a4652801500fa34a41d88567074e15b4218861b138203f4005807900ea0b1c15c92d70206117c48085471a5a0e9c1d882c7016a0eb4377834d139e056c26a8c3f067233120adcbe906722fd2081c431002a270463f807d194a03b407e800b00f201d469482350c3611a460180530ace15b408186ef0a8e117a081cc411742331a07ecca51a5203f408180eb0976300403a903081fb03b469484c100fa03f48d092e481fb34a42188015138201f41d883a7058e0ae407684691a52130403e815b236603f20adcd29006208d466c8bf909aa33a207ec431002a270465280ed1a52130440d916320da44ec07e847909aa2fe207ec17f187d03b603e80ed01fa121c1a040fd9a5201f40768235096a03f46528cd51036002c05a805301121dcc3b887e90ce2056c0398c77223a340c31e86170cde0a84734820e82b7159c07e855f0ae215b4694807d01da12d466a881b178e329411a80b50016014c044877320d247b48c787710ce218746818bcb10f503b60ad80fd1a5203b4414807f086e149a0adc2c5206210c400a89c102b6016402a8bec82b70e9c218801513820ec41638ca50342) (ReplayFast.packedGroup 6 0x29542d881ed07fa4ab486282af03722ad2157c8450b620e1c21082ed19aa09640f683fd083a0e6c16983c70e060b3c0dc8bcf155e0fcc15790cf05ea057482e878f03690abe1f986d90b760d440a881b483db21dc1d681ed149607b457a88770d1e0b940df8a7315b22d0c1e1902f01622dcc08b924b0c8e1a6c35183e11ae62d5417a905f202e2c9412c9285019a1ec43da878d0f721f140da82af06720c5243bc1ed10ee292e0e28b6c90ef21dc91b8a4a90ef1a3c0f68b7f15ea0b943258a4b06362ddc2be887715a609645728b2490ef0e2c43b4ad396fe2af4141487786362ddc35186a910ee2d0a525c1ed037e29ca347c1ed08bb06e455b41ed83da0eb40f68a4b2496191c22e83eb0d1e323c635445d986207b4525924b205e1a6c5b98cb10d1e2d1c05d895512b24a0c569812d004e193c2fb8595023a176432f80cf1a86059c22e4cf3880a0eda22ec45d0db61522658cc31149607b481780bb0d1e25544ac928316e62b4c09680272496193c34d85f70b2a088e0b28379023a1b4c2ec822306a530c634781ed149640bc5b98ad3025a1a6c4b1928312aa25641c6905a95a71a3c8714a4b94aa1a3e347923703da1a3c658868f071607b41ea868f1ae633cc56c924b0c8e40bc0588c3108420b4c5698b73025a4a0c34d8b331b6a3c945258931125a416a792cb73025a4a0c56c869b166640bc483890520b536d60f68cf30d361a3c56c902f16e604b49418b331236246482d4a4b8e0a19845254ad395a62c1c596866104b20f0c9454cf383da1a3c65883d5108a33cc6b990cf07e21c1466a866105be292c86286b714a316443904a4b84b20bd41e191d501ca470a422c1b914fd1a3e0f6838907aa1c14210841d05a60f8c1fc83fb149616c4347869b2496211481786471e4a02c46da86b714a136d612c8ce38786082617a91c283db07b410481c516d5082610481ed1faa295264cc5f70d7d08260f681c5041104e62c98139213931060b08ce28413323c1fb820894ab07140dc8aa08fc71f8c40d420995be192c63541ed841207b47ea82b3871616c2104d23503db29541c58a5508420b4c0f68af303720fdc55a83d3083a0fec591866104b2033415987bf0f7a1e5443281b50e5e05443608db483db29540f681b914fe0f4c18d841d15d60fec56092a910c23f9c3f58ea7159107b652a8c9903da0fec956841d07a643120f6c64b0796108416990c907a610741d1820915fe04ec5048877064e02c462081ed2181433e0dc8a989933192c1e5842105a6295417690c90636082458c87eb109e215c7f088390e521b0481b86ff19320d02864c3cb04123352862c1b9152543067f58280a16f21849544cd583722a2a52acf2514aa42dc1b9868f1e4a335452a50bb82ba3332528c1bf14a142de1e585b107a6107421083fb05a608245254a55837e29c2525c1bf14951a3e0df8a548413198432582090f6220d494280fb0d1d33160b3806903312f461ee8bd098db0fc46364271878609c41878303198942b636f816ca14b130429250a387aa3472850c39b21bd427606181aaa0fb0a4417850758fba3f84654507187821c5a837c6d10a0a150a836c625216d417e1f783f716a9417612c83c30ebd1c661e387188bc70ddc2f1505b87c202f43268027208318dc048821f04a140e62ce8572a063037c315500f96660942795cb7325060532793c6370dfd32663168c989d833f9c3898307901e1d7c183827e9d6309641e58703101e1d7c1818bd48b771e3c3c9875f0f7a0bcc2dd82ae9cd30e2420e43ad87be0eb208ec3df023931ce010801b18e538f627784f91e4d36e6010801b01ad2ef61ca82f3177a0aba6dac6ff048e066239fc6d90e7d0d1e1ae83469a9f05941a64d43a2aa2d9269ed14b049534ce2e685d30cd534b61778d2587124882690c66122a934762c692049a33197c3318b249a270bec1a84d0f89de1372685c377069d194e2c8865299bb093466e82528e471ad437d471d8e5a197416846538ca61acc38e464d8b221c8c390864d0ca636d220dc3f906de106a683c61b0bb1340e35a871c99fb3f849544cf38c8e1c8a618cc31160e0fc45924ce98c76094a671c2fb0bc533760218b3284fb0e54181827c99b309644244cd587e2334632582e518d533361f890e8998b1f6442d8712856f0adc8c14cc18d821bfa2f8c5f10d7d32f6020814899770fec175841a872f0bd41cb46b98d72176265bc3db241532c61fd887c99530fac9264ca5877a09fa5c1c6671705126686c807500d212620a5c00d0295328670b8dd501c6364a166c0d9019e37f2039c2cd059201cc86c4c9d84ce02f40574c9989e61a4a647c2e705ca2b7a644c64b0505320e220904c98ff17dc32d4c7b87960b94325884918ef3fac3894c7381b24a8a638c5fb0cb5086610c82ca98db1b143974c6b8cbe13bc8154c658b16110428f4c618b8e196a62ecfe10e59315e2c5906e98ab1adc3a0869a9897141c2b94bbd840a0d32401c76307b206742c98ea70e36200c5de8926988b19846a341478d76163c0a34beb8d462faa141c3cb05063fac38c4147828e3fb2620c6a30e3215f435d8b1890ef21dc1d192ac987f093412a806d20a930ee020814a8b7708141a7420987ea4942103c209040e16ea54dc3f5153530de2c584c298630fb41fa8b54985b05949384c258b96)) (q (ReplayFast.packedGroup 6 0x17ac13b81f30f3219c43f7842105ba0b7c4df439f802a12dc25a8243048e0a6487786ef0dd63ccc20580f908423efc769827b137d02de18791b10f3e1f443d440158dd61b9c8778005096e3f1c6ae87811e0e01646ef802b002a1e9c3d6906906aa369200ac7810dd612dc6ef86e721de35740028f0700b202dc00a83330db244c48b6820b0c1e0a8406f8f9e816f00ac78380591f8e11a48dc8ed3236200ce3d083551cb900563c086eb096e377c01586e70c7243bc6ae80051e0e12d425480591f8e1864225803301ea021c3b987750ef241a43e891b11da608f479987a90602080c137839f099202dc05087350fde208474e8e2b0542005239ac0591a1a2b4c28d8735204a1b8c06f853f05423a3c19c820a8067142c37586e71f8e43bc0198e5a9b4b021c8d880f71b4a3b4a019c05900563efc0198e5d81ea021a019c31100561dcc3ba90690fa246c41b38ed30066369611e8f328f53102c1b347818dd63682095c82309921dec3d44033806609e43bc878102560b9c00480b69b4742548984d5d8dd635748774005896e08dc11682311da63f1c25a80051abb062c6d040059aba00bc8d8879d0f421dec1aa800500b63ccc6ef80f7010d00160178f1d1ba603dc13a8005010d35766c38d5d1b4607d413a80350f3a46ac3bd83330992359c72e867b1b492b4e78e8ef71ba62b4c7cf51439b423e4c2398faaa27b36840c48e5aa25744ac7c9513b80623c1c79988db1d3944e66d08f7708f23eaa897c02b227544b66d0846f1eed44ae7bb846b1f5544a63398820a21701a404f50fb9fda117a879c02b22cd433630a90cca1df1bbc3758f588d5b0c3c13b81f28b6f1ab42db9190a1d31a1c79950e59d963d4c7dd803d236139161878f7286270c4c72250dd8b0a47e2160c3d30581435e20e921907fa1b8a868c5972475433e2b085a6a193162c28f414b8032052a862c46f03063e4c8af8e9ca1830f3c6da841ca14f160c90850a38b06147c2b085aa8eaf0eec171864b0ead42763a88720a113160c7f6508185de0f4431f505f8e9e45c26bfc2e3081915ee507857b0aee26bc8078d7ea0b70854685503586b61032807c74f21451ce620187389e4b186c22f47e58e0a09643f292a89c7b1fac35492729c3f0fdc0da4c418b1e4a022ddc3df0b751ace1f786b2948f0dd462043b184d2291a1cfc3b10016191c1cf829a8f4b019c3d247e780e21f9a4fec3c113f937e61f8921a973b362c23b8d9a95cb2b946fc8e27054e3802572cb9d15ca3b6a705c16922892fb61c28bec85f304bc17c4df780f2119200bc017001a0322322c6290bb109ae135864499631f7c2064ca5994a362c6588d9a9be30b5c57142db85b60b845614db587460e6419447258b2a1c926ccc3cf21a135fe2bc857b136903b62cf80ec9aaf140c0ba4d0388f63daa652cca51eda11bc7c44cb188da363a652c47508f63d7a17cc50705f1323e307909698e717cc22640ed8b6203b40de898a98ab070c4d044c38b26130a5eec1e522dd2f3e1c081431fa12ede0f28bb685f30be48964bb783ce092a5d3cf851f4211d46c941918322063c6f841d58b3e075484489ab039e265221dc43b070220a25d0c5c90a11283e0e381c9141d2e7615482a51e012b961568f2c95a703dc89d4a4b9e163b841538f549287167c87181c30392265243dc3bd078227223d9c01717411ae600c800d029d1ace0ae81b48d631ac435c468fa50a1ecc954458d8b1a340a334c3e70e0a0b8c1dd825925522184434880f20ba1db465283030819199e80e871685fb198c70342af85ea4172110c16504420d4a0f6c1ed0d1e0abc7ea8c8e859b163c43d42c18b1e437a15dcdb9174d095603490e483db0abc0f682bb05820bf42018c7304aa315434d86b30d5e292c39c86670cd22e0c35090e300462564498838d059a03641ad88771285292e15782550d3607b417e82bb05821b9c52590e3013a2f745724a4b89f213bc78f425583da0abc15d82c104aa438c1c690351c7921de1bb821523061342159c07102d909560f682fd055e0aec16086cf0daa438c42282b31c7a0e3449e809d1fa20954753813d0bfe1afa159c40318e61c2431d863909f213bc5c18bb700e60b2411b82b28f6b17ec10142fd857603740678e0885830f4c91342bb83da1a3c17e87b50806438c1c682bb0e720af41608a4b15a618ec12384f909de21dc0748d9895a70e3437f42bb908a438c0f682af0d9e2b946588ea70576033c15781ed05d2164c1c684031c5e2e74569893d013a2f3a569c4f915a52e761c68e330cfa388427c8b9d12790aee2c982e9080644ac15d8d570ac61cf2572c6d508061c245724d57a0060e3409c8d57127a02748074d578272400c1c684f91a86094404890d90e0206ac8ca84c49a87014410185fb098521de27c84ef10ed32c631d84f9186313bc7d54bcf857a09442ff81e517052e7639e8e330ac219dc7188b71096a4a02572c19d07c2404432648779c3e21dc7054ad389de3882525c1c5168d21de19d8df685fb1a3c0f684010db242041bb87b5057a342c0f582fd0dfe18e45c18845838a25623dac68f055e1c7e7ea82f08d1f0abc0f683d307fa39a2157c2af14a90ace8538d5701f235fa157c2af03da0ff41e882b3083919568038b9d0ae516ee32a86b30e3d0abe52a82af03da0ff443e85b0855f) (ReplayFast.packedGroup 6 0x11a43cd81ff01e647d41d783a9069a1c2c2b287090ad61514371861f054503ce3cd804304760c2c0794367941e295450181bb136507560ea9083038206dc55041ff808611a40ff915f061710c43cd823f0476090c386870b03ca1bf42ff85d90c420a8e653820d8cfe34ba105c67f1a3507fe11d804301e61e6a0adc15b08e211dc66b415b99ea11b466d40f381b633ec2388ca70d0a16d206dccfb08da3382030c67f1aa5010e121804300c2036c67f40618086090c5698671047e332c1158c85047632ac0308c47215e1c2403386150fde44c4866911d10460a8419986750a56448469f40db848608ac11d823f008632ac2188ad30ce2332c6428061188e1c342b783b50aca15740f280db1a7e183c153820d01e60cec8368d4481e734fc65585fb0cf634ea06dc46701e50186386870900c6464419c911d0c0a082c3bc8d3e80872b4c338823f04761c343848ca70086036c3058c4300c6464488a820f223a333c66982a11079010e115823b194e1cd441687e900c2181430580430ee50186115823b047e2b4c6538735105e1f44338870b0e12018406d9169041e45b415083330cea056c31285410dc5056e8578671223a45b419987f3041e0a8c15091690ade1c2c1d0856507521574384856b0f66056c371861f1a0a41ac61390cd0832102c0c381ff06ce02741858df916b91ece38687090a56115c3d947f38e161c24667861f0dc614ac2a08457198519d6199823f19922b4c338911d215e023c6078d5101e634248f090cc83ff42bc866852b0fcd036e1158c80808708ac21880430e1a1c2c2ae856b03ca1ea42ec8c750bfe07fc64687770fe63052030c0db08ce19d403047b3907a3412030c22b01b608ec38683b307521c2403090270591018663c806101ba2fba06dc22b01b6320433ac06719f5036e115823b01b603cc33a47118d46191c388467587520ecc16480dc81e708fc21882430e1a1c2c0f2862124f6176206dc0db045608ec11f8ad3194e19c40799169181e0cec5fb40f38d1231f4244834081b70ebc1d4822b047e0d3c11d8ad3194e19c438683b30e12036c16380f30cea45a41538459181919d6386870917de0aa422c8c8a81e708345828bef091231f407989ce81b708ac569867101b6083464040db845608ec653870d0e120a8406d8c91054e354422cc6210ce9036e1158c81045608ec11f8ad3194e0a9c15083af07520d3c035884116a20274218870d0e161c240f280db0f6614ac22c86cb0bb219d434a85ff1a992d46115823b047e329c15383af07520d3c065844f0e122d4495488650ed21a242714ad384762b4c6534c018cfa327c3108cb295a7090c115882b0e6a349a3f9c18d021a1fca41ec61f0ce91ea6386870b03ca10bc30085d88f37090c6934779854219d239ac70d0e16079439a84310ef218042ec86210d0a19fc34487819a8e12d468d477988621c3438581e50ef2176430286211c7619fc67547798bf617fc3bc860b0d0a321a3bcc6852352352239ac73519f60a9467047738c12182c63c47358d0a1a242da45eb8cfe34122dbc6891a3516d669584b51a2114fe6408ca722d2301229eccff19ca11bc5d145178bc2177c67644af89ee46e21edc615104619cc07e439f87aa4272152c5e108da43fa070c3db0b0e49da002c6eb01c2001405bc2371e0d0016002846921de1bac05b8f77218a368205bc6eb000a07f407080b7053308c478341fda25a3e4a05bc6eb0dce43bc00280e1225a44e40fe91a1054a0a646d38d871af200f405b42a5806238ac7e38f071e6647a411687731da641a48d841fd9f063bb46c68f69045a08c48d08ebd1e26384401791e90f3646c2070c6eb0dce43bc00280e1040a11a47bb8fc71f5607f48968da11f2600c4862915f23423a74715833922760a768d5823d1da507f612182471da63ccc01e91b10f3219c40fe915f1f2618543f788230542037471541fda3621e643388e9d10420ce40318f93041646841528e2a81c311a427291392256090c123823722be3c1c7bb8fc71da63ccc74e803d0672018c8d887990ce244741058fc3054a474471540058dd6001407081fd1e0d0a66121822d1af907f611b91b72285038600286eb1f561bac00280e11a6e450c31c8469008a11342c58247048602d487786e71f8e3e4c7698f33061e17ac14c87990f3e19c43e8913110420ccc74e81fd0a463fb42818bf902ee1ea20fec1fd02b50a660f9919f04ee377c2608fbe83fb1bac3738fc704863b4c877830f048e142c0fe853f1d3a060414e41fd8a2e12bc8748fbe81c31bac69b86eb0dce02d47e380e108d2457c74e90ef0c7218640fe8da11da6060c0f291b90a160a741888e5b08be10bc368853d0532176214ec33906c61f3414e86710b69038687786eb08d2457c74e83390c720c3c2f581fd01c21134285829d18020d8a14ec7cf0f9a20f433885b68533128c28d40e18052013c89e91aa816b1bac69c4005885e11a431c86190dd612dc00291a1073e03841d483a10e160ecc3868c13016a17646a981e503ce12d414e8c6f192a0b446a5827b055a23d2070c6eb1a6e11a40028299000a11a430c80e0873f12dc3758dde8533005431c86e70c32113425984a90a3643ea00ac53d242d001625b90ef0dde1b9c3758005002a090c12384b505320e7c6f18dd31b7a371c6f08dbf061e))) (q (q (ReplayFast.packedGroup 6 0x622044cc430eb634d2038c02900c21c343858601085e431c1148227192e19fc667406188ea018401882a5105a1fa4419406180c233b42ff8029044e326c38587090d0a339c33f8ceb184a319a030c4750c1200a4114822700c2326c8d4883106aa45440c58cbe80c300a4114847500b6089c018916510620d541858089031603fc64b40299902115c014808b00e219c4415806108ea025404590ff016b177c69840958de634e2030c0710ce220ac3d387e9011600a411c8061012a02d43d4406180c2025604a8ca70a2e472423d867f0a8102563858707063e17fc35f850b0de633c42f0847b2269018604a8ca70de6018204ac4b5012a03cc2408c9e81e7025424086851a0102561d983a10aba15ac8dc84b70a460a6c04a40b5816a1a2460040b5994633d4310820a80e301640458029047201c423d84750169018603081031a1902d6653911d0a8101c60458029016a01c43798cf1006203ca038c08b016a09041468059005208e404580b5030620c41aa90f3105644748b48211054233ac5fd8bc5014a0a3c88a8c3900e20a8c72f8cd685471c343848458851f33ac3868709107a33ba146c0290472022c05a8183048220c41aa821100620b7c2dc42418a2e47220c1c60b00b2326c01885e101e632d431985e1105a20c43f48355226a1ddc185850b182e05dc026831d029a04340bf8c3481e717843858707063e17fc35f850b087a40cc8e440b5805208e465380590116447405a85b7011608441508ff0816b016488e87a9011600a412080b50c3e34ba05ac68500b244743d480f30c4202d2079c4b51a8d02d63d4821105421c248184095863a0142045c0290482349a014c0291a4e18dc0f285f5005a08f4045870d0e161ea42ec8cfb0aca0ea438483af0ad6338423780b5069e025431d896b127e1b142a18964812b324465c83b3075218ec07982c91aa20a9c48b408b8052010c0f28ba3047a17d431b87a9172a00b4386870b0bb22e3c5c5870d0e12022c04a82a2811710dc0ff402d8e1a1c2c2188d068053115c0148ce108f61784016835510624724640402d9992320402c818b061500a666480430c5a094c0c18457011600a4016810d19020a3414785dd0bbe0ed46a4428f805611d48e48fcd106205dc1aa87a522d601c4602408b805a1474045428d9992115c147818b05190a3e2ee85df17be13046a4428d9992010c31682530306115c640847500b6113c3d486050052214c8e4882b106219c41aa820f011a0a8406884610c3e1334147828d17ae19dc5ed44cda39220bc3e88051060214f2230c62b17c6303c03884cc805b32040c484750f5218143848461005a307a230cfcd1fba177433182a101be0ed46a3408b88ea016c22787a90c0a180431680430e161c1c8dc86bf093a0c040fc8325096e1184640808b0313062460f408b81163f743ba82a10fa214f68b982f088c300ac0168bb48307010c3168253076a10dc2a086771a5503ce3848c24812b0ecc1d4865d054e0b2431d891680533324079823d0086025422b8029190a311c02c861321a6060c3d683550bb63394018808b08d214f4426830108c2153459982031a8216f48e3883a88c300340268c2308c205f22edc23d190a434c3d683550306153402883011099153611e8c8500b20a341748bd30056021c07180dd181100a6079809500520ed42a68677190d15361da845700b2434c3d683550cee31240c1884d060215341858ce68a9b0ed4028828d17ae00ac72e4029812a03cc22b8607076a00a46438c2f191617742ed8633105642bc3ad854c8bb711d42a6c10318f100a61da860700b2023c338882b00523134624912308ea040c61e43b58e1a1c1c1da402980b2023c338882b0f5a0d543038183109a0c042a688530116475c89185db0052080c147828d17ad15360c18059011e1eb41aa830b08ea1502081c70d0e12040a2a0ccfb19c234bc31087a888af010c5cf43b5851e31c2151c66b17510256079823d00860a8c5cf8c81012a189469a430b88f646ea04ac4310e1a1c2c0f287a90bb2176c1858d2700b20254621430b9a4e11ec67042a381e608f41d783a9069a010c15187a903fe35bc22b830b17462e2c7548b948617115c1da830a88af1c2c3848c4718a230f461c87730dc614ac22b911f05490ed619c8183076a20840788cfe876b1c2c38487ab0f5a1e1c1aa9117011614ac01886e319dd0c2e6428c2f18f231d40c185e1239d0a8e6408605008635bc079823d0546187c6a28bad18a2342423a80f103061eb433883551056475c04591a917c600b46aa828d12c630aa151c605008635bc079823d075e0ea41a6862b05460ce461e8c4d061620ac33886630fdd0a8e302916d0ce220ac3d587d10b7a08f4021870d0e0e33ec18582a305420ba432d83b50a822e8c5d4867717490ed63028043076a2e8c8918ba4876b16f430281831fba0ed41b145418086060c23a83630a7a0c0402843b5860200a4101430b970a311c23a91a918a61b9462742a38e120a8c585865f1a5d0a8e3318d2e845711d41a040f38086094c31b81e5075e0ea41a6804304a617d4079870d0e161ea42ec843103fe18ec2b2856b086215341d783a9069a1c2449f896512d61b146698c91067231420ffcb9f19f611bc67040f38e1a1c2c2b287090c321b8c95c85d8808708ac11d823f0086) (ReplayFast.packedGroup 6 0x174469586850d0e34522e8c6f71a7109e613c8bba8b97198c32f8b208b871a8483045b9808201ac0c6809e8b6f0eac1ce83268b6738d46b481791ae116c6008910c8a9b0db48a44541902e219a29ec4f1076b0ed495445178b321cda26dc74f245d10ce1e89016816f1d14845402385da116200ec0b7003a10cc01142bd87ea1f9205bc2bd016d13361e9863e89730ecc25c44c98cce1cb225cc029052d11be3a7921888b30f4c20c443d86ee2842219c1c7038621c2218c3fd0e922a9a011c8a103da228422c8959086223ac219831b12e217442e185d50e9e260481e8ea71faa02c449886bf120e008c32d86a90c9631ec79b8259087911b635b874f0d35118635d896688b322842038844887b0bb448d443584ea069a219c8c5037e22820d8c3e1036110c60dc88a0885f0f1c3b787ea884b14b474d43db87f20d321dad0870b410e7e3368c4481cb03946ad80e91b65039607a80e51ac50c7e18f80f501fe371218fcd8301f23562153c0e501d23562151cd6101ea36c211ccfd50cb5007605b863b003a0d04218842f09ee125210fc3f718d507ce6f080e51c6107861518f148257165c2a240b7803a0d02011c8a105ca241a00ec46f085e0e7c00e83b5046e02dc77280670492008c1218459086204ac895842f0de21bac7b98f75061e023c19d909306c104ae217839f08de00741da82490046091c2058460816f10bc237801d073e0ed412480230486116411b843108d600f477c8067225600143788fa9043e3e9a011cf3f08d63d3a00ec12b073e008c1218ed308de02dc0f9812b003a10bc7bb8fbf03c214f471540b782560e7c05b802283e704ac1cf8023048e3cca095c39f0046092411b8243048e11bc21786f10dd604ac7888f0b1d563b6c7978f31007a019c10f412b80461bac378839f049208dc1218247003a11bc217812b0c2a019c11c82a70f4e41a40f98ebb1e7e3dcc2f386ac83e70e7c0118247046e0924375846f003a090c378812b0c2a07cc03382a70f4e41a42178239063e14f46f7431f84ee03f2153c5d10b96447410782a1054e023c3378a4a854f17442e5866f1f8108e67b78ecb1f7a3d4c7dd803d043f0c7404741f388de00741cf8023048608dc12486f10dd604ac30a842f10461e9c83481f321ca3dba0f9c46f003a0e7c0118243046e092437886eb0256185441187a720d210bc26d821f0bce09dc0f981e11c8a3cfa10fc46f003a0e7c0118243046e09242e586f10dd604ac30a88230f5620542e88eb31d9e3b4419d8ecd0d2a1b1c393866a83c309dc1ed412b884a10bc7728ee11d463bfc7818f0503c217b401e821f061e1a5430887990f3e1d6441f86490d55008e29e842f08621fb42378469025611b470785d10b9610bc011866b09b63dc2095c53d08de388c09584db1f6104ae21784310fda11a42e885cb0cd6008e27c8585054d007625d831f0972191c266839f08d20074219842f086a008c28b8573087a08e46128fb11bba091c12182371e5a3b3409580d91c4d04ae01a827509921df43d090ab01fa16cc0958ee4887b10cc25c84350c8e13341cf831f0a2e15cc234843d09f1145e2e885c30e0e0e841d980291a4e196c1238294887b11bc1cf801d0046159406c8541087a091c28b443d88de370c70080e508791506011801d01b2159423785411b5e03bc21e45418aca11bc07c843c863f191c266846f08d210c4217846d01b610bc27c831f1eed145e26d8e22899b0e7c218842f0fda091c005446f873e10c42378eef046e3e2421784cd1ebd11be218842f1ebe145c75f803d073e11bc7c284771f12091c1248f151e8e102c7c980050de23e447c7833b061e46c483b83608a7b00745e34517886210bc7af839f04863e24266c4771f0a11be234843119f633dc7c9831f09f1118678f846b1e211166218842f22210ed61da8f6b08da3e821dac47108d63db21cfc469076a0e7c27c44578676368a1cfc42f086207fc1cf83b5063e07f221ec43d08a2226a21ec5970b0a401a1dac431085e0ed46c58d8f08d6364a1dac431085e0ed423984791ebd0ed6218842f1ed611bc7c2439f886210bc8ed431f886610d42d185a50ae50c7633991b0857b10c4217863b013a126a153c7090b32401a152cd9f1b1e136c6af42a39e6214b4739429b81c6021a147c18f17f10a361e5864b0af21c5a120c5e7043d08e62cc84f88453161c1cf421f84ee42aa10ec485232508462d4875480c31c3430b806083131c341d983a90e1219ac06f8623058d060e0e3899e82e31c3438482bd183903ce3488c5d1069023667d8b9f08e63442045c47519f502262d880ed171a2672038c94321c626740e08a02808733ec69384710b6900a6014822d0086022467f8227193e01c42f5408983ca00a404585fb0c52089c1168089195632bc38687090cee19ac659408983ca00a404585fb0c521c34384808d011102563428d16811b1a1433f866b1a8d022e386870b08621912030c7090cd5010e0218061005208b45d18227171e1c34384867f0fb62ea2030c061011300a41168d2680e31c3438487da80c300a4113870d0e16182423a8061085e1804863807122460224045867f0f01022e65784b519450226344867d196501c6038802900c21ea4313821f043a089c65384750c1220ac8578cad0a5620c41aa808901fe02340bb8171021a)) (q (ReplayFast.packedGroup 6 0x433c3a686728ceb34cc32f8e588ce7163435a84b50a49199e3338b3d0c7d199e3a6858723f249fc1c686668cdf11441a0466b9c823afa333c5cd0026006c01285d702ea1b8c0ca8723029d18fe31f865983760714439463f91ae06e4445452982d214a2170c2e106b21d342c391f90b5e18fc2c686b5096a428a31fc5870b5e18fc1f0924b0c9b12ec86f463f8c7e004c00d802511a6053c0ca8175167a06ec491464990ce493231fc0250c9222ca170c0250c7e22cc17086499e5606dc46942e18e9a161c00980250d6a26b40a482e08c8b1d34919463f8e9a161c8fc863f0716248c0e288828c7f24a43a685870c7e40fc323924309ca1c1c0f4801b004a07ac66383b70c9219140ba464983d21c1c31f81eb198e0edc3a68587207e191c92184e51cee0574490864587fe100459e890f126e125c491463f87aa248c1f081bb11a518ce27b85ae8c5734cc1684627833a1c1c1f090108c33004c0108e630191185632589328c0f06743034611a15a0d3a307c09d17f9182632588c6869b0e641a6460787f20f4c80840b3816240f445580b3115d0d1e17a83468bff085483d45fb85ee0db419545f5a3f61afa2f5c659158d179e381857d0fa9176e27485d988a2138a2eac12d0a11174616a90b28b87144408b89268b6b1d1c21f45718b2e1d342d5456f80661faa081c1030e75008e1c480228ad70c1c38c453f870a0652293c4510a6113562cc874b07fa1cea262c5231c32147a25cc64720bd095612a8dea88ef16642c3873b02061cf221fc589254d108e8d886950f322104365441f8b32037a1efc1ed11390c2e04c8093004d01662f0805923960c2a023c03108f2470200ec0a5008e00721d9c3df023a16ec81f864f01f9040e30f903f0c7a040a1d4c6d90ae10e9e03a9062853718f431080fc80ab0154015829a86c3165c8c0432787aa107a170d11323ed007600e8fee852f00743584223803a088a13cc01d0c9909de00e8b82849f0074401420d803a0e9a105c01d0a4d07fe00e86d2832300748274145803a05120b8c01d21a9040e00e842281fb00742ec4027803a009a06dc59b0dae1cda034c27b1d99018627e80438afa38f2019ccfd109d00a61a0802900660184019802920ae18b402186770d0a34bc0b88ca680c3415c06d4029806618b4034802900c20942046d1f50a89018601980691a72018404680fd00520ebc1d085b9064e33246408c1f00720c343cc879f0ce21f44081833b0dca34d2081cc8119920ea41d7913119f6457c1a7836306c2075c4ef40fd811a1c342b785650aba1c1c2b58cc91902310c07887a720d200e460f919519c203f41378c7f1a5607d426a834101b606cc03790d9180902360148c6280c300a40308c6280cf0ce4884406180d200cc030862d0aba1c242b58cc91902023430586fd22be33ec033888f19c20114854818d0a46307c93080391a561e64338820f0cee0a8406f8d2e80c301a4019806100de18b48bd86fc80c301a4664808d190233ec6218181239900ce6938061048e00ca046c20d199100ce6938d3900c201a40198231011a1bc45d5408d971600a45c48b910e1a1c2c1d083a9075e1a8c187832900e61bac5d64073803a1b0419d834f1242040a019c02918c6349c0308d3900d208c401980730dd634d43758d31075e0ea41a7802907420ca46648c81061e0cec59540739a4e1bc469c40339a4e34e4034807303fe023425b86f1005e15bc2b2855d0ad633246988cfb09aa46c402d818b006501ce69386390e16186c38685c280c3349c030870b00d21c3400e8bb70205018669380691a7200a41d083af00c21bc419440619a7201a469380610dd601ac1278073194e102c664407387520e8420c8709167615941d7856b0f46150c59a8d350d8a2ca411b8d0a80c31c1c69c8069049e0ea41d084190aca157438483af0ad61bac1a885470eaa16a40c88ca700c22cec5948b350d8a34d2030c0290e1a0ecc1d0870700c201cc2f784bb052a196a039c029076615bc1d083a90aba0a5c26582dd00e627341708ab8832312dc0c884b504162b144dd82e7194d093e37880291992318c106c30f1a61082e014827718b22f0413d8cae820718dc8a940b58372278204ad129236101a603485d11a4d01a6105806902060832034c20b012a01a427286850b6a036a034c20b087e174469c86f30dda02d469a824f0ad615942a1802904f220b441590690ce211dc62f8c79237a45a488a8bc917fe30f401f8069031e027a23bd0af0ce20b4c3ad8c810a7e310c0c787e6849f0b4c014824e887f08cc5cf90570117022c1a0420b994e02541a0820b048a2e7a105c47508f633ec67081031a5e19dc25a8d2a812b34e404a820b194d09e68e486330c0e3242108c4770681082e2b2855d0e0e1c2420b821082b7033c4dc40958ba2056c10580951a2a1a1c69d409584161a2404a4277805209dc13c8c6884ef09dc13a8bd684170b4c0c8870d0e0e17e432d419180520ecc1d08295098212e20adc5d11a4e17541698d390d12056c10541898a1610fa0adccdb00523b1c386870702b62e6c23d818904de31fc68f88190fd220b444086ed1a45062623d802900963b1a0adc19107521c1c7f881890b8a4a8c81691d104de056c02541918ade157426241898bb6062400e803f075e15ac0528191013d176e03481888bab) (ReplayFast.packedGroup 6 0x11a082c16b036221cc08281bd113906c60b581b103a6041444e41d382d6074c0b5862707f621fc1fe88a72552218438287070c0e221c1f18ad911060bd482e866683a7070c436416b82d606c608280fa82d704140b58627038e0fec6dc85d30b9a0ff4336891907be260c066841105be1984703416b820a048e0e388e6820b038405940fb81f607240e3888a81f725540e2889c81af234433088f080fb0dac2ff40738b2a06c2012c1eb03ca01cc1cc802506fe0ca48098104804b01f401280fb00e60fec1fc83fd07c602cc09180d705b223e448283c7255215e490640d780e60fec47a82e510fd01f601280fb00e60fec1fc83fd07c6174c2e680b3071219b462d862d0c76048c06b88f5123224542bc807c8247260c49b82a71215035e62d86611e761bc479c407d89e2192c7f4402580e60fec1fc83fd03ce006c0f28021024624dc4c3890b1292247c012807d070e035c45380cd05ae37b46fa8dfd0672379c186818d1bc9009603983fd07f6247c4858259126e0f0c07d82d907fa0fe44a488cb06ba0554012801b02d60bd41f18c330fa61f0418a81b7022e2dcc478412380e60fec0e9891d09b60fec45881c3024624620e9d0b70e0a074a157c66501aa45520e9c07307f20f8c059831f03a648bc3a78909055e25120e9c1d3055e0af218fc0b3126624b43a783a0857b0c7c48241d39282070c45a40fb80e60fec1fc83fd03a603ec48489871266251448e827587860af207dc27500e60ff407d837b245e070c465437b81f609d4039837b245e0fec0e188b086f74aa407d827506f60e8691781c311650dee0e3870300e60fe4443886100e60f8c17a905d245e0c7e0e188ae81f709d407d81c710f103ee2e985c503a6196c2e680730e6609d41fd83fd01f624dc48786151e6903ee03983fb07f20ff41f180fb054d0af617a82bc854f0f2c3818949123e0bd41468259216903ee2e985c50cb61734039873307f60fe415380fb1e6a2442153d291051909d60e980b300e60fec1fc83fd120a260c4a08919125a25f417a83c70579074e351807307321d3c5284073871201cc1d08418820b0dec62d407383d207ac03983d5076e157c25c800a80e70e2420c83d300e610844678753120a074c43c4073883201cc1e984210c9623b43a981bd12f903ee325894480e7002c80883cf07a601cc1dc83890026008421080c910e6228c52d88590ed6160443c88830ba617140f381eb03ca316c32d86f1020a03ec18786eb1d4a342c7de833b110d041675a8f0d04ea372207dcf371dae0c3421a407d83ce079403e4073801640441e98013004203241e780b3020a0a9c18f8dc501f63c8c03984690712316a234c493098d01ce0f38edd03ca3ab42e980130036175c0f5848f013e0e1c786842118b61bc479b830f0dd601cc7de42a78ba6171432d4105801640441e783d30166004c01080c90ba6171432d810501f2079418f8dbb1bae13e4234848f1b9e0b9402541fd86b60bd466640b3854e1a842e285d7024607f435f86b10c9a22cc46388bd0d5215f41c48bb705a60bb4177886d116222bc12c860901660a0a358c7530026006c1c4893d013d193609182a70d4217142eb81fd0d7e004c012814d0ea60e242108701048e16ce2d98d89030e35aa2d9c18b030a391a1edc37302d50a96152817f030a38da152cd6b02f235d2151ce350b6606046ba41fd8d421d4c15385cd0bae160c94b927f03fa0e2481b83db0dc507f615380250d421d4c94b91fb0ac216bc2c1927f0246004c0fe81490a4212dc25a8d330026006c04f801b004203642e69049004a05b41c4864d05de0a9471a886d0cea0a8a0fec2a70026006c04f86a106821d4c94b85cd209216bc8f784b703f91ab60c5817f1ced1a8635581c10d42222a355c6a1054e21b2350c2a711711a460fe83408ce7033c71945f58b0a399a153c2a7038a19ca153c2a70bea3f5431f45f58246256c49183c70ce623f4325863f0b1249fc555895e854f0e3433981230b9a17142eb875324de48dc15382470e021bfc35f85f506364a5c2cc90d7077219d40dc88ed155623c233ac1b911da192c46742a7871a1d4c0f3801b004a07ac5ee8199033618ec33a91f902ea0fe41a08005069d0a8e15382a28ce7048c2e985cd0b8a19cc4518691071a066c33a927f114e222c3a9926f246e0bb443c865b10fe19b432586611f951a460918673114617142eb888b0ea60e2c93790f1246e0bb412384e510f221fc380864b0bea166447b88a68ceb004c01286748ce7048c33988a28ceb160c2c4814e8ce7101c0f4801b00420fa40dd8673081619d445388830c7e0d6c44386a110c23f9c3f588931faa1a4406c887909a23ac443f46a183ce07ac39492a90d8221fc1ff8d0a8d23079c0f4801b004206b4828839905e20364315468789ce4ada33ac747075210fc469835b11a919ce1f483c1080e18fc2c4927f114e41d420682e30ccf3f5443c46118b0649fa1edc1e7003600940f583f90c220f6a326c1e70026006c0f28d3d18b50f6e0f381eb07b50d1e362834685c30ddc31d86fc82471d342c3812307c2492c32685ae82470b8400980250cce052433981230cea06dc45e4675824e161c0db927f0cea232a091c0250026199c0a4867305c21d342c3801b1156237c09191f911c605b40ab8e368ce71d342c386b50a46))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7144484481885210ac0e2858524fe22a427384808b9b109c21687eb0d5242f2207c40f237d02162138429010a11fa2e2d18b0a21163e022806f013d15d6382842d0856482440d455f8b120f743c5801d1fa51556351850e8a530fac92687fd098d145e20788090a61131e214842b0cbe343a00dc01b0e9a18ca261c65f09de1382240c481195112e693384818cbe4852223c8bb12a249f446c42cd87f62c4a00dc4f70b5e1d4c00d81c1037e2232054c58520a5006e261801b12f2165c25c80a912ba0b342d58589114a06e447742cd885a10ac3a585cc8153131c00dc5290986006c05482cd088e4a74240858f12d912062c48703084e10b4215857d0aaa2014288850f022e1aa47e9892b07ba441493f88fb09ca4adc49c4447885a10ac47085e710c232a447987470c650b3622388d911c2239487882bd09ca0b32223c58909ee44142d7875312a50b36216842b0bce21843fd92670aea2582054c0a909ee157a054c42d085602a447290511206192c28b89fc8153165c87580a909020b340e28874815313fc2cb8583084e10a467d923b19ee3d7c0b381630ae6111c01380ad0152384c6e890eb0b8a363c55480e310e9006e26181bb0bfe006a303c65d177d17fe27b85d78b0a441200dc01b12a5174e19c8eee8b1f162427b91048aeb10a421584dd09be1974067908d0cbe22a22afc5830e0610b4215855f063628b488388e512f616042c7455fa20e254a294c4c3118214a43a988bb038a21ba294d1f90b1222b40dc886e898714a44648703085a10a4215855f0a62057445b836b119a163c4668427085216042be88ad117e13dc88084410cbe158c7af8f710232130a2afc703085a10ac40487670faa218c2ba927f24ce2332294c427085a10a421585290abe174c29888090faa1c1467c8cdf1312120488c45d38abe10b4215815d128e0dac2e6c9890e0a163e1fb87d70c91157e216842908561c0c2aa87670a6205440ae858f0b5e17140cc838b0abd171621384290912123c7af458f8ea6157c04e81988abf0de444481c5127514a62ba927f0856145c45289890cbe033c27783f709c1145e2c0857d0a2e0714294801b12a114a627b9101088243c42b08c4111b1145e43a8895027a44042b08c82898f071445244b98aea414a249c1c1097a109c216840f0e0625cc4ae8511036e045c8ff88ee841710041054477a40e1552234c42d0852055c29844358d4608a220ac4e50b5d104e1e790ca856f08541bb83ff10ee0adc16844118952044483c440f885610b43ea43df93de071c5a343b39b6a306a185c2e909a10aee1de8d7e816f0ff41ea8591016d0a9e7c6852d1d310a6e3a38516852f494441a4145a49a13bc81040138026051213cc01307bd02de00980b6803b004c00e427780260c2a127c0130535083600983b28417004c153402d802600b20ffc0130ca907ce009829683d3004c13c41e7802609da0f2c013049d074e009820c8363004c0ff419180262372091c013032103f6009820a81f7004c07e40278026009a059c0632265004e09180b3002606c2059c12300263f5423480b301f506c645c888b038221b2012c5892209004e0098fd50049048e31f83890c7e004c2108753024611dc44e416b8c9613ac2bc90b8820b035406cc2591535035e32590b8804315e491587ea8027004c08281e50042071c4be40218026079408281bf0372231c0e988ec803713dc8784013802618fc0f2801301f602cc94e88b88027041400d83d107a610540f282ed0b8a174c32d8013004203242e685d7057619d40f9401b81ae05ac08285c50ba60bac32d81e50036008420781b101b2079c0f4862a881f067433a8d2881af05ac0f285d30b9a17142eb82bb081e03340e3841101ae1d2c60881b081af174c2e6866d019a06e42099011033a035c60544138cc63032208c0cd0bae17142e985cd057630840d890110cda260c3308c0c881f103c0e38918881f1d4c20e81c7086a07b20b5c5d70b8a174c2e683fb05760ff40b5841103ca0414177865b081e247c95988f4881f03347198e310cc2192c485439f819a07ae3308e3283cb07940f5888b081e104c1cf443586fe02ca0f5c1e506b2041416983e911460f04203840d0fbe3f9c0f588a31faa21e4325828d20e222742be88930ec602ca0f2c1e5086a07aa0f2c1e5082a10441cfc1051146174c2e685c505da0bbc43f865b10f2192c69481b120220e7c45341e5820a228c38185d30b9a17140f385d703ca0f3c20e816b07f20ff41fd8887114e0aec43f86611e1238cc7ae82ab07960bbc43c41e5820a228c38185d30b8a079444183c705da0bbc43f865b10f2096432580b3113a0a347ad8ed9109e0c0c1f987d288ef06f4439446987b204ec30c8a08886b222c07d81c10d564a7443641458b1e05147f643df8e9e0f5413c43a980f645da002c6fb000a1c021d0c4f7186d0e4e1f0872480470fec01142cf85b20b3a1c7c3790a510dee1e88cba86d71d1c1d442658ca20992194c48922f10c1e1e183068447006c111427184f609c2155c2ad0555081e0f18206863f0e4c5de431585b23ac213ec38f04f90b3e1e58bd48207071c52a40b78e8a040c05b42bd87fa1d2416742a78e8611da0f5c6591115074e94e80b2836307a40f5870907fa0eda0b5c5d30b9a0ff486d4035806a30a485540478bda) (ReplayFast.packedGroup 6 0x271214bca1d0972073c263929d13ce111c500864b0cd2275c50e864b088e28041f584b90cbe4adc14b84e70d1a282c316809d2575143e2238a0107d6131c7ea84ed89720e3427644f59fea03f2276ca1d0972073c263929d13ce111c50089c505c6192c3ab842f1e1a1a8c5098aa9027a4292263c447140206ec4d844b9888e28040e0899a89270fac0ee44778c961a3a223d0e7039f286c23b844707fa073c4d883d32449073e2238a1b039e266c3a4922e888f286c223847689031aa43ab447f8fd6213c7f0872b0d8210f2223c44713ae286c01181bd1361111e50d844708ef07245004447943e286c0de89b1255221847f38447143a0a347ea89c4888f286c3a7922f088d11a61fc836f08b1111e0e1899a885b0dac4fa442b84c20ba42f54135826a320a214c2eb217d109e3a99218816f160409c89b0803702dc0de801a882b1b6c36880fa803702dc00d81b9113d103e33183f325550b160b280c2849f1d240f641dda0ea0aea06dc74101b618841f0874103d1076e0b3902f018702f4061802683b30e347e8419784b22b4205bc47f032e02dc0e1840f0392071c4468447021102de12780b7032e11fc0ec81db0e0a2dcc08b81c30902403c45f41db849e065c0e188c883b3093c0cb81d903ba076c43741d9849e22ec0cb81d91119093e12780b7032e11fc162813d022e1c1423442c596e604244ae424f8392065e05b801b032e255c294889e832f006c23f889f0036065c21a897e832f006c0cb88c306363a9c20a40b788fe0b1400d80b7049e109c214842b12ee0af44ab442b8856254c21881c3118110ae15e85790e0610b42158811109e0a347ea88fe885325e415e895c884f006c0e281c9113d093e162847f016e2624454824f0036261421381c912c1109e18d88cd003607644c2424f8b26006c4c28579084e10b44ba84290d5224e41278855100a170a214c975003626142bc8427085a143c4028855049f006c4c2828d1faa243205bc0b70e82093c25c40b787c2006c213842d0d36347435180b7130a25d42bb850f097a207c23b88a8849f006c4c281dd115102de00d80b708521a6c925824f098240ba05bc3e11a3a006c27684930aee25dc05b895689270f8468e84ed0d361a8c00d8427085a143c40087f9098e036c15e865d0926255a263c01b098e25da276c96d12a202de2cd80b6898f071c44c44b98e9e1d044b04429839225da127c6af0bee109c21480db049e3d7a249c429085613ac26e42c5858a11fe00d88e9038e21d223bc4ed0b41111e09d813d08fd105600d896f088e24ba162c2c5082a11dc249831b038e0724446449388ee124c0e388a489273a9c0e3847f912a111c44244778036227c4bf847712de111c753892e88ef006c18d81c512ad111e3818427085a10ac2be86a908ed105616284150636111c23f870516e6045c234c4690903109c216842b0aee171223fc31b16e6045c2238427085a10a423485770a2220044038531038e0574454888906e21f82234c1c71129111e00d889f086b1d3c0f644158036105444f8957086a14a44c244358036227c3a081ec882b0b140bb81c9111a111c2bb841512c213d42d0881d0ff2131a20ac577084e10b427a85a1103e1d0425e85550d350b16162801b1186103e0e3886e858b070c0cbc01b037e227a042c75503d9006e2078197097211a420a80850c22006c214842b086a25a447983d31152033c48082c51296055c6b988cc886b105423f8084832f065c207c627010a12e44bd876512f2423432e84150c2210b4214842b0bce1fec26e41978972103c21a819702ae23320cbc0850972103c21a815d12960fe40a886110afe11a41b88d73167a0e6c4c4819706a110d6308857f010a109c21684290a62145c4048703097a262421a850e881f18442bf80850a16109c21684290eca1354360852f081e202438184bd092623242888ae7024e24d223fd08d0c9a1352234c7530109105604287530829065e38186c1081d021624080851176153423f862712a62ab44b087050c22006c4a68427085a10a421585af0aea1f5432c84690fea065a2bac611090215fc2be88d9162a25722a6c4810036139c4a6447f89022ab44b0862712a61c1404288bb0c2210b4215874d12ba15f42f385cd0cb2103c2ba8861124a0544360893b25521534489419782a20574400847f1276144403f8379032d193632e86c10cd911a6216842b0e0a2042042c48100362534234880d0fee223432a808488d3189c240846912a5184632684810972258430889508c9b12e432686670cea23cc87884e5085a10a4215900f13121c0c2c088130ed2137c06788a88ceb16648fd466d885a10a421584dd243a14ba207c42d0852103a333c4b912ea1d2c2cc85850b55193625c864d0cce4ac44ba46678ea60c6c00d843f0b5e23344b484e508d220343fb80851151193625c8627256225ea25cc4b90902006c326894c89731d4c2d784e5085210ac25c46598e0a145a32ac481003613a44a6464d885210ac27384b88c931d4c929463f89ba18ae27383408c4f165c2c285ab0902189c3a9888c8c4f165c2c285ab0b521394240842908561d4c06784df0ed22194933874712c1145e21684290a2d186680d8743162918562cb911a8247048c013844b0a41182601485728bff487429a43ad8e9a0eb2240c01b0902)) (q (ReplayFast.packedGroup 6 0xd1a2e8c3bd0ba105ae16c816a894f0b7c1728aba84d737c458840738de63372026c4a704d50126101804d009201ca23dc6ed0a91016623d80588d3b1bb42a3468f81aa277207bcda11e6603dc6ef4313861e0c4a346c557224919d62ac85570a8919ce02280410a41194e3298f2e8cdb46cc2a1466997ce150a333c4f91b5519661c48f2681d73ccc6d080eb1c55195e7298d9302f63a422f8d0990be1195627f854300f2446a0f9c6db03e5194e721850d1e2117160cf8c4a8243171405f8026823f04844d78999023e2792328c3dd1fa50e3e7059057071d19361ad89f28c4f27fc50287eb13c118462ac914686330eac18c460d8cae194407d45c58b8a009a2f5c5790aee285a2f2c26105d20a522e6c6e50dda0caa20ac5050a8d07ce27f81f3082a112486445c582e202ba060c1670b8902ee05d80c0874b167c7ea8367057a167c7ea8367011210cc0de8fd5038e0e944da859f01120d9c3a79236874b167c7ea83670112071c0de85cd134e0df44d289b70af64aa44308fe705de3f6c0fc83a51b6a1c447eb45cd837a071c7ea89a5136e15ec2cf808906ce0f1c95488611fce1c5438b87eb0d46191c4d7838b0b1613fc291814102620bbc75b80bf004e059c924402189d6008222dc02708b61bb42cd45cb80de15222e2c163004d170e0e1898e8b83058c09681948b431d3c935459b804e09dc95a40db8dae036c2a44575838e07b22afc38b16e604b42ca903b04f24104061454d81fe1d3c270452981fe13842ca905f207612ec3a78c31003912c625890388a1f0064006814c89c300742a680ff020a143a23fc65f09c10b360748d84842f0bc470340c18182009a0f4c3e10e821a6c32981e90d5e079c36a8738840f1b3c0f341358a0604d20e7c66321f9068e34e81130a1103fe00e820701fe068c1728af08347166c07fc20705a6073c00e81a301fe49bc10b424f87fe4a5210bc2e5059903fe0d1820705a6073c937824f0346081c0e7801d05ce0e3416981b901de03fc54f929d20a203f459a8b5f042e024435482530332157c6b386f11ac9093e00e824f040d068e0d18207003a11fc1728aee88ff068c00e81cf08fe081c16f8433163911fe103801d05ce11fa166c2e715b9093e16f82e71619081e127801d0aea093c29485a115e2073c00e820725620f4c5be9223059a2c7a2d0c24f0b3700747ea857583722ac2103c24f040e2d9a294c24f03462de2276c5c1230d0dee2c285a309ee1822183c06b02e9093e276824f039e14a400e83070b0a0fec1c58753162649fc1bd8aa707722acc5a68a7c8aab15cc34f8508860f093c2948585003a1d4c93f83068a53073c1278555003a081c5b48529253a3f5459a8add078e2d322aac01d0b6a15360e2852983722a7a276c1b90039093e0e7801d0a1e101c27681a30a522abc277824f16f6197c1c5885120322bba294c1a30a1e101c27681cf003a10c45bd838b20324acc57745178cbe05aa287c01d038a11fa276c01d08fe068c27681b9155d13d67f5884889db2c740e7801d1faa2bbc12c80cd08620e445bd44c7818640f225cd01d0fd511fe00e81c716c9111e323842d8afa41c20e7c1cf040f071400e401b8036081a0efc01b0ec1073e14181cf14be0074011842c839f0a0c0e78a5f149200740ef842d837228ba0efd2b1019a29bc16f866115a209640ef430781ba037c2e5867285d715f43548718852f12543128b92850706fc00e425b8cc6034479041ef9fce1c0c18390b082d70f2c0b541df9faa28f20e7c1a3003a06fc53641a3838e007205bc3fd0e92294a00ec01d016e28040e48a1b037626c4082c74d162a16ba05bc1cf05de271400e83d5052e073c169874f071621f490c87e107c60fec4fa8a1f13ae02dc3828259143606f44d88ad9205e492c4f380b10c8e338a05bc01d052e0e2c3f08a1f0e0a21f41fd89d707de073c16980e113ce0bd482e87bb0209007650e801d143e02dc50081c90376286c2da89b0816f287400e8a1f052e10c44d881bd155a286a00ec297039e0b4c1fb842d034628040e48a1b253a279c00e905101fa284c217835906b63fd44fa401d852e10b40d18a010392286c94e89e707820fdc0e782d3003a27d41ad9264803b271414b842d034628040e782f10c960ffc1ba8a47042a00741cd85e3069e05440b286c10e5221844338fe70f2a41c470f80b701963274013401d852e10b40d18a010392286c94e89e707fe192c2c481cf05a606b47368fd3142602c42be86a90fd611fc141884f003a095c7f0871c834710b414b81cf0636284c25c8a1b253a279c3f5884f1fc2068c4e282eb088d068e00d8297085a0c6c50984b914364a744f387eb109e3f8439687290c1a21543e2885b0d520f1c8ff8117034605dc20381df0f2e0f4c1fb8703112e2a5c4fa82f50d861f6418b825b03de209a25cc42d1faa27141fb81cf05a6192c2f24447a552275a216c9b1037628040e782ef136206ec50081bd143643c427281cf05a6407c4e241978cca065a14bc99b038228040db89b107a6070c50d8753243227d40b781550ea63a720e7c297088e28040dd89b1205e073c3a6924b097616ba14bc4471402073c25c84c7253a279c14b8a1f09da0d6c21644ed898e3f542238a0107d213b214bc4b9039e131c94e89e7088e2804287835908160d6c4fa829709ea) (ReplayFast.packedGroup 6 0x198c5474021837a071c10d82250e9248bc10d80210636403c3be82ed13490896010821b201e0c6c3bc420984ee3fcc01341d98b7e080a024cca5068100860108049038e270a024c209004201240e3821b086207641128059139108960e389ca8413157c02441d98a2e071c4dd40498042012202cd2690fd501260e381bd134500860e380590042086c024851713ca285c2f5843114320f0c53340598436012421883d30042145c387874f205e21f426d846f249602c41f183fb05a6191c0e389e514321e944f983c30e0a09641044049838e00840de89ae804308940108049038e016410d838b04f2018408b81d880b30f2c10d84310aee145c53389ec809308940108049038e086c1c5805904f300742e0827880b3086c218838b00b202740ec8199025a0b1481e4279827240f405e859a844b071c024821b0a2e1fd41128749037a26d4354864b0ff1089628b80490fea0f0c2bb8279037a192c51d89b68093008410d851700921d3c1c583d510fa11bc1fd809d206e18ec7e8877304a21ae411240498e9e0e2c1ea8049205e2a9c925846f07f613043f944f197960d4202cca250eee27e2010c0590abe071c28b834109e215dc010821b0862289429e802313b513c60e384f113d5157e10d85170092157a13cc1c7037a26d202cc05904f10f7e06785da84f3071c0de83df136901663fb821b09b6086c3a783d50b221c8413c838b1eb205dc28b80590cb218dc76986251f6e0c347c98e5b232a07c47bb47fb9dca3db40788e7e8ff33f1c5b88fbe80b30144113823b047a3ddc7838da100b23eda3fbc5170feb071c0de89a68d5f0e2c0cc4521a02e2a0a1efc4f106810e5e1f2903486eb0dd4357430388061b645f4421b843607240e389be851b12dc290421b8392071c275821b140a15e4915828c843707240e3851713c20f0c507859f16e640bc024812d01861fd425382f101ba274410d83f304b203541ef830317e60e5a3fac1c724fa27fc275908f103a3f8493381e9140d0d1e0b08346899f133c408458b8342162a0cfc2d9081d04460a7819f0221162e2c58573094a048a0cbc2e5032d1fce04e863b04a2410c24d47ed8282112c29247e787760d6c39c47a98386071c4cc46b78d6e2b8a04cc13f0132066a06bc3cb01ad145e3d480b70a2d1eee11391828a2f1ea43f381c3038e0c041bf87ed0f7636644cf8c55131a0b4c28b47ed9d4e1f9c0de81c70ef326dc93487788fcf1b0c3d447e582ba26a23f1c4d90a610eae17b8c2d02360c8e0d083aa853f0c8c14f47df87ee0fbc52c42b38eba0aca3edc4731f111f5e748852d1f091f565fa87cb8f9619ec33f8fae8f973ee43428fb08f83099c05747bb8b86250c0e380b7038603b462a846d133e03b495488611fce0a347ea898c8f6f033c8e247b38c96132229ec53d068113d612c82d909ea0a3215ad2a910c2219443387bd0f2a0ad23d4c9431d4e283a38ec64b07961c722e1c5c3038e27322e1c7a90b851dde40d86c502ba1dda3d4cea70f411e964ed900f13a913c62bc828d09e248aa3d0c1bd038e26923cdc0cf13a11e5e40d89ce839f0b640e74781873a46b20b5ca2702d628ca3bec9b502d6268a3bcc9b5051a268a148cb8705224242281c3830df9098e13180ae826f140c09b915c8eef202c802427f87860fcc13f477587e648a23b9c19b12c61c02091c58b024515ae331856a8edf1b342de902c8ad7192c12c90fd0ad61eea3adc75b078e1c0c760476b88021b641bc876182c2344a289c3c70a251d6e3dd83028ad70f1c3818fe70ad50c162be8a3a860703540e7427f84b2192c381827f060609c439e427f8e0629ac1828c7704fd1d66008800d02e91d2e5ce8d928e8b01e40b646d38c3e03ea235c00d02910cfe2358340856b0fdc38282590cca03543af833f05690a2e11a828a869b0e6c1a6434785f604c49274159868e1b140ac86d28e8703548ea473f86f244fa39ec2d925351b0e2c886c284d309a481345d989ce17621abc0d50cc61acc94c90fc85870edc16183568ba30ef42e8404987c21654944804883df0f041ad81ef19611cee38284fd241231b239cc3eb0fc51a9e17a835b21751a9633082dd1e750c467fc86b284bf100439f411b825e04fc013401b879a1c0c17a811b0d4a0c44353875f068a097c00d47378cc20b7c07947358b2e1922399c0cf0d651cae32f80cf22a91c964cf81b914651c8e1e684c887230f341e58a268403080401341d1944e07444c642d584b20b541c846a184b20b5435045d18ba24a1238ec66109911c660e2899e8d43199435045d18f6e174219fc33f1c3d1c4632386e08e13160c29146d58daa117a36bc2e305ce263236ac3a70c42415c16545b78b6e2914173898e8b6f0b7416f899485130a242db43cf879e4862369c7cb20091aae35d8700894f129c84d43ab84ce1aaa195c3ab073a0caa13ec27d20b91b3e1ea846e8d8f4a0c6e08b728d871d3c65b46b7a51e2b3a358ca6914711abe10a82508d570ffc865416b8cc605aa350c0d515a1170e0e385c28d3f071c4c6468f8cbe198c52745bb819e1a3a253c2e7094d0c661eb83188b1f0f5c92c40d985b203620edc16303b5104e1fc8412874311041d0434787e20d1a05bc3cf016d1216242858e86170984185407d87fe01f2111c5bb044509c6381827085571c14155434782b2))) (q (q (ReplayFast.packedGroup 6 0x5940cc806d06a61b741068227838a2ce2106c74d0419082e0f5816b0b6a4a7402581c5167507ae0b5929d009604144f541cf855e277a0b5c04b02d63a9c13b4197a00615741c2813b07b2067417b8e3f08d2104c2e687ba82d7012c0b5819708623a9c01089e9165a2d0c0668d20838f306438a416b80960de40cb83d30d9e10c490c83f9099a05ac09d82f71c7e17341138d0a82d7008418d8b43167e2d042be871d02d5065e0258ea70042036606c8b3682d73f5456440d9804207144f440598fd62852025c04b038a012c203805902d6414425385b501b227743f38061139d05ae01080d904fa012a06cc05901b2012c0b59051080e129c0e285b507d201840e386a1039d018609e8da906f201820b5c1c500420b748288aa9138e02c413f864b0ba1016602581c501b205ac0cb89dd00b227520cbc19702d6012c0f58a191faa1a844e141eb81b21fac4278fe100960fa420381eb094e10bc954827f139507ae27e858907ba3f4c08b8042832f00840b580d9142a27642b78a2282d7008402580d90b6a28544ec80210b6a0fa41e387030fd6213c3c6838d01aa1dd4359815113ee3f5420086d909e2271a076cff5018501861a382c50329012e025816b01da01840cb41c98f1e1e442f3876709ae14d2030d23923fe045c958831b01b20f1c0e48061169a2afa0e4cb1b1586192c2894197809603b42da82751621012e0b580ed01b203340cb83d3063647bc8ff92b10162045c93786490ea60b4c20f8d7301ba3f541f981eb00962bb41ab8b5280971aa42be81c915ae198c35983110f1e0bd425e87c3078e13f4354857d0a2a012c18b41c984b232220cbc16b01da16d47ea82f1094e03340e4416b81da03640b589d107a60c6c95889d513ba1fac3a9884f1ae63f843cb416b81da03641e383f302d60f4c8f792b1016249bc3a982d31ae63f540e38477039d05ae076827502d503b601080d901da2c3c18d843107162c6459287eb109e3f8440d8729160e1b041fc87611fee131a076c02101da03640cb831b20a2082a0cbc02101da033406c83c71faa0bf4218838b032e1fac427878d1fc21acc17f92a916a90bfe1fc84cd05a60bfa0cbc021032e2dda17fc02107e61c0c427885b0f1a3f843dc81b502a20c7c3ec825925522bd217ec0210417096c56f40ed804203641e38a0313b20c6c2188a1514461aa42be920d25510366076820b01b207144ed40d981b2071407640d981da082c17e82dd0b6a2894330872d0fce21944fc87bd06f23fd407e89c908de036217ec02105170714510420b81da082c082802104fb07144ec4223892e1a94272841f0b59082e076827d07c239b420381c504161d34925907d24a6107c352420b96e60f847368707080e0674105874d0d36492c2da828a84170f8473680b10776082c16e874d2496191c11189cb250a1ec43dc840e8447492c2ca80fd0c9e088a13ec0ed05fa008438283e70776071416e92a90fce2184434902f16e627dc3b680b1025a42cc13e89c71fee02ea17ec0ed0042071416e8a23080e40bc3a0924b20fa037406a8e08839f0abc4de40ed85fa0f4c076839704d6073c17f89da839f03b417e839704d63f541e983a51ae60374332872701be0fd4237915513f22b5432181cf09ee1efc5a787ff0bb10e9617e8753072f008417e8fd501da0e5c5108b231c362bca1cbc593233604b481e831b0e4e14ac3a78707033a1a6c92584b10d32142217fc7531ae61cac58441978042065c57542fd84ea03b213ec80f04f909d67ea84a705e206f639380dd01be197c70380cf0e4e037c4e8865f2541060e17f8cf281db060c1e98fd5086206f40768af7164e0fcc16b82751ae60d5c5ab427580421d4c5bf41bd837a09ae3a88b1521e1071e4e589dd06ae27ea0c1c0210306071c7ea8a0704d62c4406682f10393037406f82fc838f008430c8843038700840f68a02837b008421a8a2283072dac2da8b6e82d716d450340ed804228949588a20804307240de802101da060c01181c300423f540b586b104e9060e0108275038e070c387853d1faa060a0e3cfd5004205ac13a85790386291438e8a3882d705ac0e18a64804309d41cb8577004210cc0e387a109d605ac4db857907690e5e2cf857706db040c4d54275838e0e5c13a89b5072e09d41b6857b0d9e26a42a0928e86db0e5c4d5827584ea15dc0e1899e84eb163c1b68591003a0e9436780230a2e070c27a8991131e09d44c9459186da1b3c0e189930eee403c3d44397838e05ac51289b7140e31541b6c5a100410c4e1898ec686471ebc8b6420187ae0db4191839705ee38fc616820082d716440b58a0e88df033c237459182d6163e2bb89428b170e740574411819e10422bbcfd50041157e17382e3138505ae0b587492406008401180ec89eb008434f436f85da0dbc946921e82d705ac1c487e082d7070c0b58fd501da49140b541838042060c0e3898d157a13d229ec1c7131d05ae3a483fd02d60f4c734416b804206f40b544b381aa2692237c0d513b5104606a89d085171014145416b82d628a21f1c55309b9069e7f38789079a296c0d3864701623ada1c0c01f0702046c2c74311862217621d5c58b02450e5e1b683aa85b715f4814426b85b609aa181c377060509e61dd839684ef170c57f4263817e098a112c4b30821051632f81448437) (ReplayFast.packedGroup 6 0x36c16f82ef21ee03f40688dfe81fb027427c40db8042335206cc0db009614a404285970b12441427285b500fe01847ea80d9027a02a41c792b701f903b639f84891c15036e0258529010a16d403f806113d628941f5859703ba0d6c054838f13f10216010806100fe28840258529027a28542be8fd5138e27a4171864b20e2216c3b6827913ee1cfc04e838e80ff0084030804b0a523f542ca80db0ae2288c4e383eb16e604b40258529205e076c06181dd06b2491a030c04b0a523f540e28061027a02142cb85b501520e3c076807f15b62b8425c86b680ff012c294813d010a165c054838f0b26441427285b51faa071403080ed023a4acc1e18b6316961aa43f582e5019e0fbc17a884f10aa215c3c687c50efe06d40a8838d032a066408b807f05b60c5c1388106823b0f0c5b7811d16b62d2438283f705ca197c93380cf05ea051443088650ebe1dfc3b4827309c611d4083413d827a2f3427f81ad1552064c1cd80bd0306063c4cb81230dd2172a042c0211faa07140308b6b16c215f456f804b0a5200845b583cb010a0b94325825b09de42e43038b0e80c3008409c804b0a5204145b9902f00c204b405e81ed08b613e45ac84e9019e385a06dc1db01b501860108b73025a40bc0258529018607b466286ed00c1064e09c8193232e02f406041bd8b26030c013858b21bd060e09e8aa90b8206540b380c282d71d2c0b58fa108f23db20b5c47d1a0502ee1ee817101760a52030c16700ea152202cc02113d20164510404b9d4e012a028c13b17a1012e0258051250e01840288fd5020a2b2c2da80ed038a27ac4f689bb01b2192c27392670cbe278c43084c91fce15f485889e50d462e02076c9e116762b149598b3881b327ac4f692b713750186028804b250e01442da806101b2494c2d785611faa2c540c180ed038605aa0c1c589027a0a3455440ed81da07245a4872b140903b65a58a0715c62d8c5b7864b019e06f417540d980c201442da85890e9a3f540e9813d035a2aa41dc80b103d21a8c37981950336054403580c3026a03640c180ed03fa07140ec418380a216d4030874d1faa074c0d683b9155202c42c4813d03d21a8c379819501b2054409c8183039e1b1440d81c710c6153c3b38532839f073c4f740d983ce0fa406c81eb06b607143ab89ca83d707144fd41e9a2ba14942b084b70b51079e0bb8b4b16de281c57182e50c9613bc06786b30f1e1e4c4078fe70efe1da441c82810e2e041c34985510572137a0e9c0511faa1d3403085b502d6074c0e1c1c500a23f5407681390b1214ac1c681c303b2206c3f388630682157c3b3920083b326f434389f083a701442da80610e9a3f540b581390b12060c0e4c1c9039e206c1f888611fce1fac6688ada839f4acc56741c993de306431341838a562d24502838d0386033c32f8311068105ae0c1816a838702a427b809d0c76158c6a1849d21f209420b5cb4b16de2d8c503816b0fd506f6427878d0d65060e06c81c501fb27ec50c89cb06b60f9424040ed838a1a9c4fc406180c2014431981391faa0de402583ff0b6a14ac52382151fea03b40138da91cda099c1cd85e3069e1dc407e818306ea1b9c0028340830708f43b940fd85920764125406180a20184028804b0a5604e47ea83790b1206745238ff501da009c6d48e6d094a0e6c07e411d95c20b9410f40fd87fe08542f1834f0ee21bac931825106f6350a06cc1c51449014602580fd00420364025805101fb0f4c80b405180a2071408e805101fa00844fb83e506b60bd402585930306057451184031faa271c171864b0eae0aec21781ef0d461f7450a82570f1a1f1c09e86b3068a149429180cb040a112428081e705a1047602880fd038a00841bc804b0e1e3f544e3811d0d461aa450a813d129e14948ae8a0d0892158428080050eaa079c12f411d8042192c858884f1fc206f46548a2280a300847ea8adf140603f4387804b010a070c32581c9168e047442787eb213e2d84351813d129e440c2928b590ac21404028844909e6079c84286ed03a60ec425a8312839303f402580210e1e280c04281bd8ed60de436c82210186164c850830282d7213c08ec78d0e6503f601080fd0e4e04740428a20823b03f408e816b038a060e01086a713ed05ae025902f06f203b652380ec823b00845b580fd0042012c2158adf07ee16543838a030e4e14ac0ce82e50b3a033c63584c30c8e12845b9927d072615cc84c85d481fb008402580fd0516012c01081e9038a288a07ec02116d607a45b6404b809605ac94e80fd139a060c1e9831b25622bf458184fd023a2c0458983f915f2057436280cf1c3e07248aa418382d64a7402580fd139a071457d411d820a05aa07ec16b253a012c2da811d07a62c4c3a983f901be037407e839f039d03f60b5811d24de0b4c1e98b1307f247bc05880fd0b6a4a740258b310b761acc3c7880f1faa3364566411d830604740e28274830704740b5929d0096278406a82d51faa26ea08ec16b0b6a4a740258b3b02d616d4025929d038a27b207ec16b0b6a4a7402580fd07a62c4c1fc826b168a0abc59740fd83d605ac2da8589253a012c0de83dd0f1603f47e9822707ba16240ce87070e9a0474925826d030506f610581eb02d64a7402582270b121d349258647094e0bc411181bc81fb0de42c4929d01fa)) (q (ReplayFast.packedGroup 6 0x36e74c817f1b3d02de0b58444810b12a462b4059893a06b2028c07901a500ce019807108da0222019c01b15b20d9c082837d01b61f8470d80fc8037016403880510066006c0b482f480b300cc028801b07b20fe41b48763083a021412b805903b211b40cb81e70afa1c74145820c80a300cc0288101016e09b2080c10105ea07040f54101806604040f58ea70035040602882bd038209b202cc0b7006501460ec805903ce00cc00d805106fe1d8c12b857d010a1c747ea820c810b0c0c019405183b202140ea803300a2006a042c26d04f201640f3820d010a07ac00d803305ea083432583c1028e040202cc0330036165402c900300e10216136835f07e2077202cc01b08da00ce019826d003602140384033803604941e9824b243e486436780050e92079c0ec83c700664aa416088610162203c7ea820d0c964a12019c01b024a0f4c90f86cf000a00cc02c42f58036012c00e40db800a366406d4201906e0802179c6fb0be21bfa163c23d21810ac62ac90ce84ef1d3435a858d2146097625a85ae83db06ec4da41ad858e0d02082c105034f01dc0444125835a006a03bcfd500ee006e00d81250e920d9a092c367003602240f6838b07fa48bc20e92ad0fc20b4c00283d10496079c1f980d5041a16042b5401b83b202240f6836707160dd40f38581079a006c80c8a670419006e0f6808906ce0dd40f383cd0b020e2c0ec83f704ee0de495486610992218443188650c8e3f9c3e487bd1ffa1a8c158825d05e609e417a824b05de069c08b8125032a054400d42f585de10ea179c1ed011207641b3837503ce42041bc42b183ce3f9c7fe86a30cc20f342c0838b0e0a1d7c17988290496016417a83090fda09e40d383f9068e0b4c56882b1019608146a7812086f309dc2c0871d04190dd60ec83f70e0a1b0c26d887d0d9e34b41ba824b05a60fec13c820d00420f1417a82590e850dd600284da860709dc0028d9885ff13f4933831f10c2218c2f387670fc505a609d81690a7d0b2e2c98102858f2e9c17f83031b1d09a6163826905950c7e7f19266839b27440e689a4862f05e47254313830a05fc71c43119ada05e46bb427f8c2609fa182c7f10b550c0e2388d9a85ff11f43ed42fd9f1a3abc7d842eb9eaa060474c42dd8ab2411216ac65f0cc62c42166c58109910b2630891048537117c90b862105350b161e9842685771aec84440878d8a070a02dc05b010d0abe7cd86851f2d0a361f5847e815702ac1db420b9346082c1468753038a29e2146c2af051a2a02157c20b0c6629ec2c2865f24ce21943b491f914fa0f7c4d1428d955a082a139c74903a72aac103415b8e9215d2082c1b9041504061828256800b0bb41778005020209dc2ba874903a609d49598272820300141768277008f1d3c2ba4005800a0bb402389db037206fc5468a4d00961cd407f404785da1d441ea800524321d9402381b9037e04041358a8e82031d442c391f90202197c3db8a4322aa2922080c7510b0e47e41ea81050c6614845448a870cbe033c18840478ea2161c8fc876513ba273c3d2801d0cbe31b40ae88630ece18cc06889d2800b001417782ed008e29dc0dc89b8808f0bb4177800525622b0c0ad80dd01be197c3a98e32800b1d4c32582ef05da0b4c16280dd000a47bc95880df051a38c471984bb09823884708867d1c5e091c11e82311ace37cc6fd8101008d0a361e5864b0b764acc164400581ba192c3878585000a42341fe91d30b3219743b78bb31a5238c432084fb019e192c38189d5134a15f452d8851099e213a002c00513ba06e454740058796192c16482af070e18cc14684f3000a0aec5d842c9860a2752162c75305da0b4c16242af837e0aba162c3cb0c960e248fd85990b5e139416286a30e260aec4ee81bf055e06e418d8a8e858b001449e828d13a50aee42788571fc220e4349862d19821ca215cc3a10ac64402157ca4f0f6e438214ac5bd18c10a3610f8b16835b0a540d681e7205e02c42ca827904960bd41f7828d041a0f0c82f83890c8e1f8439e870503b10a360d68d2d03cd06b613c83ef04960f4c38183c7051a07ac7ea81ad041a095c157864b05d50abe17a884f0fa6096480b8276851b09e40aa83ef051a076492688670f2a1dd414ac02304ed0a363a4824b04f20d740aa8177057a05bc1c48e7a83ab3f540ea428b9faa0222140c491008a113213fc33b0d2a108c3658001108e1ebc04740218042346213ec021147d09e601089f684ef00844ec427580422b02139c021164509c60108ab484db0084501425f80422a6212bc0211429094e0108b6084a30084530424b804227a2113c02114e5088e0108a3084430084538420d8042271a105c02114fd081e0108ab683df008454941ed804226ca0f5c0211339079e0108a2083b7008454541d98042288a0e9c0211649073e0108a0516d606fc0dc8a63154607262c4900300c1071e33b8e9483871cbc0c1c86310ca1d9c3b483e30a5d0516385870d01f504763a3811d0806474a08ec207253d041e037846481a313f429340778866411c1fe908105de3f5406d82df01fa198406880dd020e01dc1668e06820f3f5421980db208e0ff407e838705de094c674862d068213cc39b40778c46415403b924881a310cc177809d01a2037433340fd80421172068cfd5013a0d0427980910866) (ReplayFast.packedGroup 6 0x11e023825f000a076c1f6835d062a088c03b820a8067081c023825f000a076c01992a90036219c3ca88650f7a0e541f680cd020a0b5c5f081b4806700cc0f7800503b6022403b84db04b500ce0e983a3040e011c12f800503b60fb4019827106fe108495488631fc21f240878077044602b41a2820503f220a4378824c821f0e641d1820b021e04d20e9c089000a076c03b8fd9041607bc1c3841907aa0962002c26f03a60012137c005078e043c21481ee800b0a8400283fb064e09c20e9c1d3034e082a0e9c01b0c9609cc2ba4047808e074c0df801a84b7082c12cc25905b209c432583f30eb5074e111827100ee082c325810f003615d412d81db06de074a12dc01b00ee096c10541358c961ec442782cf17d61c4a056c15504bd026e27b8441026a125405b806f0136030c0139091015a1f02055c37d076e0ed405582510c9609bc1c8865f15560b344c5437d876a02ac1be8724876f0ed405583b70ea60e921dbc98d0372082a1dac0470516006c110827d0c960f2c55582508763001412d801a808f011c00d43a5874a0e7c1cb920301be1edc06e865f1c650e963938250874312a428d4251873e2ab41cf801b02b6006c0e28250873f0e7c53281c513410e7e11380ab146a06e44d043979faa2f621c9cf291e2207c478a43818732449a1bec74d07aa1d945748d2501be001406e87b70cc638ca172c6d7132a0b9451c43798fae3ea21bace291bd614b470943699c1e384c0f88e2286cf19bc270435f9bb20d5e6e681f11ba10d060ca90891aae1c2213ac34100ee0b4c13a82e507f60e1c22c8104868f012c2944341820601867538060866b06e416e42df9f6a07c47ba427585be0b9413a43138b2e315a158c2b102550c460598343226d021e3378086829339dc7a3852d1ead02ee020810d00d6063405d814885ff0c447c7425d8b12012c8fc852884030ffc10041598376082a087c3cd0796082a049c25d140a05644f083c70036043c4ff8597003a166450385570ac2197c933886110ca3f9c3b4809313563f544df864b0e2e1c4c2a886a30a3e1104337863e8127006c2cb801d036e024a12ec01b021e27fc2ab85610d6a1d342c6825d0a3d095e27b909082b3043c4ff85610ada26ac08789ff091606dc4ca410f8036165c00e850b021e024e0498994821f006c2cb801d02ae166450389ff021e0bfc502410f820227fc00d8597003a166450380e113c205644f7865f0e9a055c0bb924b0d3617dc1f085670aca1b1c7958b731d32043c31e831304ae107a189c6970da50c462128fc4861318448fc4305a3f20c0e2ac861123ea04aa06bc1b901ad0b262cb82c885bb035c0e28a9c859315142ac847b23f102362cb82dd011a0b22041c08306810bde21c834085eb11e41a0408181020d0216ac47306810b2e22a83408587114c1a042c188fa0d0215fc63106810af6317834083d707ac7c442b586260c42082c10502050a6e068829a80ff101c03f40d9880e0362140c38d0c1d09e600c8380834714ec0d1426d8be60a02070c0e10065095e1ff82c283ff05140ff4209803211aa0a3c5b121e904ee270900f01fd0346068813b00360af40a381e780c201c20a3c2bd06cd04ee06882bd0276006c0a383668277034415e813b00e1057688d84ff0cd904ee15e80d102760d9a068c74721b902fe2a684e122e203fa04cc4ff0caa446c0b183aa8127006c2c2852b009603441a080a903ce18cc2b085630e9a026406b82b90882320c848851f02620504378849f09322e4c04981210529026600d804b0b0a49fc12580d1068218cc93388630ece21843a6865f09fa02640fd86c522aa057429a84d90e76179c2bf89b48133012c00d80d1068218cc3a6858524fe092c93388611fce142c12b83850cbe0bdc04c89ab140a0f247fe89bf0d4620a204cc0990036079c0dd89b5078215f426487150c8e192c35185f5041602fc1eb8209025e17ea12bc0d70c4e06ec4da87eb134d035e4d781bb13fd034600d804b09ce11442c2927f0496197c933886310ca1d9c3b485d909ba06cc2a8855301a214d436086c501ae07ee0fd89ee81af035406584e70cbe006c06b81bb135e269403e830b04ee05cc10587b31369035e065801b13fe1e6c13b830b10ee28144df82d301ad092e4db81bb140d08d62ba801a84373f8c396420d8da210520f5ce950a5a3ed20f3c4f7003507760d2898a83b30b540eb80fc83ab363c0c58f46835b15f419a8514832f04343a9863b035a06341c48197197a1aac61d41ad835a13dc02c41ad8ea6043423380790dfe0e2c1ed41978e6a0b140b7417f8b2e0c12072c0e502d706e432f821a815705fc055865f21e213dc1a0816b251e21943b483df0e6a14a20bfc0ab0cbe47bc87884bb0dc213940b583f11faa0f4c4c6899f0796192c15a902b131e0b4c1fd92128163192c4cf40ab81564ac427789a0815705ac19992b10fbe3f5452089a10b120f4c8ff819d01621c1c370875104522c5493c82350a5205bc17280cf02ba0d5c7388de9149e0afc05540b19faa4ac45208a750c9647bc1e5802313420b940588b75149d05ae958816b058a29620b5c16b0cbe0f4c3a9921913260fdc06784ef05ca4384815871114ad05ae7ea82c5146d05a609d81478596249a03dc62900f6165c824412594560704080c1b7135503f632f866313b9)))) (q (q (q (ReplayFast.packedGroup 6 0x1bf403185c90b7a09cc35f82f90242103c0dd8205136d018e1d8828b0956171401381a10806141429c8295032a32648058171053d00d61fd813901a20fb4145838d013a0e3c04880971faa17040de80c3019609cc0d78647052a0ee42318f4700060184272800b039e27bc503831f066e48b2005cfd503ce0d6c4de400380c23a9c7ea800313750006048809d000a04e41f6828b0052017c1c6809700023f5475380610b8206f4061802704e602842768c990f6a0a542318f3d1d72372c7b2841d006a0c3c001c1e713c10006048809d000a0ec4145802900be0dbc1c6809702ee09fc0ca800300c647d482b800b0001018e7b085491e1e1a1433f82d7258a3d8a005c3b10dfa0a14192811080070ec41b7822f0476000437291f51eca3cf47b08e7d1dc63ae41878066800300a41d8852b0a920a148bb84630222181418080011d023b9c7bd800b1e81000615f80011e863d1476f8e7500c6197c12c400180060004730800b1d3d000e7758f811d0a198c84b400180020cec19e8e6a80030d8c3e787cd20d21e140fb8001000645640af8e6a84ff02741d88029012e030420185391ebd04e6113814480bf0ec427f904d02620eaa005c06322b1001675781390016091c1df82370492090c04e838f00be0f5c13f818d065a0ca400289e50c9a27fa194c2f702fe3e3a13fc54902561bac2ac83c482ff05dc2868ebf1c9e46ac0c68418827309247578f4680bf1b9c378817e8017002c37386f11d5e05fa026c05f22b1002e0058eaf1ec9002e0268145048e191c00582370492090c1fd809d01220ec429586eb0272097c1948eaf04fd0ca62958f3d1dbe3d1429c869504e239d2026c6390c6e08dc124824307f602740488097028a01347578f3c828b0a2c1e2404d828a0ec429583350dd604e42e280270342097c28280fb009a0ca413fceb91dc609fc7b3441d883a3d842f48f98883b17842ef8f648833174c7434415a1da19f433c8fae8827393c72681f11ca9103e5028a07135627bc94989be880b07c47db429f880a0a7a201c28b03424032200c4ff20990ff618f824a87f70a2c1e442119f6207c47c641c983923dac7af8bb91ed907260e48f8503e23e820e4c33f04223e22002c1c900090cbe197800483cf079c00243238646001216cc2d90009097e12f800486070c0c0024305860a0012164c2c900090fd6868800485630ac400243098612001204dc09b000904ae095800484af095c0024313862600121f9d2af00090d061a0800480f701ec0024197832e001215dc2bb00090236046800482ff05fc0024025804a001213bc27700090fbe8f9800485370a6c00242c5858a00121d6c3ad00090ae615c800487db1914002411d823a00120f4c1e900090dee1bd800487cf185400240a9815200121b5c36b00090f9626a800487c310fc002436186c200121efc41f00090f6e319800487af429c0024229845200121eac4af00090f4e851800487a32c4c00243c9a20a00121e3c9ad00090f168fc800487874a5c00243bfa4de00121ded14f00090eee8838004876f440400243b5a1e200121d9d08d00090ec62cb80048747160c00243958b3200121c8c4f700090dfe3a6800486fb1d1c00243758b5e00121b7c5ab00090db62d4800486bb169c00243358b4a001218dc5a300090c562c3800485171614002427d836639e213acf1117323602135c26b0d021a247d8426b9baa09ac77d8fad225e3652135c67f1f49097632f8250846b15fc39142278ea60012110c5bd089907ae93f8004830b06146ce415b837e03f209cd067228104b60ab84e081a701bc069410983d61a241bc40498936012205ec6ad0211006e037806b08f50016002801a80e30cb43b883b2804319bc74340058aea06fc0388005004206fc00280cf017a089c870828b04f902f60ad807080431d3c1104005804206e4002402184ea01c42ba80bd0e920e2c22c83fb01ba033c06f80211c0d042618a8d74817b097411a8ea706360f4c19a8235207a04e408480bd025a4924013423585de08d40df8221076209f212ec75304b908d63a7826b04690d160f080ef06e90cd681e81090e3602f40868dc1004e059c1a3421985d20862129c9ff037e094c52e81c983920cd2197c50702550c9e7b98f8f03e23eca0f3d29d01b1040e32f8f9e80e3006c081807103cd035606a89a503761e6a0f3c1e700350c8e3228346863319bc7c9431583023622019c1f1006505a63378f8880e3006c0b48070862332a432f902085eb3c2c37681e085bb12a4027851b18e50b662eb919285af3dbc7d781f11f150b3e1968319105100be017832f23610b360dc8a8484e7436483284ca84e3184c188425986860962137c287242d035e06b82dc84bf1694304425b9c3a06cc74942598d92184c1918846844701e46d685b2840f367416a8f8a840b124c10541ef8c5649d20edd057242e46146bd901483a7430c02a41b59f5e3e2c1158d9c834f08ac0f88d8a826b3674087cf6f17323eba082cd9d1ede2e5c7c5410185ea3dba066d0670dd6150a056c3bf077a082a044cfb705823eaa03bca2b0201011e72b81871ea500ce73f81811e7d001600d8005038a0db2002c01b0aea1d24103803300360b4c00281db24460412019c01b02b600cc1ac8421040e00140ed874f04e24aa44308fe1008e07bc7ed81a7021d) (ReplayFast.packedGroup 6 0xa2c254826e8103043c042808101060b047d180a320ae3bfc1d8852b05823e8c6958d29051612a42b982870a723ef474b827102f61a5472b91951f75028e30e8eff0c1635ec1d391851d2e12dc7128fb91bb60ab40518152810b0b047d180850c3a3bfc6bd9217074e3a5c7de84b71c4a02cc0e98dda810b0b047d18d2b1a520ec404290571dfe12dc6ed83b10a5634ac694828b095215cc14385391f7a3a5c1a180b30f561eb43c383550216015472b8e25009e088419841a1a0c6117c00c8ba0821f18b4087419185be3e4208ec6170bde1b3408e9058831f061c0c08e4f0ee23a1a0bfc66f1c2905c67d58da105aa3e4a0aac69504e1054e0a981e303be1eb40aa821282c7061c72c415982b2058c0b8822b1c460aa47d841719abe0aa46cf41639f1a0aa4709415f9b423edc5cc8f76815b3e340568f7082b33ca46c0822b1e2904ae2d890a8824b129c1788392822305c47a340f584ea3ca2068ce871cfe07c474a40cd839a072c0eb8a84818303044d281bb13a1030617382cc816b04945ec40ad972e367a050cc7304da013c0cd4097a32a066a046c65f0009017e0cd80f503b9010e000844f07620a2c054804309fe19cc1fa83610052019a021c145044e051402f838f0002113c1f680970256152423d84fb0dd6065408b808d00c2000c0b8800b13fe010c0e7408d812e0004227814508f60654020805f0a9204ac2b4808d060603441f68029076205dc08883010dd61b0427280d7000a197c39488651072028432392c50d1607c47b840a18e52218427d84e5089e2f9c2ad836909b202842f381ce8143113c16b80a108161a1413e40a18586113c811839303e2057c1178e7f1dca10246d182ab212d025e1fd83b10142051406880050cbe18ac06b818f07da017c000844f0182025c05a86eb0cd2191c05680cd03dd02d60c7805f000202d40b840cd8cbe02b42058ca902be2172056c1cf046a26aa04bc0a101a200140a880ad028a02841d880c101a200140c7806b0002087c3238be7019a025c0b84005800a092a05ac05f028a02841d880d70182063c0c681510002113c83780d107da00a41c7809705a602d40ac86690dfa3264144900882b3000422783b120de1b6c033860d1d85025e0b1806b0002113c014839302b2025c0134159831a00040bb800f00ce08bc11d817f05bd03060c7806b031a054406883ed00520e3c000844f02ee00fc86c80c100ce098c0ac86f105be05c405a8393047608bc0bf40b5881602d20bfc1911c9a3b940bf8eba832307c47648e551dfa05fe186845682e33d440afc1f11e7d056637e82470ca602d41718158816b103c00280ad81de0c7a050c16300d60634061919680d302d4548405f871a0a2c1d883c9095200a42e2804500be0244013405f80020e3c21b804504da498422691b9104a0a2c1e484b709520ec4014813900be113c033812b09f6065408b85c509ca0fb406885bf0142053c1678bc3015e032c3e580d7015a01a4002865f1bba3b3413d8fb880d3103c125828d09ae07bc0348ddc815b082c2bf851110023f840dd86b6814302b43e580a0815b000c03080ac80cf0ec4060853b0805017e022805e80c7089c1b740359d9a3d5476a8e5880030ec4145836f044e0004048819100ce09b41c6803500c5019e1dd83c309fe12a41bd4063800202741c78091012e0ec422691b9051616f41e484b7095200a42e2802702421f041788c3e806b0e3406883ed012200040c88437013a0e3c04b83b120ca019c0468305032a00d425a825f022e4654030813d000613ec136844d0dfa16fc8fa8063014202b60f389ff039e1aa432581ac8143000c0308fd5137e27244e189cb07ee002c2174067871a02440008191013a025c1d8828b07920dbc12f84ff0346017e13688250df900d61d880dd054202448328097071a03440008191013a05dc181808d060a065425a825f232a00a427f811104da113418086fd0b7e47d402f822f006a018e157867f0cf63e5202fc063057a017c7a58e8b212e3bca031cef11f2e3d246478e8880bf0af433b8f4d1dea425c74640359e363c5c33b8f188003034409c803500ce0004002c1c503722a92000c091013a0fec002813901a20fb4145802900be0e341c7809702ee00048bb91f520ae118c37e85c90b7a018c35f82730602197c7808f551f820134713400180ce00d40008091013a0fec002813901a20fb41d8828b0052017c1b7838d09ca025c0bb906f1e8e035c32f80a1015a1bf47c482111f2216fc35f902d060209cc16b83690d0a01341c9822f1ddd02b632f809d05ee0e347a386c10dca1ca4432876909c603bc1c9822f047605fc19340a1876241bc145815e80cf00d40008091013a0fec002813901a20fb41d8828b0052017c1b784e5071e025c03380a120de035c12580ad02bf057c36d860d04e6098c09080c1065d057e1d8906f05160e3437e854902c6048406e827320163262056c65f013a0bdc20780ad08160e4c117823b02fe32a443088651fce1da477784dd064e154437287151f220cec4fc40a18122027409c80d107da0a2c014805f071a0e3c04b817722ee47d482b84630dfa17242de80630d7e09cc18082f90242103c05081bb136d028632f8fc11c4e01347804067806a024404e83fb000a04e406883ed051600a402f838d071e025c7a391f508c6)) (q (ReplayFast.packedGroup 6 0xce2708007046e090c123816f025a3a1c73f8e731cca39bc19f82cb007a17b474880330f4e41a4120919f1d2e12ec6db40338fde208c1508254804f067425b81af232e0f641d08224803f197405a83b3003e197c0df8084803f197c1cf40119b3e19dc6cd40099a4e022c5cf4007802200240038413003e00cc003802701de03e401c8369014a0d7a013c00700920e34088840b002e0d1c000816100d60b4c4d581a506be00fc01380a5014e0da426880d4803f00440048049000e00cc00b8347071a0004088840b060e1d6400f8113209a035c01c89ab006e069413c80c906bd00e602480ef1fca0da201bc9ab024e2782019c0ab072e0b92008c009009205dc0578111082605e4068806b013e004414780af06ee0442004c049000e0724034914d0b720064004803302ae0342019c5290a9a03fc10486bd0295002603480ab05ca16dc8058fd51979001e0e48393009200cc27082450222001c11d804900d2453403685b9048a044401c8037001203c43fd81f11ddd00de74381f11cfd00263d390690092091408885b9007200241ab84bb05ae19bc2ee804900d245347af8cf71d7e00f48d881f71f260c9c18084ad0a1e14641bd40098f4e41a43f4804900d245343378f5f1d7e178401b800880730124034914d00da3b247c48f6d1d2a3bf42f6803d10421e9c3f49069001307dc18081890a1d001e01984e102d203a401983930392039407e8f5f021a3afc01c830d0f321e743cf86710ef61e0c3e8811d1dde182c0038f9306ae12ec16b81c9066a0c6c67b83630cee0ccc19d8f8d0322187c3728731095a1b8c30185cf03fd001e01d81a50252001c004820f01720a84839411d872608bc024410d809208ec1c940fd80660d9a074c04907260914057811081cb39340f88e4e806701241c98017015609140888033015f061c20940338726012400b8245022202ac2dc81811d2a00cc0c740a189c208a407f409d815602d2031c28b00c5024620b836e80d306340004067826e05041d8806680030274034844f0002464a034c10b00860d1c00b84e101020cd4272817706fa0e340ca8041014218b437886eb046e0bfc0a48353020a001433780ad00d2026463982fd083204744f78091048e09cc1a24069848601a4187866a815b102c18840a1871a0654040837d06fe042c021801709c20c6c014817701421bf4082919503220a9c04885bf204a02b40988519075502b635f812f0236142420140a18102042c02184e50d820df41a3801709c205dc08280050cde060c3944081813a005c0409193012f0c64270408180020f14227867480a705ac07e403585160db200bc017013a028404b80350b7e04e400b919300a60d1c04080ad02d6089c09a8f9e815b02841c385fd044e1c02040c2ed077d00d609c80170142464c02983bf006a02b40678368806b0efc00b8045089a02041df80a1012e0bb41df80ad0272014c1a38387080e05dc06f8227019e1c0428e80af02d600d2057c0df02d638b2056c2ed01b902861df8247002d014e029809785160fca029c3bf00a60bb407e4053877e0bb402980df044e04e400b801d07b603742dd919302fd014e09c80df044e005c00e83db232603a200bc38b044e014c00b8139012d020630091b901320bbc1014053871602ba00bc3bf002e05ec029837107f20f441cd8231069d005e0bd805307ca089c1c583bf0df6066c0cc8197232a0bbc176838b0332066c0868139068e037c0ba9157015a005c07280fc80a70efc029808106e2066c0cc8227032e1a42040c05302720d1c113838b0dce0f4c0cd8199021a050c35c817480a704e41da8347096e17cc246822707161b9c11e82ed010202840cd8199096a03741ca83df027604c40c2817500a603941c5817701fa19bc7ce8f4d1b2200bc7624185844e06c43c0921882f705ec24383b482f7186c09c8df70d5d050e11382c6826f0ec4200844b00cd02b611383bf07b63c9412380ac815f066c0cb819881332f3c0a183a308c2112c0bd818506fa0e142458bed0d7614dc15d907f1ff606541b6823b096a0cac0f4813709f61534360815100d6139401380af019602641a0824f0cba19bc2ff84e28133037c3ea406780ce02620c2c3a309160dba0bdc3851ff6090c5f640978dfe1c0490b80970091054e7c98135880a3dda087c40107ea16e4024410b86ea0a2c1e4854d05b219bc3158f84820b02341a3825c8207033c7908a3881f7076412e40f5816a3f5417884a701ba382479d815b0f6d03a6337810281470bc425380f4810b06dc4db402d80be021401682d51f4500b6016805f040e3e1a042c02d00be081c6cb405f805a06d402f802d0209017e25b8d9d005a3e2c6ed80a31cae021404086f7232e061402f4085805a02147c540a39a5634a416e808585160ec433780be805b0214016843702690216016808501f63e8a042c0a31e4a46cc272829b07da021437b822701d202d4080cfd5017a26344cf8995256e0e7a074c61b066238940748d9c81f710dc0808d9c81470514792408185160dba016c0811f5e028c040802d1a523c943d1800d18e60c4c25483ba814702047bc861b23663a0c792852b20ae3ba4145802d1a52028c1438fbd04e21a547be86f11efd028e1d8820d094618e407d402d9a76339c2f9802c810b066437786f7061102060408d9c8107) (ReplayFast.packedGroup 6 0x64015816f0566119c02882b6805b024c0818a6280570e5c172837f072a0e7c65488650ed200b4017802b0e3100be22783950762041405a831b06fe158c065875d00ea138c0619091003500b618d8395073e0ec48c281ef1e4a191c026402b872a0ec408280b500320c6c1bf802b0c76026c00d825a80570e541cf83eb072e0b9465488690eda0f042068359016a0c6c1bf83b10ac6034c08c8b8700360714080401b872a0e7c1d88105072e13bc4c6899510f626644cf857d0f6500661ca839f01ba037c32f87b70b6e0064703401388860dfc1ca839f076205440b7816d056636b41bb82fb00220d2c1a486e50362004c06f865f0f6e16dc132821680270e441ca839f07620c2c134823b00ba01c425f898d132a26444cc899f063e124c95b86a9061a134c7284011876205bc00883ff20b500460a88395073e197c3db821a801b055c748400980120dd401b800d001201641c68389002213840e48045013e01ac12283590dda042417a4011806e00340048059071a0724022809f00d6006c1584009871a002405a800d006e0044113802f0091002600680370022012400484b720790026006803700220024024802707620c6c04b4011801a00dc1c683770022442c022910f0592001a008c011071a09141c482330702004c05a84b7035d004e008838d046609141c08037001a0e0c003839306d2004c04f806b0591004e003810f008200fc209835f0352039c08f401181ba003401b80110026012425b828b071a003401b81eb01be056400c8373207a00ac04e40198e3e02d2009c011048a08cc572828b003100460098011071a091412883890e4e16dc06f868f1e590046009800d006e01241c68251131e1c9c25a84b701be1a3c0da8ddd0022038c71340138712004a015c17701220e541d883df00a605bc06d4013851600dc00680130706091411f80190056001c09282c9019a02ec328402b896a1f52009c177001a00dc024800900260f7c01380cc803307ac06f4013801a00dc004804902ee0334009831b004d004e0bb80cd07c203d2006c037001a0e341c4801300320a6c6bd9193230a028c07d80db072d00660068389071a00646bd802900560c6c01380b480270e34016848507060e240068019074e0d6401484b51af6117c8c290630056086418d837f004e0824009402d801a0e241bb8383071a00dc1ac83a71af6464c22f91850daa16f42e3821905a613840af837f0cb600b401c8251007a05cc2498739146d00e606d8157038d00661c68037003202dc006861d007209440559185074e013432384c10c5632844ca826b24e9013631590ec807300dc00c80b7007217e4006845f0b8e01341bf8227047202d2026c00d006e006405b92171af61be48ca862b0cad00e60068019006e35ec8c2841501b500668c9800d87f60e241c6800d0169004e152802d04a200f424981d0801b0e341c181450dda1bcc014801306fe0a2c1c483591faa00e400c800d00de01e4287885f1cc60a9425d83b904a20b940169001007b298c3258a388073051401483b1071a009c7ea83830dda1bcc009837f06ee418414a80390d3a141c0618be680730ec40ce828b0a72097c256910f1c05004e14583b109fe0f9c32a84030026131201bc38d0dee00dc37b8144806f0ddc0b7802a8067041c0194031805612241ba402b806e00c4015828b06de054c1d89192806f00ac74e8039006e09240c08316806f00ac0008036807300ac0348039006f09241238421006d00e60158069049201048858e9d030206cc706403186ea00ac040802b090a00be25a828b06de0ec418c80be805700ac0b8802f01123682017cf2507620a2c1ae402b80523a74015815f005e34dc6d08fb704563e4c0188fc9095212d425b905700be377c78380b30f4e1eb4834835503ea01547698e2b07aa0c4c1d340319b4208ac7c98d370052020a017c02b02be3a7415a919502be00a469b8da11f8e3edc1158f93096a017c33b8fc30752461478380830a5605547e4402b8062113c348802b056a300c8ca804f18e60fd405080390dde3f22015c031089e1a4425b8e9d00ca36846ef802b028a00f401c8fc90dce43bc7e3802f1da608f411680f71e0e479402d402f9b42377c01591ab005e0ce414c80f6807b138401dc017015500c6018800d20ce3e4a018cf931e4a3a7401d91a11c56368402b8d370a560ec403680310dea1b9c7ac8fc90a8e446c1428611067a141c82b8f07009a023c30983010f5605f417987d11cb60d940a6807f029d00c629591a11b42015c7e3803d1f9243bc0188f07045a08c476980eb005d00c66d08f770062468471588db06720a74799406d9d3a300c37786f51f9200f67e3869520ae09c4783403b851631cc25a84a9096e18b42728029234246dc792829b0762057427f831303e643bc36f8baf1822301c6498be510960ce4015865d13f6236c07940398a5a3a72019c033000e092412383bc8067001c1218247025613840198039016a078417285b707ba031c2f240398066094439380070c6e00e412386eb0dc60e9481282e504ba3cb201cc007046e0924123812b06a60d34375841b006600de1d282e51e6500ce0958007046e090c124803306a600dc37586e71eee3b4c7ac8f931e0e3f1c01e8094806f0ccc1a98e871cfe39dc7328e6f0dce00f4898831d1d35))) (q (q (ReplayFast.packedGroup 6 0x48486c801a80430034003828b06da1394010898d03763a9c10540218042079c95b80e1133d008695b80e103d9007e00384070042272c002800703ce007a010c007080e3f541254011801a02a4008401f83820e7a008c0070022007420381c10496012c1cf4011801a001c014801d051618ac3378ca90cbe009c432876909ba128400880df003e12cc0ce857303423e3200fc1bb000d004600381bb003a197c315866f000e32a4432876909ba154c25088630ece009c065840700220a2c016802f068e007c0e1853113520024360815107fe076c1a8876119ee0082017c65f0c5619bc65488650ed213742a988630ece101c008801f038614c44c986c102a210f2016c1c1000d009e3378ca90cbe21943b484e2800f0034145836f001a003c0168a07004e00741bf8a05015200a4004866f000e265403b926702ae3f544308863137e3f9c3b383cb0c9614c42a78716800f001c007802d140e197c5028027068e00044d5815102ca05849338581079a0c7c43084c9019610447f3864b1ffa26fc351820102421fb431340278516009c003800f005a0044503802f0cbe13941c783ed140a499c43287bd016a3f544df86df0796192c0cf8fdf2056274406582d310ed00be0068034805b0dac003c00f000d009e1c883c8800f001c5038017851607aa003c00d0e4e001c7ea8027002e02a44f7808d0e5a218443188651fce1d9c3b483ad001200040a883fd0196098c01680ff0d8a00aa016c00d000202a400b80290086019c0b3819b0236189a015c62b0cde0f8c29a40279faa009a003c02b000e009e00780b4800f0034015828b001e02a41b6836f137e00a400484e5004e0dfc933865f039e218443283cb0c963f9c3b488390d161c4c38b862d0d4615442be86fd09ba094c00381a707ae00ca015c00d0516005c1b7926710c23f9c015834706463a9c09e86268057005c393837f081d008e0f78250804300341d78554803f0fc4043401b83f20b3a00cc04303250056076838e8027005c030401187ee0fa450340078db61894003400f80c60036006803b037e003401d8017072a003c0ad8023003d003e1d8800d0076004400b816f001e0e241754011801a0ed4113800f076200ec00b8373058a0f3c00f82eb028e058c00d811f1c91003e1ef800d001e0bb41f7400f801a089c1d8803b001e005c0b7815707b6004c010400f87620034141803a801b0ec4006834709c20e5400c800f011a0042007c00d0126003c1d8834709c20e5406a83fd0376005200cc3b1001a0d1c1ca8004801f0ec40068347072a003c002400180020662007c3b1001a0d1c2708395011a003c008c0cf038a06e48aa8a95019e0c7c0a88010801f0ec4006834709c20e5404981bb001e0ff400ac1510fca00460008ffe801f00340d980cb07620d1c0498ca910c23f9c0dd84e1072a1584008820b002a269c35381fb07fe08545238ff7003226bc091800f04ce0b442df8203050209dc31592b703d9006604983b1001a0d1c27087eb03da0dfc1ed80130631005604c80e101ae07b4325842c80230ba4130830b135207f44d3809901c207e47eb80d7088e07b2006c015001a00ac008801900120e44062800880330ec42ab8561043a006428f86f300610046015800d002a01ec1d885630aae15840089193043a12245c9851f10d6171c35a825705720a4c63f829104990046015800d002a00441d88223076200b438086fd0636031490b402d8546147405b831b180500ae006801500220ec42ab85610c363abc79284832092147c03c86f5017900661d8802a801b003400c80b5002a00441d88ea102661d140168383017900b61d891931d5e087424482970a050066006801500220ec405a8ea102660c843a280bd00de0792006c0b5001a004400c802d0b66002437983da805b0064731839d0732155c0d58651001a005403d83b123263abc06984890ab60dd416882f100e5006600680150762143c82485c90b7a1afc1bf924b205e12ec1ba400d802a0ec405a802d0a1e36b4824904b20c618d437c831b00220ec42708019001900b600a80110aae158473181ab073600b4152811500de030a016c015076205bc23382e11af5006e1d88561209a16cc247812a802b00541c88011076213841ba801b0dda00641bc802b86ee05ba00dc0150a9602d400a80110036061c0c5818100563f541ba837f005a18ec24a8e950cfa1a0c1758e051d2d00b600880b50036061c0c58181005600541d887710c76465c72a849509821a0c023402b8762394c6c987711d21006e7a78019838213bc049401580120ec427080150cde3d1a00ac00900220ec42708181002a04ac01040158762138433781d480230ec400883db012e004e00483b1002a3c9437f4011863600ac00886eb0026042c02c401380560c6c00886eb00b20dfc1ca83b1020a0e5c01680b500320e7c14b809b097e006c4c692b7133d0046008802b016a006418d837f076213841bc862b003618ec04d401180560e541cf837f076204141cb802d195221a43b683eb05ca02d400c831b0b6205bc159802f0b7e40b43468013002201f41cd82fb02e6398c8c6840d1b82147402c89c10c5a18ac056401386360ec42b086e50dd60164095806b18ca004a017c21507fe0c6c1d882b705a21bac1ce80590ee2398a015c37f072a0ec40828397005a) (ReplayFast.packedGroup 3 0x9c01584dd01961b04362855117e21a8c37e862d06223f3c16980c110ee07ea005c003005a00447ea800a802304f41a3400b801a001c20382e5131a02a401183c70161000e0038011003e00b400d802f0042000c4cc8991195221847f383ed0fd6267a001c007080e009403f80d90032000c00a89c91386045c00582db1379008601780070042003400380a9071e06ec4d3820b13520d6c249402f800e101c7ea80d7195221847f381bb134e1fac1d681ec8043101c05a401b805a007c0088021000e101c1cb8fd501ae32a44308fe705f2010c7ea8007037603841c289b5033600042be842d17e204fc0b386470d46)) (q (ReplayFast.packedGroup 2 0x5c0024001801a001c05480090002054432f821b019e000a003c003037e001c0078251072e000c172821f0006071401e4007801a0c541bf836e8007005c0058007080e02d40068003076e002c00f8003000e101c13b8ca910ca20e43b488630ece21847f3865f005218ac00481ed00020544033801d0cde) (ReplayFast.packedGroup 0 0x6003c00380130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28000 : (runProg 6 (evenMask 217) (s28000,get4 s28000 0) p28000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h44 h56 h64 h72 h79 h80 h84 h102 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s28000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,(R Z4853 u72 72),Z926,Z926⟩,⟨(R u93 Z1592 93),Z6138,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),(R (R Z7111 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z150,(R Z3996 u72 72),Z150,Z150⟩,⟨Z1118,Z5101,Z1118,Z1118⟩,⟨Z1845,(R (R Z6424 u44 44) u108 108),Z1845,Z1845⟩,⟨(R u56 Z2850 56),Z7356,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z371 16),Z4332,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1307,Z5519,Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6584,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7614 u44 44) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4704,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u84 Z1453 84),Z5954,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2339 45),(R (R Z6822 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3413,Z7764,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R Z4896 u72 72),Z979,Z979⟩,⟨(R Z1657 u80 80),Z6210,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2613 113),(R Z7151 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z194,(R Z4032 u72 72),Z194,Z194⟩,⟨Z1148,Z5143,Z1148,Z1148⟩,⟨Z1871,Z6462,Z1871,Z1871⟩,⟨Z2942,Z7492,Z2942,Z2942⟩⟩,⟨⟨Z472,Z4422,Z472,Z472⟩,⟨Z1349,Z5576,Z1349,Z1349⟩,⟨(R Z2184 u108 108),Z6622,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3207,Z7661,Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4750 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z6006,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z6868 u44 44) u64 64) u108 108),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3495,(R (R Z7797 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3850,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1030 84),Z4965,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u102 Z1749 102),(R (R Z6266 u44 44) u108 108),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2719 113),Z7209,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z290,Z4099,Z290,Z290⟩,⟨Z1184,Z5426,Z1184,Z1184⟩,⟨(R u102 Z1969 102),Z6498,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2999,Z7533,Z2999,Z2999⟩⟩,⟨⟨Z500,Z4494,Z500,Z500⟩,⟨Z1376,Z5645,Z1376,Z1376⟩,⟨Z2235,Z6664,Z2235,Z2235⟩,⟨(R u124 Z3291 124),Z7691,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z4803 u72 72),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1504 29),Z6056,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),Z6974,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3563,(R (R Z7828 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z5007,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),(R (R Z6374 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2796 56),Z7310,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4163,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1215,Z5462,Z1215,Z1215⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z6544 u44 44) u108 108),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z3037,(R (R Z7581 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z541,Z4551,Z541,Z541⟩,⟨(R (R Z1435 u20 20) u60 60),Z5733,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z6743,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,Z7735,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4827 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),Z6094,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2525 49),(R Z7030 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,(R Z4861 u72 72),Z954,Z954⟩,⟨(R u16 Z1618 16),Z6148,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2578 49),(R Z7117 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4003 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1128,Z5109,Z1128,Z1128⟩,⟨Z1851,Z6434,Z1851,Z1851⟩,⟨(R u56 Z2859 56),Z7364,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z406,Z4362,Z406,Z406⟩,⟨Z1317,Z5530,Z1317,Z1317⟩,⟨Z2133,Z6596,Z2133,Z2133⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7629 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z579,Z4731,Z579,Z579⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5976,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2359 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3452,(R (R Z7776 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R u84 Z1017 84),Z4907,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6222,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4047 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1158,Z5152,Z1158,Z1158⟩,⟨(R u102 Z1951 102),Z6470,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2965,Z7503,Z2965,Z2965⟩⟩,⟨⟨Z480,Z4446,Z480,Z480⟩,⟨Z1355,Z5587,Z1355,Z1355⟩,⟨(R Z2188 u108 108),(R (R Z6634 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7667 u44 44) u108 108),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4756 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1492 93),Z6016,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6887,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3501,(R (R Z7801 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1035 84),Z4973,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u102 Z1755 102),Z6276,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u56 Z2736 56),Z7244,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4115,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1196,Z5438,Z1196,Z1196⟩,⟨(R u102 Z1974 102),(R (R Z6508 u44 44) u108 108),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z3022 u60 60),(R (R Z7546 u44 44) u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z506,Z4510,Z506,Z506⟩,⟨Z1405,Z5661,Z1405,Z1405⟩,⟨(R Z2239 u108 108),Z6680,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3297 124),Z7699,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4811 u72 72),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1508 29),Z6068,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),Z6987,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z5016,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z6384,Z1818,Z1818⟩,⟨Z2831,Z7318,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z358 16),Z4171,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u84 Z1228 84),Z5472,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z2037 39),Z6554,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3082 124),Z7592,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z548,Z4587,Z548,Z548⟩,⟨Z1440,Z5742,Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z6753,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,(R Z7740 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4833 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6106,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2530 49),Z7060,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z960 u20 20),(R Z4867 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1641,(R Z6166 u64 64),Z1641,Z1641⟩,⟨(R u49 Z2589 49),(R Z7136 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4011 u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1137,Z5116,Z1137,Z1137⟩,⟨Z1860,Z6444,Z1860,Z1860⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7370 u44 44) u108 108),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4374,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,Z5541,Z1323,Z1323⟩,⟨(R Z2158 u44 44),(R (R Z6604 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3179 u64 64),(R (R Z7645 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z605,(R Z4738 u72 72),Z605,Z605⟩,⟨(R u29 Z1470 29),Z5988,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6852,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3463,(R (R Z7780 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1022 84),Z4916,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6246,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2640 56),(R Z7166 u64 64),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z247,Z4066,Z247,Z247⟩,⟨Z1170,Z5181,Z1170,Z1170⟩,⟨(R u102 Z1960 102),Z6478,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u124 Z2975 124),Z7513,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z489,Z4452,Z489,Z489⟩,⟨Z1359,Z5597,Z1359,Z1359⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z6644 u44 44) u108 108),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3242,(R (R Z7671 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z722,(R Z4762 u72 72),Z722,Z722⟩,⟨(R u93 Z1496 93),Z6030,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6896,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3527,(R (R Z7819 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1039 84),Z4986,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u39 Z1770 39),Z6288,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u102 Z2770 102),Z7262,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u39 Z310 39),Z4134,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1200,Z5444,Z1200,Z1200⟩,⟨(R u39 Z1983 39),Z6526,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z3028 124),(R (R Z7550 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z512,Z4527,Z512,Z512⟩,⟨Z1409,Z5671,Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6696,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3306,(R (R Z7712 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z791 16),(R Z4815 u72 72),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1528 93),Z6078,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3976 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,Z5049,Z1101,Z1101⟩,⟨Z1824,Z6402,Z1824,Z1824⟩,⟨(R (R Z2837 u103 103) u120 120),Z7335,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z362 16),Z4186,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5497,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u56 Z2047 56),(R Z6568 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3089 124),Z7599,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z562,Z4656,Z562,Z562⟩,⟨Z1445,Z5781,Z1445,Z1445⟩,⟨(R u109 Z2326 109),Z6768,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,(R (R Z7750 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z904 u20 20),(R Z4839 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1566 29),Z6122,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),Z7089,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z969 84),(R Z4888 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1653 u80 80),Z6198,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2603 113),Z7146,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z182,(R Z4027 u72 72),Z182,Z182⟩,⟨Z1144,Z5133,Z1144,Z1144⟩,⟨Z1867,Z6454,Z1867,Z1867⟩,⟨(R u113 Z2927 113),(R (R Z7379 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z460,Z4402,Z460,Z460⟩,⟨Z1341,Z5567,Z1341,Z1341⟩,⟨Z2172,Z6614,Z2172,Z2172⟩,⟨Z3183,Z7655,Z3183,Z3183⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4744 u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z5998,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),(R Z6862 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,Z7784,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1026 84),Z4955,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1727,Z6256,Z1727,Z1727⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7187 u64 64),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z272 u38 38),Z4078,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1177,Z5418,Z1177,Z1177⟩,⟨(R u102 Z1964 102),Z6488,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u124 Z2986 124),Z7522,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z496,Z4467,Z496,Z496⟩,⟨Z1368,Z5606,Z1368,Z1368⟩,⟨Z2230,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2230,Z2230⟩,⟨Z3259,Z7682,Z3259,Z3259⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z4799 u72 72),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨Z1500,Z6046,Z1500,Z1500⟩,⟨(R u49 Z2497 49),(R (R Z6952 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3536,(R (R Z7823 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z5001,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z6356,Z1799,Z1799⟩,⟨(R u102 Z2780 102),(R (R Z7274 u44 44) u108 108),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4147,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u56 Z1205 56),Z5454,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1990 39),Z6538,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z3032 124),(R Z7560 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z522,Z4536,Z522,Z522⟩,⟨Z1413,Z5712,Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6726,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z795 16),(R Z4821 u72 72),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1532 93),Z6086,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3990 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,Z5091,Z1111,Z1111⟩,⟨Z1831,Z6416,Z1831,Z1831⟩,⟨(R u56 Z2843 56),Z7347,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u16 Z367 16),Z4318,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1286 93),Z5509,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6575 u44 44) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7605 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4687,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 Z1449 124),Z5855,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2332 45),(R Z6805 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3373,Z7754,Z3373,Z3373⟩⟩,⟨⟨(R u84 Z920 84),(R Z4847 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),Z6130,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),(R (R Z7100 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,(R Z4854 u72 72),Z934,Z934⟩,⟨(R u93 Z1594 93),(R (R Z6142 u44 44) u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2574,Z7112,Z2574,Z2574⟩⟩,⟨⟨Z156,(R Z3998 u72 72),Z156,Z156⟩,⟨Z1119,Z5103,Z1119,Z1119⟩,⟨Z1847,Z6426,Z1847,Z1847⟩,⟨(R u56 Z2852 56),Z7357,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z372,Z4347,Z372,Z372⟩,⟨Z1309,Z5520,Z1309,Z1309⟩,⟨(R u109 Z2116 109),Z6586,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7615 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z573,Z4706,Z573,Z573⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5958,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2356 109),Z6824,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3417,(R Z7767 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,(R Z4897 u72 72),Z982,Z982⟩,⟨(R Z1658 u80 80),Z6212,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2614 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4042 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1149,Z5146,Z1149,Z1149⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6464,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2946,(R (R Z7494 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨Z1352,Z5579,Z1352,Z1352⟩,⟨(R Z2185 u108 108),Z6624,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3208,Z7662,Z3208,Z3208⟩⟩,⟨⟨Z671,(R Z4753 u72 72),Z671,Z671⟩,⟨(R u93 Z1489 93),Z6008,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2469,(R Z6877 u64 64),Z2469,Z2469⟩,⟨Z3496,(R (R Z7798 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1031 84),Z4967,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u102 Z1750 102),(R (R Z6268 u44 44) u108 108),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2720 113),(R (R Z7231 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4103,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1187,Z5430,Z1187,Z1187⟩,⟨(R u102 Z1971 102),Z6500,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z3012,Z7534,Z3012,Z3012⟩⟩,⟨⟨Z501,Z4496,Z501,Z501⟩,⟨Z1380,Z5646,Z1380,Z1380⟩,⟨(R Z2236 u108 108),Z6666,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3293,Z7693,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z4806 u72 72),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1505 29),Z6062,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R (R Z6975 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3564,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z5010,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1814 u103 103),(R (R Z6376 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7311,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z354,Z4166,Z354,Z354⟩,⟨(R u56 Z1216 56),Z5463,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6546,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z3051,Z7588,Z3051,Z3051⟩⟩,⟨⟨Z542,Z4564,Z542,Z542⟩,⟨(R (R Z1437 u20 20) u60 60),Z5737,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),Z6744,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,Z7737,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4828 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z6096,Z1553,Z1553⟩,⟨(R u49 Z2526 49),(R Z7035 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z957 u20 20),(R Z4862 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1623 16),Z6154,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2579 49),Z7120,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4006 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1131,Z5110,Z1131,Z1131⟩,⟨Z1854,Z6436,Z1854,Z1854⟩,⟨(R (R u56 Z2861 56) u64 64),Z7365,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4366,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1319,Z5531,Z1319,Z1319⟩,⟨Z2136,(R Z6598 u64 64),Z2136,Z2136⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7636 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4733 u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u124 Z1458 124),Z5980,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6841 u44 44) u108 108),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3456,(R (R Z7777 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),Z4910,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6228,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2626,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z4050,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,Z5155,Z1160,Z1160⟩,⟨(R u102 Z1953 102),Z6472,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2968 u60 60),(R (R Z7505 u44 44) u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z483,Z4447,Z483,Z483⟩,⟨Z1356,Z5588,Z1356,Z1356⟩,⟨Z2189,(R (R Z6636 u44 44) u108 108),Z2189,Z2189⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7668 u44 44) u108 108),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4757 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),Z6020,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6889,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3503,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1036 84),Z4974,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u102 Z1756 102),Z6278,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u56 Z2749 56),(R Z7247 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z300,Z4118,Z300,Z300⟩,⟨Z1197,Z5441,Z1197,Z1197⟩,⟨(R u102 Z1975 102),Z6512,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z3023 u60 60),(R (R Z7547 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z507,Z4511,Z507,Z507⟩,⟨Z1406,Z5662,Z1406,Z1406⟩,⟨(R Z2240 u108 108),(R Z6688 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3300,Z7700,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z788 16),(R Z4812 u72 72),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1509 29),Z6070,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),Z6992,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3578,(R Z7845 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3973 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),Z5020,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1819,Z6386,Z1819,Z1819⟩,⟨(R (R Z2834 u103 103) u120 120),Z7322,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z359,Z4172,Z359,Z359⟩,⟨Z1229,Z5489,Z1229,Z1229⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6556,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3083 124),Z7595,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4588,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u84 Z1441 84),Z5745,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2323 109),(R (R Z6757 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R (R Z7741 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4836 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z6114,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),(R (R Z7061 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,(R Z4883 u72 72),Z962,Z962⟩,⟨Z1643,(R Z6168 u64 64),Z1643,Z1643⟩,⟨(R u49 Z2590 49),(R (R Z7138 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z176,(R Z4022 u72 72),Z176,Z176⟩,⟨Z1140,Z5122,Z1140,Z1140⟩,⟨Z1863,(R Z6446 u64 64),Z1863,Z1863⟩,⟨(R (R u56 Z2866 56) u64 64),Z7373,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4379,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,Z5545,Z1327,Z1327⟩,⟨(R Z2159 u44 44),Z6606,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3180 u64 64),(R Z7651 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4739 u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5990,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6856 u44 44) u108 108),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3464,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1023 84),Z4919,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6247,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7169 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z261,Z4070,Z261,Z261⟩,⟨Z1172,Z5182,Z1172,Z1172⟩,⟨(R u102 Z1961 102),Z6480,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u124 Z2983 124),(R (R Z7515 u44 44) u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z491,Z4462,Z491,Z491⟩,⟨Z1360,Z5598,Z1360,Z1360⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6646 u44 44) u108 108),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3246,(R (R (R Z7672 u44 44) u64 64) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4763 u72 72),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1497 93),Z6034,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z6897,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3528,(R (R Z7820 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u84 Z1040 84),Z4992,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u39 Z1771 39),(R Z6292 u64 64),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u102 Z2777 102),(R (R Z7265 u44 44) u108 108),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u15 Z314 15),Z4138,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1201,Z5449,Z1201,Z1201⟩,⟨(R u39 Z1984 39),Z6528,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3029 124),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u15 Z513 15),Z4531,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1410,Z5692,Z1410,Z1410⟩,⟨(R u45 Z2306 45),(R Z6700 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3309 124),(R (R Z7713 u44 44) u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u16 Z792 16),(R Z4816 u72 72),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1529 93),Z6080,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),(R Z7008 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3978 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1105,Z5050,Z1105,Z1105⟩,⟨Z1825,Z6410,Z1825,Z1825⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7336 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z363,Z4187,Z363,Z363⟩,⟨Z1254,Z5501,Z1254,Z1254⟩,⟨(R u56 Z2049 56),Z6570,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3091 124),Z7600,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4667,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u124 Z1446 124),Z5782,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2328 109),Z6770,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,(R (R Z7751 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z905 u20 20),(R Z4842 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6123,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2551 113),(R Z7094 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z970 84),(R Z4889 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1654,Z6202,Z1654,Z1654⟩,⟨(R u113 Z2604 113),Z7147,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4028 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1145,Z5138,Z1145,Z1145⟩,⟨(R Z1868 u108 108),Z6456,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7380 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z465,Z4404,Z465,Z465⟩,⟨Z1343,Z5571,Z1343,Z1343⟩,⟨Z2180,Z6616,Z2180,Z2180⟩,⟨Z3195,Z7656,Z3195,Z3195⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4745 u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z6000,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3489,Z7787,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1027 84),Z4956,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1735 u38 38),Z6258,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7202,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z281,Z4079,Z281,Z281⟩,⟨Z1180,Z5420,Z1180,Z1180⟩,⟨(R u102 Z1966 102),(R Z6490 u64 64),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z2988 124),(R (R Z7524 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z497,Z4471,Z497,Z497⟩,⟨Z1369,Z5607,Z1369,Z1369⟩,⟨Z2231,Z6656,Z2231,Z2231⟩,⟨Z3260,(R Z7684 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z4800 u72 72),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1501 29),Z6048,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),Z6954,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3538,(R (R Z7824 u44 44) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),Z5002,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1800,Z6362,Z1800,Z1800⟩,⟨(R Z2782 u120 120),(R (R (R Z7277 u44 44) u64 64) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4148,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1209,Z5457,Z1209,Z1209⟩,⟨(R u39 Z1996 39),Z6540,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3033 124),(R (R Z7571 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4546,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1414,Z5715,Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z6727,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,(R Z7726 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z796 16),(R Z4824 u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1533 93),Z6088,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,(R (R Z7017 u44 44) u108 108),Z2522,Z2522⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3991 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z5092,Z1114,Z1114⟩,⟨Z1834,Z6418,Z1834,Z1834⟩,⟨(R u56 Z2844 56),(R Z7352 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z368 16),Z4319,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1292 93),Z5510,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,(R (R Z6576 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7606,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z567,Z4691,Z567,Z567⟩,⟨(R u84 Z1450 84),Z5856,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2333 45),Z6809,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3375,Z7757,Z3375,Z3375⟩⟩,⟨⟨(R u84 Z921 84),(R Z4848 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),Z6132,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),(R Z7106 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,(R Z4857 u72 72),Z936,Z936⟩,⟨(R Z1604 u79 79),(R (R Z6144 u44 44) u108 108),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2575,Z7113,Z2575,Z2575⟩⟩,⟨⟨Z159,(R Z3999 u72 72),Z159,Z159⟩,⟨Z1121,Z5104,Z1121,Z1121⟩,⟨Z1848,Z6428,Z1848,Z1848⟩,⟨(R u56 Z2853 56),Z7360,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z373 16),Z4350,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1311,Z5522,Z1311,Z1311⟩,⟨(R u109 Z2121 109),Z6588,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7616 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z576 16),Z4707,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 Z1455 124),Z5968,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6825,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3422,(R (R Z7769 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,(R Z4903 u72 72),Z988,Z988⟩,⟨Z1659,Z6218,Z1659,Z1659⟩,⟨(R u113 Z2615 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4043 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1154,Z5147,Z1154,Z1154⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6466 u44 44) u108 108),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2953,Z7496,Z2953,Z2953⟩⟩,⟨⟨Z476,Z4427,Z476,Z476⟩,⟨Z1353,Z5580,Z1353,Z1353⟩,⟨(R Z2186 u108 108),(R (R Z6630 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3209,Z7663,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z682 16),(R Z4754 u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1490 93),Z6012,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2475,(R Z6880 u64 64),Z2475,Z2475⟩,⟨Z3498,(R (R Z7799 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1032 84),Z4968,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u102 Z1751 102),Z6270,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2731,Z7240,Z2731,Z2731⟩⟩,⟨⟨(R u102 Z292 102),Z4104,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1193,Z5432,Z1193,Z1193⟩,⟨(R u102 Z1972 102),Z6502,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z3018,Z7535,Z3018,Z3018⟩⟩,⟨⟨Z503,Z4506,Z503,Z503⟩,⟨Z1381,Z5652,Z1381,Z1381⟩,⟨(R Z2237 u108 108),Z6668,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3294,Z7695,Z3294,Z3294⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z4807 u72 72),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1506 29),Z6064,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),Z6977,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3566,(R (R Z7830 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z5011,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,Z6378,Z1815,Z1815⟩,⟨(R u39 Z2807 39),(R (R Z7313 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 Z355 16),Z4167,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u56 Z1217 56),Z5467,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2030,Z6548,Z2030,Z2030⟩,⟨(R u124 Z3079 124),(R (R Z7590 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z546,Z4568,Z546,Z546⟩,⟨(R (R Z1438 u20 20) u60 60),Z5738,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2320 109),Z6745,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3331,Z7738,Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4831 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R Z6098 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),Z7041,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z958 u20 20),(R Z4863 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1628 u64 64),Z6156,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2586 49),(R Z7127 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4007 u72 72),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1133,Z5113,Z1133,Z1133⟩,⟨Z1856,Z6440,Z1856,Z1856⟩,⟨(R (R u56 Z2862 56) u64 64),Z7366,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4367,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z5536,Z1321,Z1321⟩,⟨Z2156,(R Z6600 u64 64),Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7638,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z593,(R Z4736 u72 72),Z593,Z593⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5982,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2361 109),(R Z6847 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3460,(R (R Z7778 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),Z4911,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6242,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,Z7159,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z4051,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,Z5156,Z1167,Z1167⟩,⟨(R u102 Z1954 102),Z6474,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2970 u60 60),Z7507,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z486,Z4450,Z486,Z486⟩,⟨Z1357,Z5593,Z1357,Z1357⟩,⟨Z2209,(R (R Z6638 u44 44) u108 108),Z2209,Z2209⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7669 u44 44) u108 108),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4758 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),Z6024,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2485 u80 80),Z6893,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3505,Z7804,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1037 84),Z4977,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1762,Z6280,Z1762,Z1762⟩,⟨(R u102 Z2768 102),(R (R Z7250 u44 44) u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u15 Z308 15),Z4119,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1198,Z5442,Z1198,Z1198⟩,⟨(R u102 Z1976 102),Z6518,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z3024 u60 60),(R (R Z7548 u44 44) u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z509,Z4515,Z509,Z509⟩,⟨Z1407,Z5665,Z1407,Z1407⟩,⟨Z2241,Z6692,Z2241,Z2241⟩,⟨(R u124 Z3302 124),Z7701,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4813 u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1510 29),(R (R Z6074 u44 44) u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3974 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,Z5042,Z1091,Z1091⟩,⟨Z1821,(R Z6398 u64 64),Z1821,Z1821⟩,⟨(R Z2835 u120 120),Z7323,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z360,Z4182,Z360,Z360⟩,⟨(R u84 Z1232 84),Z5493,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z2039 39),Z6560,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3085 124),(R Z7596 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4651,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1442,Z5746,Z1442,Z1442⟩,⟨(R u109 Z2324 109),(R Z6763 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R (R Z7748 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z883,(R Z4837 u72 72),Z883,Z883⟩,⟨(R u29 Z1564 29),Z6118,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z7083,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z967 84),(R Z4884 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1647,Z6184,Z1647,Z1647⟩,⟨(R u49 Z2591 49),Z7141,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4023 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1142,Z5127,Z1142,Z1142⟩,⟨(R Z1865 u108 108),(R Z6448 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z7377 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,Z4382,Z455,Z455⟩,⟨Z1330,Z5546,Z1330,Z1330⟩,⟨Z2161,Z6608,Z2161,Z2161⟩,⟨(R Z3181 u64 64),(R (R Z7653 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4740 u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z5992,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),Z6857,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3465,Z7782,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1024 84),Z4920,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6248,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2662 124),Z7177,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z268,Z4074,Z268,Z268⟩,⟨Z1174,Z5185,Z1174,Z1174⟩,⟨(R u102 Z1962 102),Z6484,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z2984 124),Z7517,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z492,Z4463,Z492,Z492⟩,⟨Z1362,Z5602,Z1362,Z1362⟩,⟨(R Z2215 u47 47),(R (R Z6648 u44 44) u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3254,Z7678,Z3254,Z3254⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4766 u72 72),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1498 93),Z6036,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2494 49),Z6903,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3530,(R (R Z7821 u44 44) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1041 84),Z4997,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1773,Z6350,Z1773,Z1773⟩,⟨Z2778,(R (R Z7272 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4142,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1203,Z5452,Z1203,Z1203⟩,⟨(R u39 Z1987 39),Z6534,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z3030 124),Z7553,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4534,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1411,Z5701,Z1411,Z1411⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6704,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R Z3314 u120 120),(R (R Z7714 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4819 u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1530 93),Z6082,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2518 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3979 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z5056,Z1107,Z1107⟩,⟨Z1828,Z6412,Z1828,Z1828⟩,⟨(R Z2839 u103 103),Z7343,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z364 16),Z4314,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u29 Z1255 29),Z5502,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2050 56),Z6572,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3093 124),Z7601,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4671,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u84 Z1447 84),Z5788,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2329,(R (R Z6772 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3355,(R (R Z7752 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z906 u20 20),(R Z4843 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1568 29),Z6126,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),Z7095,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z971 84),(R Z4892 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1655 u80 80),(R (R Z6206 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2605 113),Z7148,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4030 u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1146,Z5141,Z1146,Z1146⟩,⟨(R Z1869 u108 108),Z6458,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2933 113),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z466,Z4414,Z466,Z466⟩,⟨Z1347,Z5572,Z1347,Z1347⟩,⟨Z2182,Z6618,Z2182,Z2182⟩,⟨Z3205,(R Z7659 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4746 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z6002 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6864 u44 44) u108 108),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3491,Z7791,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1028 84),Z4960,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1736,Z6260,Z1736,Z1736⟩,⟨(R u113 Z2708 113),Z7206,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4094,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1181,Z5421,Z1181,Z1181⟩,⟨(R u102 Z1967 102),Z6494,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2991,(R Z7530 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z498,Z4474,Z498,Z498⟩,⟨Z1370,Z5611,Z1370,Z1370⟩,⟨Z2232,Z6658,Z2232,Z2232⟩,⟨Z3261,Z7688,Z3261,Z3261⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z4801 u72 72),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1502 29),Z6050,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),(R Z6958 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3540,(R (R Z7825 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1056 29),Z5005,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1811,Z6366,Z1811,Z1811⟩,⟨Z2787,Z7307,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4152,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u56 Z1210 56),Z5458,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z6542 u44 44) u108 108),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u124 Z3034 124),Z7573,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4547,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1416,Z5716,Z1416,Z1416⟩,⟨(R u109 Z2316 109),(R Z6730 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,(R Z7729 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z797 16),(R Z4825 u72 72),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1534 93),Z6090,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),(R (R Z7018 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩⟩,⟨⟨⟨Z139,(R Z3992 u72 72),Z139,Z139⟩,⟨Z1116,Z5096,Z1116,Z1116⟩,⟨Z1837,Z6420,Z1837,Z1837⟩,⟨(R u56 Z2846 56),Z7353,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z369,Z4326,Z369,Z369⟩,⟨(R u93 Z1293 93),Z5514,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6578,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7612 u44 44) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z568,Z4702,Z568,Z568⟩,⟨Z1451,Z5862,Z1451,Z1451⟩,⟨(R u45 Z2335 45),(R Z6817 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3378,Z7760,Z3378,Z3378⟩⟩,⟨⟨(R u84 Z922 84),(R Z4849 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1583 93),Z6134,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2556 113),Z7107,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z953,(R Z4858 u72 72),Z953,Z953⟩,⟨Z1606,Z6146,Z1606,Z1606⟩,⟨(R u49 Z2577 49),Z7114,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4002 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1125,Z5105,Z1125,Z1125⟩,⟨Z1850,Z6432,Z1850,Z1850⟩,⟨(R u56 Z2856 56),(R (R Z7363 u44 44) u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z376,Z4352,Z376,Z376⟩,⟨Z1316,Z5527,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6594,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z577 16),Z4730,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u84 Z1456 84),Z5974,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2358 109),(R Z6828 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3427,Z7771,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1016 84),Z4906,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6220,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4046 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,Z5151,Z1155,Z1155⟩,⟨(R u109 Z1917 109),(R (R Z6468 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2964,Z7497,Z2964,Z2964⟩⟩,⟨⟨Z478,Z4432,Z478,Z478⟩,⟨Z1354,Z5586,Z1354,Z1354⟩,⟨Z2187,(R (R Z6632 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3211,(R Z7666 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z696 u13 13),(R Z4755 u72 72),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1491 93),Z6014,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u108 108),(R Z6882 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3500,(R (R Z7800 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3857,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1034 84),Z4969,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1753,Z6272,Z1753,Z1753⟩,⟨Z2734,(R (R Z7241 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u102 Z293 102),Z4114,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1195,Z5436,Z1195,Z1195⟩,⟨(R u102 Z1973 102),(R (R Z6506 u44 44) u108 108),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z3021 u60 60),(R (R Z7539 u44 44) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z504,Z4507,Z504,Z504⟩,⟨Z1383,Z5658,Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z6676,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3296 124),(R (R Z7698 u44 44) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R Z4808 u72 72),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 Z1507 29),Z6066,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z6981 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z5015,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),Z6382,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2828,Z7314,Z2828,Z2828⟩⟩,⟨⟨Z356,Z4170,Z356,Z356⟩,⟨(R u56 Z1221 56),Z5468,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6552,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z3080 124),Z7591,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z547,Z4584,Z547,Z547⟩,⟨(R (R Z1439 u20 20) u60 60),Z5741,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),(R Z6747 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,Z7739,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4832 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z6102,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),Z7056,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z959 u20 20),(R Z4866 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1637,Z6164,Z1637,Z1637⟩,⟨(R u49 Z2588 49),(R (R Z7130 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4008 u72 72),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1134,Z5114,Z1134,Z1134⟩,⟨Z1857,Z6442,Z1857,Z1857⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7369 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4370,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,Z5537,Z1322,Z1322⟩,⟨(R Z2157 u44 44),(R (R Z6602 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3158,Z7643,Z3158,Z3158⟩⟩,⟨⟨Z599,(R Z4737 u72 72),Z599,Z599⟩,⟨(R u29 Z1469 29),Z5984,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3462,(R (R Z7779 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1021 84),Z4915,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6244,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2634 56),(R Z7162 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z244,Z4062,Z244,Z244⟩,⟨Z1169,Z5178,Z1169,Z1169⟩,⟨(R u102 Z1956 102),Z6476,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u124 Z2973 124),Z7512,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z488,Z4451,Z488,Z488⟩,⟨Z1358,Z5596,Z1358,Z1358⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z6640 u44 44) u108 108),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R Z3237 u47 47),(R (R Z7670 u44 44) u108 108),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4761 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),(R Z6026 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6894 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3506,(R (R Z7818 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1038 84),Z4978,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1765,Z6284,Z1765,Z1765⟩,⟨Z2769,(R (R Z7258 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4130,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1199,Z5443,Z1199,Z1199⟩,⟨(R u39 Z1981 39),Z6520,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u124 Z3026 124),(R (R Z7549 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z510,Z4516,Z510,Z510⟩,⟨Z1408,Z5670,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6694,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3303 124),(R (R Z7705 u44 44) u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4814 u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1527 93),(R (R Z6076 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z6996,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3975 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z5046,Z1095,Z1095⟩,⟨Z1822,(R Z6400 u64 64),Z1822,Z1822⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7325 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z361 16),Z4183,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u84 Z1238 84),Z5494,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6564,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z3087 124),(R (R Z7598 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4655,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u84 Z1444 84),Z5752,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2325 109),Z6766,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3341,(R (R Z7749 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z901,(R Z4838 u72 72),Z901,Z901⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6120,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2549 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z968 84),(R Z4887 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1650,Z6188,Z1650,Z1650⟩,⟨(R u113 Z2602 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4025 u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1143,Z5128,Z1143,Z1143⟩,⟨(R Z1866 u108 108),Z6452,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4384,Z459,Z459⟩,⟨Z1332,Z5550,Z1332,Z1332⟩,⟨Z2171,Z6612,Z2171,Z2171⟩,⟨(R Z3182 u64 64),Z7654,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4741 u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5994,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2409 109),Z6858,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3470,Z7783,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1025 84),Z4954,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1712,Z6254,Z1712,Z1712⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7181 u44 44) u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z270 u38 38),Z4075,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1175,Z5186,Z1175,Z1175⟩,⟨(R u102 Z1963 102),Z6486,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2985 124),Z7520,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z495,Z4466,Z495,Z495⟩,⟨Z1366,Z5603,Z1366,Z1366⟩,⟨Z2229,(R (R (R Z6650 u44 44) u64 64) u108 108),Z2229,Z2229⟩,⟨Z3258,Z7679,Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z4767 u72 72),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1499 93),Z6038,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2496 49),(R (R Z6925 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3531,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1042,Z5000,Z1042,Z1042⟩,⟨Z1789,Z6354,Z1789,Z1789⟩,⟨(R u102 Z2779 102),(R (R Z7273 u44 44) u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4146,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1204,Z5453,Z1204,Z1204⟩,⟨(R u39 Z1989 39),Z6536,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3031 124),Z7558,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4535,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1412,Z5707,Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z6723,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,(R (R Z7716 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z794 16),(R Z4820 u72 72),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1531 93),Z6084,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z7011,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3980 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5088,Z1108,Z1108⟩,⟨Z1830,Z6414,Z1830,Z1830⟩,⟨(R u56 Z2841 56),(R (R Z7346 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z365,Z4316,Z365,Z365⟩,⟨(R u93 Z1281 93),Z5508,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z2067 102),(R (R Z6574 u44 44) u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3096 124),(R Z7604 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z565,Z4675,Z565,Z565⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5846,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2330 45),(R Z6778 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z907 u20 20),(R Z4844 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6128,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2553 113),Z7099,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z972 84),(R Z4893 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1656 u80 80),(R (R Z6208 u44 44) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2612 113),Z7150,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4031 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1147,Z5142,Z1147,Z1147⟩,⟨(R Z1870 u108 108),Z6460,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2939 113),Z7491,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z471,Z4418,Z471,Z471⟩,⟨Z1348,Z5575,Z1348,Z1348⟩,⟨(R Z2183 u108 108),Z6620,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3206,(R (R Z7660 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4749 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z6004 u44 44) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R (R Z6865 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3493,(R Z7793 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1029 84),Z4961,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1737 u38 38),Z6262,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2714 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4095,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1182,Z5424,Z1182,Z1182⟩,⟨(R u102 Z1968 102),Z6496,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2997,(R (R Z7532 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z499,Z4476,Z499,Z499⟩,⟨Z1374,Z5633,Z1374,Z1374⟩,⟨Z2234,Z6660,Z2234,Z2234⟩,⟨Z3263,(R (R Z7690 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R Z4802 u72 72),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1503 29),Z6054,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),(R Z6970 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3542,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1057 29),Z5006,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1812 u103 103),Z6368,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7309,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4162,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u56 Z1211 56),Z5459,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z6543 u44 44) u108 108),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u124 Z3035 124),Z7578,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z536,Z4550,Z536,Z536⟩,⟨Z1419,Z5732,Z1419,Z1419⟩,⟨(R u109 Z2317 109),(R (R Z6741 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3321,(R (R Z7734 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u16 Z803 16),(R Z4826 u72 72),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1535 93),Z6092,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩⟩,⟨⟨⟨Z141,(R Z3994 u72 72),Z141,Z141⟩,⟨Z1117,Z5097,Z1117,Z1117⟩,⟨(R Z1840 u44 44),(R (R Z6422 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u56 Z2847 56),(R (R Z7355 u44 44) u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u16 Z370 16),Z4327,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1304,Z5516,Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z6580,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7613 u44 44) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4703,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 Z1452 124),Z5868,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2336 45),Z6821,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3395,(R Z7762 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R u84 Z924 84),(R Z4852 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1590 93),Z6136,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),Z7110,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28000 ok28000)
