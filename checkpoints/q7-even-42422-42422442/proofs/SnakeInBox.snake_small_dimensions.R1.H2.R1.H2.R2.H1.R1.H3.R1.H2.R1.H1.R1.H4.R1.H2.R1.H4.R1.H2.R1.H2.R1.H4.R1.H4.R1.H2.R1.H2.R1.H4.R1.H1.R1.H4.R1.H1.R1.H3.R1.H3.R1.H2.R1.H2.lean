import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s41188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 7674737338654227218470) (lf 57349)) (node (lf 11342766217) (lf 1080959575597277230) (lf 11342766217) (lf 11342766217)) (node (lf 57729259986953) (lf 8264961094718503436332) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 7969741112153366380552) (lf 7986864231) (lf 7986864231))) (node (node (lf 2751537159) (lf 3547567) (lf 1153055658179723332) (lf 2751537159)) (node (lf 11745419407) (lf 1008923970718318659) (lf 11745419407) (lf 11745419407)) (node (lf 16040730767) (lf 8855446061760190873654) (lf 16040730767) (lf 16040730767)) (node (lf 8389500973) (lf 8560027917512914272268) (lf 8389500973) (lf 8389500973))) (node (node (lf 10035389073414974177288) (lf 3375481) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11437512780695877238806) (lf 900818886352863248) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151126) (lf 1130533258238197772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952557) (lf 9076861011850404134926) (lf 17248952557) (lf 17248952557))) (node (node (lf 12751913102) (lf 810733699330375708) (lf 12751913102) (lf 12751913102)) (node (lf 12684992669) (lf 963856087936139292) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 1130517868967493702) (lf 8523620447) (lf 8523620447)) (node (lf 7852597337) (lf 1153035863883120662) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1335443) (lf 3391763) (lf 140750643200068) (lf 1335443)) (node (lf 3154485291) (lf 1135006073083625524) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 7379508373079091216430) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 8560172030501967134728) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3440973) (lf 1153056757825585222) (lf 1006739467)) (node (lf 3691421747) (lf 1144037461594194016) (lf 3691421747) (lf 3691421747)) (node (lf 7583965201) (lf 1135039055815114816) (lf 7583965201) (lf 7583965201)) (node (lf 62129856929839) (lf 7674728317161321299980) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3557007381) (lf 3383707) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925158) (lf 131948912050192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1130533258775068692) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 882806691967041556) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274378863047984037892) (lf 1080953531236483100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2089151) (lf 9298239962830412316700) (lf 2089151) (lf 2089151)) (node (lf 1153045214430691536) (lf 1130537661385048152) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 14020088513050675347516) (lf 891813892295540772) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 1098997068683182168) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 109962102112320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906121) (lf 9371846805035894243374) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 8560262102494514708488) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1946296333) (lf 3473761) (lf 8707908156658962727000) (lf 1946296333)) (node (lf 11363464594523139899412) (lf 900805692213133328) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 8781623033578455236620) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044238822162438) (lf 98960543219728) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516147) (lf 1144046255204073488) (lf 516147) (lf 516147)) (node (lf 761939) (lf 138001058676774) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 1153040261795479572) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368103) (lf 1134999476013858856) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 7379517376979811090472) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 140754334679156) (lf 1925315) (lf 1925315)) (node (lf 115457101795695841518534718) (lf 1153029267752779812) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 8560181070686570725444) (lf 2617434119)) (node (lf 130304812884133) (lf 138551552344128) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315529797) (lf 8265042163909842763828) (lf 7315529797) (lf 7315529797)) (node (lf 15772246187) (lf 828740406157099020) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961448974183116652550) (lf 3162479) (lf 9076897092324469669996) (lf 9961448974183116652550)) (node (lf 134702859460757) (lf 900814488306286608) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443285653) (lf 1130534357481406472) (lf 16443285653) (lf 16443285653)) (node (lf 62129722695761) (lf 7969732108252646506510) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 237595) (lf 123158389325840) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 9371720694350722990108) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 138004548485228) (lf 2056395) (lf 2056395)) (node (lf 140204310421719) (lf 1153011674626949142) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6715398561535624495238) (lf 1080958476085649452) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512007) (lf 9371909852132142661672) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 1153002877594271752) (lf 15906709733) (lf 15906709733)) (node (lf 1157564759124345056) (lf 8707836070477622345764) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 8560262118987189125158) (lf 1106053)) (node (lf 128104447402121) (lf 819754099167117364) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 1080958476085624876) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 882806691161735176) (lf 7986798631) (lf 7986798631))) (node (node (lf 4899086345) (lf 3342661) (lf 9002947965552190685254) (lf 4899086345)) (node (lf 131403384938639) (lf 1135024762163740739) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 963880277192015936) (lf 16040648847) (lf 16040648847)) (node (lf 139104127639725) (lf 1153011673955860492) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 1135006070465789968) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 138001058480142) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175145169) (lf 1153003977911222292) (lf 16175145169) (lf 16175145169))) (node (node (lf 319523) (lf 85766403784732) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 1144000075715313692) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1130534361642156102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 206715971502168) (lf 1153056754604359702) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 872488965) (lf 3408153) (lf 1107994372333289542) (lf 872488965)) (node (lf 11745468587) (lf 100066497396790) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 7896026214343152943150) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161893) (lf 7969885227341442498568) (lf 7584161893) (lf 7584161893))) (node (node (lf 11476770955) (lf 3277139) (lf 9002983999846767853648) (lf 11476770955)) (node (lf 7717969971) (lf 1135039055815114819) (lf 7717969971) (lf 7717969971)) (node (lf 15101206729) (lf 8855446071655795523656) (lf 15101206729) (lf 15101206729)) (node (lf 69826438324271) (lf 7674737324360576057356) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147925139) (lf 3506559) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 1008916274136809488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 140754333909014) (lf 5973401673) (lf 5973401673)) (node (lf 8389566579) (lf 140749837598740) (lf 8389566579) (lf 8389566579))) (node (node (lf 125905692598437) (lf 1135014318951071772) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028284) (lf 7379472340983537303592) (lf 175926223028284) (lf 175926223028284)) (node (lf 827427) (lf 1130534363923857512) (lf 827427) (lf 827427)) (node (lf 141304224653501) (lf 1062950678135930916) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074183301) (lf 3260711) (lf 1099005864776204392) (lf 11074183301)) (node (lf 11611234445) (lf 117653516083264) (lf 11611234445) (lf 11611234445)) (node (lf 8560262138234951729288) (lf 8855446057362144362542) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 1153040260990173192) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3020136461) (lf 3162467) (lf 9076861052532334362712) (lf 3020136461)) (node (lf 101716973740197) (lf 1134992876326060048) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564352149) (lf 1130481580922486792) (lf 14564352149) (lf 14564352149)) (node (lf 17114718443) (lf 1153049057351761932) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159239) (lf 4295254032) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 7379454319987958022172) (lf 417835) (lf 417835)) (node (lf 778323) (lf 1130522264866586662) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 1153052356423565332) (lf 2023543) (lf 2023543))) (node (node (lf 88858040197222780681601030) (lf 810742495423397932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369543813) (lf 900812289283194920) (lf 15369543813) (lf 15369543813)) (node (lf 8929278100447367282850) (lf 7969624018563054534664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153061709118619886) (lf 8707755005684329529380) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 8707800059272789360708) (lf 10134560903)) (node (lf 61026049810471) (lf 139651063988288) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315431437) (lf 9371954894725486215220) (lf 7315431437) (lf 7315431437)) (node (lf 7584194667) (lf 7305577262904345001996) (lf 7584194667) (lf 7584194667))) (node (node (lf 1215997189164187654) (lf 3309935) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857885867424759956) (lf 1135001672419213328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070428668052) (lf 140754333794312) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 132507192107241) (lf 9076536752677232869390) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478020865789331144716) (lf 138549404860432) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 9371729701549977747484) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 138005219573878) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323383) (lf 972878684648833046) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8486322024707295297670) (lf 1144008871808360492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 9372080988917983051816) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 7969669054559328321544) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 1153049058962374692) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1153049059096592422) (lf 1597573)) (node (lf 101716168319113) (lf 107214463828020) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852041) (lf 9371846803936382615596) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 1044936277747367944) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111943) (lf 3260743) (lf 8707836089169320017990) (lf 110512261111943)) (node (lf 16174669993) (lf 1080987063388209187) (lf 16174669993) (lf 16174669993)) (node (lf 130855843971214) (lf 1144024264971190336) (lf 130855843971214) (lf 130855843971214)) (node (lf 139104127590573) (lf 882806691430170636) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 963870381587218448) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 140754333843470) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913395) (lf 7305649324896429572116) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400995) (lf 900827138327379996) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 9298059818845317169180) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 1130522267685158992) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1007731) (lf 7674593222366639472676) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 1062963873617641552) (lf 1409392645)) (node (lf 15772016811) (lf 1008906383028650038) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 963865983540789294) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 9076689871766028861448) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624500363) (lf 3490135) (lf 9003056057440805912656) (lf 13624500363)) (node (lf 12282388627) (lf 1144052854756982908) (lf 12282388627) (lf 12282388627)) (node (lf 131956429430984) (lf 9372026963314640552008) (lf 131956429430984) (lf 131956429430984)) (node (lf 13503521126143666995246) (lf 7969930265536739541004) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12147925125) (lf 107212852920336) (lf 12147925125) (lf 12147925125)) (node (lf 101717040857256) (lf 1008923970718318608) (lf 101717040857256) (lf 101717040857256)) (node (lf 794713) (lf 1130512369127571492) (lf 794713) (lf 794713)) (node (lf 8389566517) (lf 7674737328758622568468) (lf 8389566517) (lf 8389566517))) (node (node (lf 99517413499013) (lf 92369916002344) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 7379481348182792060968) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1130534364192292972) (lf 1990885) (lf 1990885)) (node (lf 9445872513899808129212) (lf 140749837729828) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1105927) (lf 3457321) (lf 140753327554668) (lf 1105927)) (node (lf 130303739125901) (lf 123151745310784) (lf 130303739125901) (lf 130303739125901)) (node (lf 876619) (lf 819754092523339828) (lf 876619) (lf 876619)) (node (lf 7449976939) (lf 1153049057083326472) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 3309923) (lf 1153056759033544792) (lf 774704907278172292)) (node (lf 134702322573461) (lf 900812289282998288) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832836805) (lf 1130494775062216712) (lf 14832836805) (lf 14832836805)) (node (lf 140203773452463) (lf 1153052355886694412) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675913) (lf 109955995164688) (lf 1543675913) (lf 1543675913)) (node (lf 1548467) (lf 6641602571436743295004) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1130537658029604902) (lf 680011) (lf 680011)) (node (lf 8523800679) (lf 7231862349700968775702) (lf 8523800679) (lf 8523800679))) (node (node (lf 88859811120685952352403462) (lf 94562496806956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47833655336967) (lf 1134999473396121640) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258181) (lf 828740405888663560) (lf 7047258181) (lf 7047258181)) (node (lf 1148555360443678910) (lf 7969930278730879074340) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 8707836088069808390212) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 1080973869248479299) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249124504285802479628) (lf 1008906378532094006) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 68727060930661) (lf 6051207673089068548108) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745222791) (lf 3441009) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 95661806960656) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 1130494775330652172) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192074449) (lf 140749837549582) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537312397) (lf 139646432993296) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 8855247889082935050268) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 1130517868833275972) (lf 8389369885) (lf 8389369885)) (node (lf 1144050111280365750) (lf 1153029266813255702) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 57727112241161) (lf 107214061174830) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 8264925065921484406828) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 828752500516749320) (lf 16443547813) (lf 16443547813)) (node (lf 3260675) (lf 1153055656032239652) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 936856486981271620) (lf 1597575)) (node (lf 15637749897) (lf 1008905283517022260) (lf 15637749897) (lf 15637749897)) (node (lf 99135754527527676485861384) (lf 9298167914032467279916) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 140749837500424) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 3457353) (lf 1153049061244076102) (lf 900812293645844612)) (node (lf 16107552940) (lf 1135030262339436640) (lf 16107552940) (lf 16107552940)) (node (lf 7583965257) (lf 1144031961552699456) (lf 7583965257) (lf 7583965257)) (node (lf 1135039063399415980) (lf 1062950676525318156) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 945853788350218387) (lf 3473789) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968418967) (lf 1144014369366392848) (lf 135801968418967) (lf 135801968418967)) (node (lf 972895731106496662) (lf 1130511268542185492) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577896691) (lf 8781388850795878055956) (lf 16577896691) (lf 16577896691))) (node (node (lf 29140078338053) (lf 963877533110681628) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564855) (lf 9298122869240100470812) (lf 1564855) (lf 1564855)) (node (lf 141302345441489) (lf 1130538760359821392) (lf 141302345441489) (lf 141302345441489)) (node (lf 2056435) (lf 9002758795676143108132) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 140751448506448) (lf 4630814725)) (node (lf 59926403964965) (lf 1135007172595253302) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 1144009971319963694) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 8707800026287440527368) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1140957195) (lf 3318163) (lf 9076861048134287851600) (lf 1140957195)) (node (lf 29140480991253) (lf 774704900767711248) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761491) (lf 9371954913417183887446) (lf 1761491) (lf 1761491)) (node (lf 16175194347) (lf 9076734909961325903884) (lf 16175194347) (lf 16175194347))) (node (node (lf 5838659603) (lf 95668450738192) (lf 5838659603) (lf 5838659603)) (node (lf 499763) (lf 1080987063388209168) (lf 499763) (lf 499763)) (node (lf 123709622509769) (lf 1130534359360454692) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549875) (lf 8560226080294565445652) (lf 16980549875) (lf 16980549875))) (node (node (lf 8412526040113757855906) (lf 963877533915988008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 810740296198815784) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1130537662861443182) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529118) (lf 8560172045895129923620) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 140753864425588) (lf 4764803079)) (node (lf 12684992653) (lf 131954482479168) (lf 12684992653) (lf 12684992653)) (node (lf 7315529803) (lf 1008905279020466228) (lf 7315529803) (lf 7315529803)) (node (lf 15906726091) (lf 1153052355618258952) (lf 15906726091) (lf 15906726091))) (node (node (lf 94568470126724) (lf 3309929) (lf 1153051262549065832) (lf 94568470126724)) (node (lf 101716973625493) (lf 1144006672784883728) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564237461) (lf 1130517864806744072) (lf 14564237461) (lf 14564237461)) (node (lf 1974385) (lf 828752500919402510) (lf 1974385) (lf 1974385))) (node (node (lf 153933104447496) (lf 117653516083216) (lf 153933104447496) (lf 153933104447496)) (node (lf 1564843) (lf 7895981168451274506268) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 138001998348358) (lf 1810635) (lf 1810635)) (node (lf 7986667575) (lf 8707601875600417259542) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005875314855) (lf 1008900885470511148) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 8855337967672552390696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 7305577260705321746440) (lf 7315693605) (lf 7315693605)) (node (lf 141304224686305) (lf 9002947946860493013028) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 9003056050843736145988) (lf 13356032135)) (node (lf 11745452199) (lf 1135017070347386952) (lf 11745452199) (lf 11745452199)) (node (lf 16040730827) (lf 8265042165009354391606) (lf 16040730827) (lf 16040730827)) (node (lf 7584194605) (lf 7231862344203410636812) (lf 7584194605) (lf 7584194605))) (node (node (lf 44531361898509) (lf 3359091) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633159703) (lf 1080959575597105168) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 1130511268005314572) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194321) (lf 1153035863346249742) (lf 16175194321) (lf 16175194321))) (node (node (lf 990895282651824268) (lf 878296495806578716) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8389107741) (lf 7896026204447548293148) (lf 8389107741) (lf 8389107741)) (node (lf 2072797) (lf 1130534361507938372) (lf 2072797) (lf 2072797)) (node (lf 9372058511608756486326) (lf 7969930271034297679894) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1333122667058069512) (lf 1008901980485435427) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57729796874311) (lf 8264952087519248678956) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 8707601867903835865096) (lf 7449944167) (lf 7449944167)) (node (lf 3416479) (lf 1062950678270148646) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 7969930279830390702118) (lf 90117)) (node (lf 15637749927) (lf 1135002774548742190) (lf 15637749927) (lf 15637749927)) (node (lf 48933703852101) (lf 900814488306450476) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 8560036922513145774088) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140924421) (lf 3178821) (lf 7969930297422576746566) (lf 1140924421)) (node (lf 16040452263) (lf 1080981565829988419) (lf 16040452263) (lf 16040452263)) (node (lf 16040681671) (lf 9298167919530025418806) (lf 16040681671) (lf 16040681671)) (node (lf 110016824881924623630630956) (lf 8781388846397831544844) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1225023080250851340) (lf 3408249) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11437512784544503480342) (lf 963869282075574288) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511405016791359471638) (lf 140754333827084) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175177937) (lf 1153052356020912142) (lf 16175177937) (lf 16175177937))) (node (node (lf 1843357) (lf 819744752848519196) (lf 1843357) (lf 1843357)) (node (lf 16980091053) (lf 1008892084880932892) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1130522267014070342) (lf 8523604055) (lf 8523604055)) (node (lf 206716105818216) (lf 1153040261929697302) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 1597587) (lf 3277077) (lf 936857586492899398) (lf 1597587)) (node (lf 3020251147) (lf 1135006070465912884) (lf 3020251147) (lf 3020251147)) (node (lf 119311039013063) (lf 8264952088618760306734) (lf 119311039013063) (lf 119311039013063)) (node (lf 1908841) (lf 8707745983091911983112) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3457357) (lf 8560262142076933308496) (lf 2885804043)) (node (lf 3557187603) (lf 1144037459110920259) (lf 3557187603) (lf 3557187603)) (node (lf 53331750363153) (lf 1144046255204073536) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574823) (lf 7969876222341210996748) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182836931262867980292) (lf 3408255) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 138546787123216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 140754333892628) (lf 6510288983) (lf 6510288983)) (node (lf 16309182643) (lf 936849887495585812) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274414891845003001860) (lf 1080949679992627228) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223028284) (lf 9372026939125384740892) (lf 175926223028284) (lf 175926223028284)) (node (lf 843877) (lf 1130538760896692312) (lf 843877) (lf 843877)) (node (lf 14020088513050675216444) (lf 936849888569327652) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 1108004267937939544) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 109955995164736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262142083443769540) (lf 8265105211006091182126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461640) (lf 8707836055084459556872) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3020038157) (lf 3490145) (lf 9003056061838852423768) (lf 3020038157)) (node (lf 11363716799950764785700) (lf 963856087935844368) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16309182611) (lf 137997836312584) (lf 16309182611) (lf 16309182611)) (node (lf 17114734831) (lf 9076770938758344933388) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282159251) (lf 107214463729680) (lf 12282159251) (lf 12282159251)) (node (lf 516139) (lf 1144052852273938448) (lf 516139) (lf 516139)) (node (lf 761931) (lf 1130511269750145062) (lf 761931) (lf 761931)) (node (lf 16980549813) (lf 8707908119275567382548) (lf 16980549813) (lf 16980549813))) (node (node (lf 30239724216359) (lf 1144006675268616232) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369576645) (lf 7896026211044618059816) (lf 15369576645) (lf 15369576645)) (node (lf 1925283) (lf 140754334695542) (lf 1925283) (lf 1925283)) (node (lf 141304358953199) (lf 7674737337554715590692) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 1153030369411907652) (lf 4764917767)) (node (lf 130303739076749) (lf 139646432968739) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436383245) (lf 8265105214304626065460) (lf 5436383245) (lf 5436383245)) (node (lf 9224444023324234301610) (lf 7969633027961332547596) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1215980696489771014) (lf 3211631) (lf 1153056760375722092) (lf 1215980696489771014)) (node (lf 134702322458773) (lf 963864884028997648) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269854691524) (lf 1130537656016338952) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1657386792662171728) (lf 8560027918612425900046) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 221203) (lf 131948912074768) (lf 221203) (lf 221203)) (node (lf 1126004373065187498) (lf 783712101364776988) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 137453719142602) (lf 138004682702958) (lf 137453719142602) (lf 137453719142602)) (node (lf 140204310421687) (lf 828753600967917590) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8486322024707362447522) (lf 1080971124496269356) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023060679) (lf 8855446054063609479208) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 828744803935240200) (lf 16443580645) (lf 16443580645)) (node (lf 141304291786976) (lf 8781623046772594769956) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 8707836071577133973542) (lf 1138821)) (node (lf 12416524453) (lf 819754092724666420) (lf 12416524453) (lf 12416524453)) (node (lf 48933166948361) (lf 1135001672419377196) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 891813890416492552) (lf 6912794663) (lf 6912794663))) (node (node (lf 40134926016521) (lf 3162439) (lf 9076734941847163109446) (lf 40134926016521)) (node (lf 8781505959233624260750) (lf 1144031964036055126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855844004038) (lf 1008916274136809536) (lf 130855844004038) (lf 130855844004038)) (node (lf 139104396091621) (lf 828753600296828940) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 1144013269854748688) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 1130511268139532302) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248952529) (lf 6125057704176870785044) (lf 17248952529) (lf 17248952529))) (node (node (lf 417827) (lf 107212853215260) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 7896107269240841109532) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 1130537660177088582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056315) (lf 828753601907441700) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 140750777417798) (lf 1409359877)) (node (lf 11611234443) (lf 100060054945846) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 8264961095818015064110) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258153) (lf 8560181037701221892104) (lf 7047258153) (lf 7047258153))) (node (node (lf 13624254603) (lf 3359063) (lf 9076770976141740277840) (lf 13624254603)) (node (lf 12282405043) (lf 1144046257687216240) (lf 12282405043) (lf 12282405043)) (node (lf 16174948553) (lf 9298167929425630068808) (lf 16174948553) (lf 16174948553)) (node (lf 69826438291503) (lf 7969885229540465754124) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626117) (lf 3539327) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107974313) (lf 1080973869248479248) (lf 101717107974313) (lf 101717107974313)) (node (lf 729175) (lf 1130494776941264932) (lf 729175) (lf 729175)) (node (lf 7852679221) (lf 8560172037099036901396) (lf 7852679221) (lf 7852679221))) (node (node (lf 99517145063557) (lf 1144003926019784732) (lf 99517145063557) (lf 99517145063557)) (node (lf 21475369022) (lf 8264916056523206393896) (lf 21475369022) (lf 21475369022)) (node (lf 106994141370981130044981282) (lf 1130537662458789992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 1071957877390688292) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 1108013064030961768) (lf 13221666949)) (node (lf 15906218155) (lf 117660831105088) (lf 15906218155) (lf 15906218155)) (node (lf 8560262142083443769480) (lf 9298167915131978907694) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110232232) (lf 8707908112678497615880) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 80999653353768227677749252) (lf 3195235) (lf 1153051261475323992) (lf 80999653353768227677749252)) (node (lf 101716973740181) (lf 1144000075715018768) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443400389) (lf 1130484879457419272) (lf 16443400389) (lf 16443400389)) (node (lf 140203773485231) (lf 9076861010750892507148) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642887) (lf 10939269136) (lf 14429642887) (lf 14429642887)) (node (lf 417819) (lf 7895963154052764991516) (lf 417819) (lf 417819)) (node (lf 778315) (lf 1130531060959739942) (lf 778315) (lf 778315)) (node (lf 8523800691) (lf 1153055654958497812) (lf 8523800691) (lf 8523800691))) (node (node (lf 88859811120685952419553314) (lf 819749701120606252) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1026930679425286276) (lf 963862685005905960) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 8559919828922833928200) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106302) (lf 9002902910864219226148) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 9002947964452679057476) (lf 11208302727)) (node (lf 34637770711055) (lf 963880284506996808) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285802479684) (lf 9372080995515052818484) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8389501035) (lf 7674512144379207122956) (lf 8389501035) (lf 8389501035))) (node (node (lf 11745222795) (lf 3342703) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 1144008871808172048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269451923604) (lf 666609718919331852) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303419363565) (lf 1153011674090078222) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10478164980977407000588) (lf 138546787147792) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575901) (lf 7379508363183486566428) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 17181376539) (lf 6510321693) (lf 6510321693)) (node (lf 140204310192311) (lf 1044936278686892054) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1384489) (lf 810743601377476654) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 783720897457799212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 8559964864919107715080) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 9076861023945032040484) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 9076861025044543668262) (lf 1138823)) (node (lf 128105521160357) (lf 963869287243235380) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 8265105209906579554348) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1062950676256882696) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111941) (lf 3293511) (lf 9076770970644182138950) (lf 110512261111941)) (node (lf 16174653609) (lf 1080987066810892384) (lf 16174653609) (lf 16174653609)) (node (lf 130855441318030) (lf 1008923970718318656) (lf 130855441318030) (lf 130855441318030)) (node (lf 1135039063399416036) (lf 936849886958714892) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1008906378532012048) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1130493676355878932) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852679219) (lf 7674584206371291693076) (lf 7852679219) (lf 7852679219))) (node (node (lf 1466531) (lf 963856087935901724) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 9371846795140289593372) (lf 8523341879) (lf 8523341879)) (node (lf 15101305049) (lf 1130531063778312272) (lf 15101305049) (lf 15101305049)) (node (lf 1007723) (lf 7969741127546529169444) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 1071971072872398928) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 1008906378532118582) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 1008901980485582894) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 1153030365385375752) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 909820592747806859) (lf 3359067) (lf 1153049061915164752) (lf 909820592747806859)) (node (lf 16308953267) (lf 1144052852273938499) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 9372081006510169096264) (lf 1728595) (lf 1728595)) (node (lf 13503584177088541540398) (lf 8560226075896518934540) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 810733704834072708) (lf 92369915805712) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416630952) (lf 1080981565829988368) (lf 12416630952) (lf 12416630952)) (node (lf 729161) (lf 1130517866685792292) (lf 729161) (lf 729161)) (node (lf 7852564533) (lf 8560181044298291658772) (lf 7852564533) (lf 7852564533))) (node (node (lf 125906229502117) (lf 107213658521640) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 8264925063722461151272) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1130537662727225452) (lf 1876163) (lf 1876163)) (node (lf 9335178535360133824700) (lf 7305793448880598712356) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1006706695) (lf 3375405) (lf 1108016362565845102) (lf 1006706695)) (node (lf 12684992677) (lf 123158389325888) (lf 12684992677) (lf 12684992677)) (node (lf 1925323) (lf 8264961099116549947444) (lf 1925323) (lf 1925323)) (node (lf 7449960491) (lf 9003074032256896827400) (lf 7449960491) (lf 7449960491))) (node (node (lf 85771370446980) (lf 3342691) (lf 8781713156148537688168) (lf 85771370446980)) (node (lf 103916265447589) (lf 963862685005709328) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443482329) (lf 138001058430984) (lf 16443482329) (lf 16443482329)) (node (lf 16040911023) (lf 6051198666989325418510) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972877333) (lf 109964249595920) (lf 5972877333) (lf 5972877333)) (node (lf 1548459) (lf 6715389547731715719196) (lf 1548459) (lf 1548459)) (node (lf 679963) (lf 1130538757541249062) (lf 679963) (lf 679963)) (node (lf 8523800663) (lf 7305649325995941199894) (lf 8523800663) (lf 8523800663))) (node (node (lf 100617059377319) (lf 107213926957100) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504451858498) (lf 1144006672785080360) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258149) (lf 7969633025762309292040) (lf 7047258149) (lf 7047258149)) (node (lf 141304359002353) (lf 8560226089090658467876) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 9002983993249698086980) (lf 13355835527)) (node (lf 11142328842320922066958) (lf 1080973874818842696) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12249124504285399777292) (lf 1080963973643763766) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7584194661) (lf 828744804203675660) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171591) (lf 3457393) (lf 1171591) (lf 1171591)) (node (lf 30239992635415) (lf 900815587817930768) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 101164465217548) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194345) (lf 7969885230639977381902) (lf 16175194345) (lf 16175194345))) (node (node (lf 12684861589) (lf 139651063988240) (lf 12684861589) (lf 12684861589)) (node (lf 8389107765) (lf 9371756723147742019612) (lf 8389107765) (lf 8389107765)) (node (lf 1843421) (lf 1130522266879852612) (lf 1843421) (lf 1843421)) (node (lf 1144050111280234678) (lf 7674737329858134196246) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 57727112224777) (lf 900827139535339566) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 9371729710346070769708) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 936849888703545382) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 972885284000301124) (lf 1204363)) (node (lf 128105521160329) (lf 1008905279020490804) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 9371954890327439704108) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 7305793433487435923464) (lf 16577781959) (lf 16577781959))) (node (node (lf 900812293645844612) (lf 3490121) (lf 9076861042636729712710) (lf 900812293645844612)) (node (lf 16107552936) (lf 1135030259721961539) (lf 16107552936) (lf 16107552936)) (node (lf 5436416017) (lf 1080987063388209216) (lf 5436416017) (lf 5436416017)) (node (lf 1135037413930598572) (lf 1098979473544347660) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 109955995140112) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270019068054) (lf 1130512368053829652) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443662547) (lf 9076536755975767752724) (lf 16443662547) (lf 16443662547))) (node (node (lf 55528894341157) (lf 1008895937198424092) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325175) (lf 9371909845535072895004) (lf 17114325175) (lf 17114325175)) (node (lf 15101272273) (lf 140754334384208) (lf 15101272273) (lf 15101272273)) (node (lf 2056427) (lf 9076545771971115532324) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 1044953873154637912) (lf 9463472261)) (node (lf 59926403915789) (lf 1135007169977540662) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 8265042160611307880494) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 9002947931467330224136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1946263563) (lf 3375457) (lf 1153051260938453072) (lf 1946263563)) (node (lf 64324987412517) (lf 783712100156669968) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 9372026971011221946454) (lf 1990867) (lf 1990867)) (node (lf 132507192090799) (lf 1153035863212032012) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3691175943) (lf 95662008287248) (lf 3691175943) (lf 3691175943)) (node (lf 499755) (lf 1135030259721961488) (lf 499755) (lf 499755)) (node (lf 15101272265) (lf 1130537657895387172) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576181) (lf 8707800032884510294036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8412490009117514285188) (lf 1008898686447255592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 7379508369780556333096) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1130538762373087342) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529086) (lf 8781532974780047196196) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1543626759) (lf 3506477) (lf 140753998643318) (lf 1543626759)) (node (lf 15906349229) (lf 138546787123235) (lf 15906349229) (lf 15906349229)) (node (lf 5436432397) (lf 1080962874132135988) (lf 5436432397) (lf 5436432397)) (node (lf 15906726059) (lf 1153055654153191432) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3342697) (lf 1153055660595642472) (lf 1171471)) (node (lf 134702591025317) (lf 810742494416699408) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449493) (lf 1130522262853320712) (lf 16443449493) (lf 16443449493)) (node (lf 62129856946281) (lf 7231862345302922264590) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 153937533648916) (lf 117660831105040) (lf 153937533648916) (lf 153937533648916)) (node (lf 2056383) (lf 8264916049926136627228) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 138002669437008) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 8781388851895389683734) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100617059360903) (lf 1008900880973979692) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 9298059825442386935848) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 7674512142180183867400) (lf 7852564549) (lf 7852564549)) (node (lf 1157564759124345056) (lf 9076734923155465437220) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 1153049061109858372) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 1144024264971190339) (lf 11745452175) (lf 11745452175)) (node (lf 14027415695) (lf 9298059833138968330294) (lf 14027415695) (lf 14027415695)) (node (lf 8389501029) (lf 7305649320498383061004) (lf 8389501029) (lf 8389501029))) (node (node (lf 44531361898505) (lf 3178869) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437260579116744491030) (lf 1135002771930857488) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426780905495) (lf 1130512367516958732) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347177) (lf 8707836058382994440206) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237135) (lf 783715955829489692) (lf 1237135) (lf 1237135)) (node (lf 12685058221) (lf 8855256896282189807644) (lf 12685058221) (lf 12685058221)) (node (lf 1810589) (lf 1130537660042870852) (lf 1810589) (lf 1810589)) (node (lf 7986913385) (lf 8560226081394077073430) (lf 7986913385) (lf 7986913385))) (node (node (lf 11342766245) (lf 1008901984982138926) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453641) (lf 9297969755648862617644) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1153011673687425032) (lf 7986815079) (lf 7986815079)) (node (lf 3449251) (lf 1071957877524906022) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548871) (lf 3178761) (lf 8707800042780114944038) (lf 548871)) (node (lf 101716168335497) (lf 1144009973803499566) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 963864884029161516) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 8707610875103090622472) (lf 7449927719) (lf 7449927719))) (node (node (lf 2751537157) (lf 3195205) (lf 8560226107782356140102) (lf 2751537157)) (node (lf 16040452239) (lf 1080981571400237142) (lf 16040452239) (lf 16040452239)) (node (lf 13624729743) (lf 9371954895824997842998) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091627) (lf 9002749775282748817420) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1225023080250851336) (lf 3424633) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101717107957927) (lf 1008905279020367888) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 1130493675953225742) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303419314385) (lf 828744804740546580) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1835164) (lf 819740898585133084) (lf 1835164) (lf 1835164)) (node (lf 16980091037) (lf 1080949679992602652) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 1130531063107223622) (lf 1843297) (lf 1843297)) (node (lf 206716105818200) (lf 1153049058022850582) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 7158066364012550996100) (lf 3277079) (lf 972886383511928902) (lf 7158066364012550996100)) (node (lf 7181017131) (lf 1144013272338382900) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 9371756733043346669614) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161895) (lf 1153029265873731592) (lf 7584161895) (lf 7584161895))) (node (node (lf 80396297311661228071944203) (lf 3490125) (lf 8707836094666878156880) (lf 80396297311661228071944203)) (node (lf 7717953587) (lf 1144037463741677664) (lf 7717953587) (lf 7717953587)) (node (lf 62127843385361) (lf 1144052852273938496) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856897071) (lf 8560172032700990390284) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626131) (lf 3441023) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 139646432968720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288983) (lf 138001058545686) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 972878684514615316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274414894044026257412) (lf 1134996726765027356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 9372080982320913285148) (lf 175926223028284) (lf 175926223028284)) (node (lf 876645) (lf 140754334449752) (lf 876645) (lf 876645)) (node (lf 14020088513050138345532) (lf 972878685588357156) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 140751985377368) (lf 11074117765)) (node (lf 11068532865973856010252) (lf 109964249595968) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7969930299079227113608) (lf 8855401021365870575662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461608) (lf 8781623031379431981064) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1946263557) (lf 3514795) (lf 9076843038133824847960) (lf 1946263557)) (node (lf 11363716799950764785684) (lf 1008892084880637968) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14564352197) (lf 138004682096667) (lf 14564352197) (lf 14564352197)) (node (lf 140203907735727) (lf 1153040261258608652) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642899) (lf 100066497314832) (lf 14429642899) (lf 14429642899)) (node (lf 516123) (lf 6346436651858344083484) (lf 516123) (lf 516123)) (node (lf 1007709) (lf 1130512369261789222) (lf 1007709) (lf 1007709)) (node (lf 16443547829) (lf 1153049057888632852) (lf 16443547829) (lf 16443547829))) (node (node (lf 30239724199943) (lf 1144021519011135528) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490495621) (lf 8264961092519480180776) (lf 13490495621) (lf 13490495621)) (node (lf 1990851) (lf 828739306377019400) (lf 1990851) (lf 1990851)) (node (lf 141304358953151) (lf 7969885242734605287460) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 7969930296323065118788) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 139648916504640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7315628113) (lf 8855446060660679245876) (lf 7315628113) (lf 7315628113)) (node (lf 1941613) (lf 6051198665889813790732) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 3244399) (lf 1153056760509939822) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 1008900880973791248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990910679371776148) (lf 1130538755527983112) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1657386792662138960) (lf 8707601871202370748430) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 221195) (lf 131954482479120) (lf 221195) (lf 221195)) (node (lf 1548349) (lf 7379481341585722294300) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 138005085356148) (lf 1810525) (lf 1810525)) (node (lf 135805995245751) (lf 891813891356016662) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8486285992611741450374) (lf 1135001675037114412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 9298167911833444024360) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 7305586267904576503816) (lf 15638241477) (lf 15638241477)) (node (lf 141304157569248) (lf 1153040262869221412) (lf 141304157569248) (lf 141304157569248))))) (node (node (node (node (lf 1204357) (lf 3358987) (lf 1153040263003439142) (lf 1204357)) (node (lf 11342749833) (lf 98966985769012) (lf 11342749833) (lf 11342749833)) (node (lf 57729259970569) (lf 1144008871808335916) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 936849886690279432) (lf 16040927463) (lf 16040927463))) (node (node (lf 4899282953) (lf 3211591) (lf 1153035867104346182) (lf 4899282953)) (node (lf 11745468585) (lf 1144031961552699459) (lf 11745468585) (lf 11745468585)) (node (lf 114362766901390) (lf 1080973869248479296) (lf 114362766901390) (lf 114362766901390)) (node (lf 132507057823917) (lf 7969741114352389636108) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015777091735) (lf 100059853537296) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 1130531059349127182) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818464107210014928) (lf 828752501322055700) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1351843) (lf 900809546141335580) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 8265042150715703230492) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 1130538759688732742) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1024123) (lf 7231871364596804927524) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 972891881070067792) (lf 2483101701)) (node (lf 15772000427) (lf 107214598045750) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 9371765740242601426990) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584161865) (lf 8707754990291166740488) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476787339) (lf 3408215) (lf 1153040265822011472) (lf 11476787339)) (node (lf 12148170899) (lf 1144046255204073539) (lf 12148170899) (lf 12148170899)) (node (lf 16175079633) (lf 9371954905720602493000) (lf 16175079633) (lf 16175079633)) (node (lf 13503584177088541573222) (lf 8560181039900245147660) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10537312389) (lf 89620666875920) (lf 10537312389) (lf 10537312389)) (node (lf 101717040857256) (lf 1135017065582231568) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510288969) (lf 138001058660388) (lf 6510288969) (lf 6510288969)) (node (lf 68727329415221) (lf 8781532965983954173972) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125906229469349) (lf 1144000075715338268) (lf 125906229469349) (lf 125906229469349)) (node (lf 21475369020) (lf 6715398561528040243240) (lf 21475369020) (lf 21475369020)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131228) (lf 1098979475154960420) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 140753059119208) (lf 13221798021)) (node (lf 95119232770189) (lf 123151745286179) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 9371954891426951331886) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992018976014504) (lf 9003056017858387312648) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 95118293049483) (lf 3228003) (lf 1153052360986968152) (lf 95118293049483)) (node (lf 134702591025331) (lf 774711497837576208) (lf 134702591025331) (lf 134702591025331)) (node (lf 14161584277) (lf 1130485978969063432) (lf 14161584277) (lf 14161584277)) (node (lf 16040943791) (lf 1153051256375050252) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429905047) (lf 4496818192) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558540946620442) (lf 9297915703657241051164) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007711) (lf 1130533259983028262) (lf 1007711) (lf 1007711)) (node (lf 7986896983) (lf 6125057705276382412822) (lf 7986896983) (lf 7986896983))) (node (node (lf 88859811084653856798556166) (lf 819749694678155308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1008898681950699560) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 9076428662987640897544) (lf 7315726437) (lf 7315726437)) (node (lf 1153061709118619838) (lf 9076689887159191650340) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 1153035866970128452) (lf 13355786375)) (node (lf 61026049777679) (lf 1008916274136809539) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094292082700) (lf 900819985864589366) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 68726792478765) (lf 7969660049559096819724) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171595) (lf 3375473) (lf 1171595) (lf 1171595)) (node (lf 9002857884217955877012) (lf 810743593928343568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269854576788) (lf 1130484879725854732) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16175194349) (lf 936849887092932622) (lf 16175194349) (lf 16175194349))) (node (node (lf 10478164998020038606868) (lf 138551552344080) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389140541) (lf 7896017197248293535772) (lf 8389140541) (lf 8389140541)) (node (lf 1024093) (lf 17181925560) (lf 1024093) (lf 1024093)) (node (lf 135805189939383) (lf 1107986673470193686) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 22542605918217) (lf 819750800632234030) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 7379481350381815316524) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 9076473698983914684424) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 1153051257985663012) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1153051258119880742) (lf 1204359)) (node (lf 12416524425) (lf 963869282075697204) (lf 12416524425) (lf 12416524425)) (node (lf 57730333745161) (lf 9371909854331165917228) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 1098979473275912200) (lf 16577847527) (lf 16577847527))) (node (node (lf 92368171745412) (lf 3342663) (lf 1153040265150922822) (lf 92368171745412)) (node (lf 11678351528) (lf 1080987063388209219) (lf 11678351528) (lf 11678351528)) (node (lf 1712209) (lf 1080981565829988416) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 972878683977744396) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1080963973643681808) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1130494775867523092) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896947) (lf 8560027921910960783380) (lf 7986896947) (lf 7986896947))) (node (node (lf 1351717) (lf 963859940924637212) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 8265105201110486532124) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 1130533262801600592) (lf 15101305041) (lf 15101305041)) (node (lf 2072827) (lf 8560036937906308562980) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 1098992670636671056) (lf 2483200005)) (node (lf 1417261) (lf 1080963977066709046) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 1080959575597252654) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 7969930263337716285448) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3391835) (lf 8781713142954398154832) (lf 1155085)) (node (lf 8929043885775664726162) (lf 1144052856904466556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839151123) (lf 8855446079352376918102) (lf 5839151123) (lf 5839151123)) (node (lf 13503584176538450182190) (lf 8707800028486463782924) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1237015) (lf 94568939094032) (lf 1237015) (lf 1237015)) (node (lf 12416614568) (lf 1135024762163740688) (lf 12416614568) (lf 12416614568)) (node (lf 15101272279) (lf 1130531060825522212) (lf 15101272279) (lf 15101272279)) (node (lf 68727329300533) (lf 1153030366190682132) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 125906229436549) (lf 900812295390167080) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 9297942731852075089960) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1130538762238869612) (lf 1876131) (lf 1876131)) (node (lf 2089087) (lf 7674728330355460833316) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 140753461772398) (lf 1543577607)) (node (lf 11611185293) (lf 131952334995520) (lf 11611185293) (lf 11611185293)) (node (lf 1663115) (lf 900818886352961588) (lf 1663115) (lf 1663115)) (node (lf 109412288176133265261412394) (lf 9076861008551869251592) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 94567463469188) (lf 3178857) (lf 9003074085033454960744) (lf 94567463469188)) (node (lf 103916265447573) (lf 1008898681950502928) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832836757) (lf 1130511267736879112) (lf 14832836757) (lf 14832836757)) (node (lf 17114718383) (lf 1153002877996924942) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972877321) (lf 117653515821072) (lf 5972877321) (lf 5972877321)) (node (lf 2056381) (lf 774704902110019612) (lf 2056381) (lf 2056381)) (node (lf 104576584825608356753915930) (lf 140754334040102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800631) (lf 7674584207470803320854) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005338443943) (lf 963864889196724268) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027664485213765386246) (lf 7896107275837910876200) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 1152999579059339272) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002337) (lf 8707800041680603316260) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 1153040265016705092) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 1135017068199903304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249124504285802430476) (lf 1135007169977516086) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8389533805) (lf 6125057699778824273932) (lf 8389533805) (lf 8389533805))) (node (node (lf 1433743) (lf 3482023) (lf 1433743) (lf 1433743)) (node (lf 65424633258023) (lf 963865983540641808) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254295) (lf 101164466003980) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363537) (lf 7969930266636251168782) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12684861581) (lf 774708756574732316) (lf 12684861581) (lf 12684861581)) (node (lf 4094009373) (lf 819740898383806492) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 1130531062973005892) (lf 16980386013) (lf 16980386013)) (node (lf 1112522164304265398) (lf 8560181045397803286550) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1333088032240467976) (lf 963865988708352046) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 40136939708425) (lf 810742495222071340) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 7969732104954111623176) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326211) (lf 972878685722574886) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335435) (lf 3490065) (lf 1044942878038360132) (lf 1335435)) (node (lf 8560118005452542083208) (lf 1008913530995081268) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125765) (lf 9372080991117006307372) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 7674728314962298044424) (lf 16577781927) (lf 16577781927))) (node (node (lf 109962438189190) (lf 3375437) (lf 1153051260267364422) (lf 109962438189190)) (node (lf 16107536552) (lf 1135030264486920288) (lf 16107536552) (lf 16107536552)) (node (lf 7584096337) (lf 1135030259721961536) (lf 7584096337) (lf 7584096337)) (node (lf 1135039063399366828) (lf 1107986672799105036) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1946329107) (lf 3539325) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 117653516058640) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270018969750) (lf 1130517865612050452) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16443662515) (lf 1153011674492731412) (lf 16443662515) (lf 16443662515))) (node (node (lf 88253503491431971867082756) (lf 1008892084880957468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 8855446047466539712540) (lf 1564847) (lf 1564847)) (node (lf 17248821465) (lf 1130531064315183192) (lf 17248821465) (lf 17248821465)) (node (lf 2072701) (lf 1153012775078117412) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 1062968271664152664) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 1144014371850010678) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013001) (lf 8855337970971087274030) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388457) (lf 9076734907762302648328) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3020005387) (lf 3408225) (lf 9076897076931306881104) (lf 3020005387)) (node (lf 64324987412501) (lf 810733698323546128) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 9298240000213807661152) (lf 1728659) (lf 1728659)) (node (lf 140203907735783) (lf 8560262104693537964044) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838659591) (lf 107214061027344) (lf 5838659591) (lf 5838659591)) (node (lf 499739) (lf 1144037459110920208) (lf 499739) (lf 499739)) (node (lf 123159866687688) (lf 1130538757407031332) (lf 123159866687688) (lf 123159866687688)) (node (lf 16443662517) (lf 8781587009179482718228) (lf 16443662517) (lf 16443662517))) (node (node (lf 8412526037914533249156) (lf 1008913530189774888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 8264952085320225423400) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 140754334629998) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902398014) (lf 9002893903664964468772) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 7674737355146901635140) (lf 2617368583)) (node (lf 15906218125) (lf 138549404860480) (lf 15906218125) (lf 15906218125)) (node (lf 7315480589) (lf 1135006070465888308) (lf 7315480589) (lf 7315480589)) (node (lf 16040943819) (lf 1153056753664835592) (lf 16040943819) (lf 16040943819))) (node (node (lf 25839664226315) (lf 3359083) (lf 1153056760107286632) (lf 25839664226315)) (node (lf 134702591025301) (lf 819749693805658128) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443482309) (lf 1130531058946473992) (lf 16443482309) (lf 16443482309)) (node (lf 62129856946257) (lf 7305649321597894688782) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 153937533648904) (lf 123156241842192) (lf 153937533648904) (lf 153937533648904)) (node (lf 1466539) (lf 8855211860285916020764) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 138003206307928) (lf 1728715) (lf 1728715)) (node (lf 65428660084791) (lf 9002749780780306956310) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 127005875364007) (lf 1008913530458210348) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 9371846801737359360040) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 7969660047360073564168) (lf 7852564517) (lf 7852564517)) (node (lf 141304291885296) (lf 1153035864822644772) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1122313) (lf 3506497) (lf 9076861041537218084932) (lf 1122313)) (node (lf 16040452267) (lf 1144024269602144328) (lf 16040452267) (lf 16040452267)) (node (lf 16040730823) (lf 9371846809433940754486) (lf 16040730823) (lf 16040730823)) (node (lf 68726792429613) (lf 7674584201973245181964) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44531361882121) (lf 3277173) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512784544503578662) (lf 1144009971319816208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 1130517865075179532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175177961) (lf 1153040261392826382) (lf 16175177961) (lf 16175177961))) (node (node (lf 1564823) (lf 783712101566103580) (lf 1564823) (lf 1564823)) (node (lf 12685058205) (lf 9371765730346996776988) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 1130538759554515012) (lf 16980353181) (lf 16980353181)) (node (lf 7986913369) (lf 8707800033984021921814) (lf 7986913369) (lf 7986913369))) (node (node (lf 101716168335525) (lf 1008901980485607470) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 9371756731943835041836) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 828753600028393480) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 1107986674543935526) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 1153035864956862502) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 1144009971319988270) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 1008900880973955116) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 1153012773199069192) (lf 7986798663) (lf 7986798663))) (node (node (lf 2751602697) (lf 3293509) (lf 8707800060372300988486) (lf 2751602697)) (node (lf 131403384971407) (lf 1135024764781297750) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 9372080996614564446262) (lf 16040681615) (lf 16040681615)) (node (lf 132507057873069) (lf 9076536751577721241612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1225023080250834952) (lf 3449251) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101717107957911) (lf 1080962874132037648) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 1130494775464869902) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248952553) (lf 7674521155976508391444) (lf 17248952553) (lf 17248952553))) (node (node (lf 303139) (lf 89620667170844) (lf 303139) (lf 303139)) (node (lf 1135011022027194524) (lf 1134992876326354972) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 12986944728738600517712) (lf 1130533262130511942) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 206716105719896) (lf 9076861016248450646038) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 1089541) (lf 3375385) (lf 1044943977549987910) (lf 1089541)) (node (lf 7181033515) (lf 1144013269854871604) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 819750793988456494) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274537) (lf 7674737322161552801800) (lf 7047274537) (lf 7047274537))) (node (node (lf 9597722763) (lf 3539277) (lf 8781623070961850581072) (lf 9597722763)) (node (lf 3691405331) (lf 1135039058432458864) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192721) (lf 8265105225299742343240) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574767) (lf 1153029266142167052) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537312403) (lf 3473791) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 963880277192015888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 1130531059885998102) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 1044936278552674324) (lf 2007157) (lf 2007157))) (node (node (lf 99517413531813) (lf 1134992876326379548) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028284) (lf 774711499179786280) (lf 175926223028284) (lf 175926223028284)) (node (lf 827459) (lf 1130533264412213352) (lf 827459) (lf 827459)) (node (lf 141304224719085) (lf 1044936279626416164) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3227943) (lf 1062977067757174888) (lf 13221601413)) (node (lf 11611234469) (lf 117658683621440) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 9371909855430677545006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 9076770936559321677832) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3020005381) (lf 3539297) (lf 1153049062452035672) (lf 3020005381)) (node (lf 11363716799950764670996) (lf 1080949679992307728) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16443449555) (lf 1130480481410842632) (lf 16443449555) (lf 16443449555)) (node (lf 16175194287) (lf 9076842996352382992396) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782145171) (lf 100060054863888) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007679) (lf 756690503600504860) (lf 1007679) (lf 1007679)) (node (lf 761883) (lf 1130517866820010022) (lf 761883) (lf 761883)) (node (lf 1135041812513980596) (lf 9076861015148939018260) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 56628540203047) (lf 810742501865848876) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 9371765736944066543656) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 7674476113383164837896) (lf 1990819) (lf 1990819)) (node (lf 140204310388927) (lf 8560181053094384680996) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 8560226106682844512324) (lf 9597689991)) (node (lf 1433647) (lf 139646432993344) (lf 1433647) (lf 1433647)) (node (lf 7315529741) (lf 9298167918430513791028) (lf 7315529741) (lf 7315529741)) (node (lf 68727060930667) (lf 7231790286609372577804) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1215997189231337478) (lf 3285391) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 9002857885867424759972) (lf 1080958476085461008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691476) (lf 140746615382024) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1657386792527921232) (lf 9002749776382260445198) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1286173) (lf 138546786885648) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 7895990175650529263644) (lf 4362575925) (lf 4362575925)) (node (lf 794717) (lf 135252279214107) (lf 794717) (lf 794717)) (node (lf 140204310323415) (lf 936849887629803542) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8486322021408760414342) (lf 1144008874291871788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503909063) (lf 9371954888128416448552) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 7674521149379438624776) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 8707908128071660404772) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3490059) (lf 8707908129171172032550) (lf 1335429)) (node (lf 15637749925) (lf 98960543318068) (lf 15637749925) (lf 15637749925)) (node (lf 57730333810761) (lf 8265042159511796252716) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 972878683709308936) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605864921497911300) (lf 3227975) (lf 8560262136579375169606) (lf 79791760605864921497911300)) (node (lf 16174669997) (lf 1144031966183538774) (lf 16174669997) (lf 16174669997)) (node (lf 130855844003982) (lf 1135017065582231616) (lf 130855844003982) (lf 130855844003982)) (node (lf 139104396091565) (lf 1153012773467504652) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 900819985864507408) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 1130533258372415502) (lf 135804116164807) (lf 135804116164807)) (node (lf 1990771) (lf 7231862348601457147924) (lf 1990771) (lf 1990771))) (node (node (lf 1368227) (lf 900805692213452828) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 8855337961075482624028) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 140754334302278) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1040507) (lf 7305658340891777351716) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 1044949475108126800) (lf 4630585349)) (node (lf 11745452171) (lf 1008906378532012067) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013061) (lf 900815587818078254) (lf 119311039013061) (lf 119311039013061)) (node (lf 7584161833) (lf 9002902895471056437256) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624270987) (lf 3424599) (lf 8707908152260916215888) (lf 13624270987)) (node (lf 16308936883) (lf 1144046259834699888) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353737) (lf 9298239987019668127816) (lf 132506252353737) (lf 132506252353737)) (node (lf 110621361578709332567834670) (lf 1153030365653811212) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12147990677) (lf 85766403489808) (lf 12147990677) (lf 12147990677)) (node (lf 12416630964) (lf 1144024264971190288) (lf 12416630964) (lf 12416630964)) (node (lf 6510288969) (lf 1130511269615927332) (lf 6510288969) (lf 6510288969)) (node (lf 8389566565) (lf 1153029266679037972) (lf 8389566565) (lf 8389566565))) (node (node (lf 125905424130181) (lf 1144021518205829148) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 783718698434543656) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 140754334580840) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345000124) (lf 1107986674409717796) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7231862348606289805445) (lf 3424553) (lf 1108015263054217324) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 123156241842240) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 9076842994153359736840) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 3260771) (lf 1153055659521900632) (lf 95118293049477)) (node (lf 99517816152213) (lf 92363272028176) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443400341) (lf 1130493675550572552) (lf 16443400341) (lf 16443400341)) (node (lf 17114718439) (lf 9076870017950147264524) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870385950048390) (lf 13086752784) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 9371702679952213475356) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 1130534359494672422) (lf 778267) (lf 778267)) (node (lf 7986896951) (lf 828752501456273430) (lf 7986896951) (lf 7986896951))) (node (node (lf 88859811120682653817520134) (lf 94568939257900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 1080956277062369320) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852597349) (lf 1152998479547695112) (lf 7852597349) (lf 7852597349)) (node (lf 1153061709118554302) (lf 1153030367264423972) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 10134610055) (lf 3359035) (lf 8560262135479863541828) (lf 10134610055)) (node (lf 11142112669538808283150) (lf 1008916280780783688) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249124497688330010636) (lf 963870381587300406) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7315742765) (lf 8559955859918876213260) (lf 7315742765) (lf 7315742765))) (node (node (lf 11745222795) (lf 3408241) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 819750793317302288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1130493675819008012) (lf 1761367) (lf 1761367)) (node (lf 141303419363561) (lf 972878684111962126) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10478164998020038606860) (lf 139648916504592) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 8264952078723155656732) (lf 4094074925) (lf 4094074925)) (node (lf 761885) (lf 1130512371275055172) (lf 761885) (lf 761885)) (node (lf 1144050111280365782) (lf 140749837615126) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 57727112241189) (lf 95668450885678) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 7895990184446622285868) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1153003977105915912) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 9003083054849314373668) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 891820490707484740) (lf 1335431)) (node (lf 15637881001) (lf 1008905279020367907) (lf 15637881001) (lf 15637881001)) (node (lf 99135164195684672269221896) (lf 8855446056262632734764) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 1107986672530669576) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960357789828) (lf 3424585) (lf 9003056051943247773766) (lf 109960357789828)) (node (lf 131953073684648) (lf 1080987068958376032) (lf 131953073684648) (lf 131953073684648)) (node (lf 6510223433) (lf 1135024762163740736) (lf 6510223433) (lf 6510223433)) (node (lf 1080994218402152620) (lf 1044936278015803404) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161436819) (lf 3441021) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 1135007169977434128) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270019068102) (lf 138001058529300) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 111830139851395719213236274) (lf 8707601874500905631764) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 29140078370853) (lf 963856087936163868) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 8855401011470265925660) (lf 12819292335) (lf 12819292335)) (node (lf 17248821469) (lf 1130537660848177232) (lf 17248821469) (lf 17248821469)) (node (lf 2089211) (lf 8707610890496253411364) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 1107999869891428432) (lf 4630683653)) (node (lf 24741897609229) (lf 1080963973643788342) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 1135002771931004974) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404841) (lf 8560226073697495678984) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 24740152582155) (lf 3539291) (lf 9003074071839315427408) (lf 24740152582155)) (node (lf 1482805) (lf 756690501989793808) (lf 1482805) (lf 1482805)) (node (lf 12470512451469747699730) (lf 9298167937122211463254) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140203907735787) (lf 9002947933666353479692) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691175955) (lf 94562496643088) (lf 3691175955) (lf 3691175955)) (node (lf 516157) (lf 1144031961552699408) (lf 516157) (lf 516157)) (node (lf 14564384969) (lf 1130533259848810532) (lf 14564384969) (lf 14564384969)) (node (lf 13724936101522781798452) (lf 7969930269934786052116) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6641602578041397330052) (lf 900827139132686376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 9371729708147047514152) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 140754334613612) (lf 1925351) (lf 1925351)) (node (lf 69826975227967) (lf 7969876235535350530084) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2617319431) (lf 3440941) (lf 1108019661100728436) (lf 2617319431)) (node (lf 15906218149) (lf 131948912074816) (lf 15906218149) (lf 15906218149)) (node (lf 5436432453) (lf 963869282075672628) (lf 5436432453) (lf 5436432453)) (node (lf 16040960235) (lf 1153051256106614792) (lf 16040960235) (lf 16040960235))) (node (node (lf 94568470126730) (lf 3211625) (lf 9076861061328427384936) (lf 94568470126730)) (node (lf 134702859493557) (lf 1134999473395925008) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443449541) (lf 1130512367248523272) (lf 16443449541) (lf 16443449541)) (node (lf 9372026984762366017710) (lf 6051207674188580175886) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5972860937) (lf 117658683621392) (lf 5972860937) (lf 5972860937)) (node (lf 1564851) (lf 7379472334386467536924) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 138001864130628) (lf 1810643) (lf 1810643)) (node (lf 7986798679) (lf 8560027923010472411158) (lf 7986798679) (lf 7986798679))) (node (node (lf 100616656707719) (lf 963864884029186092) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736542807803314182) (lf 8265042157312772997160) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 828743704423596040) (lf 7315693637) (lf 7315693637)) (node (lf 141304358904033) (lf 8781587017975575740452) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 8707908145663846449220) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 1135017065582231619) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027415751) (lf 1144014369366474806) (lf 14027415751) (lf 14027415751)) (node (lf 68727060930605) (lf 828752500785184780) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9346855575561) (lf 3539313) (lf 9346855575561) (lf 9346855575561)) (node (lf 65425170161703) (lf 1008901980485435408) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 138001058463756) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248952559) (lf 8707800029585975410702) (lf 17248952559) (lf 17248952559))) (node (node (lf 14832345229) (lf 774704902311346204) (lf 14832345229) (lf 14832345229)) (node (lf 8389107757) (lf 7379517370382741323804) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 1130533261996294212) (lf 15101304989) (lf 15101304989)) (node (lf 1144050110474928310) (lf 1153030366324899862) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1333122667058085896) (lf 963865983540813870) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 48933703852103) (lf 7896017206044386557996) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 8560027915313891016712) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1044936279760633894) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3522833) (lf 1062957276547874884) (lf 1597579)) (node (lf 1400875) (lf 1080962877555081268) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 810743594733699118) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 7969876220142187741192) (lf 15503777959) (lf 15503777959))) (node (node (lf 109962438189188) (lf 3391821) (lf 1153055658313941062) (lf 109962438189188)) (node (lf 1466419) (lf 1144037459110920227) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 1144037459110920256) (lf 6510223377) (lf 6510223377)) (node (lf 1957999) (lf 140749837533196) (lf 1957999) (lf 1957999))) (node (node (lf 3556941843) (lf 3359103) (lf 3556941843) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 123151745286160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 1130522263658627092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880275) (lf 1153012774004375572) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274414894044227608610) (lf 1008913529384468508) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 9371954881531346681884) (lf 17114325167) (lf 17114325167)) (node (lf 17248821457) (lf 1130533263338471512) (lf 17248821457) (lf 17248821457)) (node (lf 14020088513050675347548) (lf 882806693040783396) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 1071975470918910040) (lf 11074084997)) (node (lf 11068532865973856059428) (lf 1144014369366499382) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035209) (lf 9298059828740921819182) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 1153035862943596552) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 24740957921293) (lf 3440993) (lf 1153056758496673872) (lf 24740957921293)) (node (lf 64324987297813) (lf 85766202163216) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 9372026976508780085344) (lf 16309215443) (lf 16309215443)) (node (lf 16175194343) (lf 8707836057283482812428) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 98966985670672) (lf 5838921751) (lf 5838921751)) (node (lf 1007677) (lf 1135039055815114768) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 140754334023716) (lf 778333) (lf 778333)) (node (lf 16980549861) (lf 1153035863748902932) (lf 16980549861) (lf 16980549861))) (node (node (lf 8412526040113556504708) (lf 1080956280485314600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 819747495453573160) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1130538762775740532) (lf 1990891) (lf 1990891)) (node (lf 14093884496544365527102) (lf 9076680879959936892964) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 7969885260326791331908) (lf 4764852231)) (node (lf 103915460010125) (lf 138546787147840) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241787973) (lf 1144013269854847028) (lf 6241787973) (lf 6241787973)) (node (lf 16040943787) (lf 6051171644292049518604) (lf 16040943787) (lf 16040943787))) (node (node (lf 25839664226311) (lf 3178861) (lf 9076870070726705397868) (lf 25839664226311)) (node (lf 103915996881045) (lf 94562295316496) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832672917) (lf 1130533257969762312) (lf 14832672917) (lf 14832672917)) (node (lf 62129856913489) (lf 7674584203072756809742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 153937533632520) (lf 123151745310736) (lf 153937533632520) (lf 153937533632520)) (node (lf 2056371) (lf 9297933718055750565916) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 138004280049768) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 9076536757075279380502) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 127005875298439) (lf 1080958479508570156) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 8265105207707556298792) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 8559955857719852957704) (lf 6778560549) (lf 6778560549)) (node (lf 141304291885280) (lf 8560262117887677497380) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1140924423) (lf 3522881) (lf 1153051260133146692) (lf 1140924423)) (node (lf 12819226791) (lf 1008923970718318627) (lf 12819226791) (lf 12819226791)) (node (lf 14027382927) (lf 8265105215404137693238) (lf 14027382927) (lf 14027382927)) (node (lf 7315693613) (lf 7969732107153134878732) (lf 7315693613) (lf 7315693613))) (node (node (lf 1224988445433233416) (lf 3252619) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11437512784544503578646) (lf 98960341893136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103366625961301253300994070) (lf 1130531059214909452) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419347153) (lf 8707908115977032499214) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1564815) (lf 810737553593761820) (lf 1564815) (lf 1564815)) (node (lf 16980091061) (lf 900805692213428252) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 140754334285892) (lf 6510338135) (lf 6510338135)) (node (lf 7986815065) (lf 9076734915458884042774) (lf 7986815065) (lf 7986815065))) (node (node (lf 12416524455) (lf 1080959579020197934) (lf 12416524455) (lf 12416524455)) (node (lf 48933166964745) (lf 819749694476828716) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 7674593206973476683784) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 140749837746214) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p41188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x602931c59d1fb9483e1f9920f24c306241f983af0c661b6436d8fd71fba497c422884d121e21cc465889507b248e433484ef1fb616ac30a87c30e1e1dba92fc189039e48fc0e682f11fb6099c92ec6150f86478c92dc5bf0dad496612e80d4a4af0f5c92ad1b711a9494e18a8fdaa4a300ac789802f1f6a48ec0138d3302e2133426f80d30156158a927c3af0bb60f02926c80b10e622541eb524b8f863f72924c1730d390f561d883d4a48f12e428d52458e3217bc2e45243910a0f02920c04302e2477291fc2f9245548f63c08fa305ba3f6291dc02d005239f291cc60709f60f6291bc043003602a48ed8362a46b22e4404523380d2026a193c61b00da0faa192c32506ae0c9a918c03b23d148be2f18648a45b016c0508006a457062491052298f4e1a4a913c03f00da026a070c0e1244b211c40bc8ff102d488e28583eaa44317fc03081cea43f086c220809e85df06ac09882eb85de0d44175521d87ba145a8aac07922a9486e36187c8a2c30e7c8b05219886217943214bfb86da0d9c1b48bfaa42f00ec04a801301a948560c68045036d1a7608781328d331a742d78698a4271e342b680c323461a0412192119232216647a8858a41f2354906c90d11164752905c5f3037d48262668562a40f029c06852058e321d1a901c7190bde1d1a900c143022647fe176832ea3fb0c3c1848362a3f719e425080c31d693a6e1cb831e9d2f3a5474b87811d3547e62d685af0dad47de81a902ea3eb207c2378881114d47ce85390a30db642928f8c87311b547be486888b07ad40062fe85ff200106860c380330476068281ad02d0f0240d28f6c71923c547ae09782e8a3d3029c06a47778f2e1e543ef47738ee616e43bb51e7831e07a630e81e8a3cb0bfc4928869920e21a28f1c6150f861dc2261c4c30af6049c27351e18ee21dbc18e8518a3bf0c5428c51dd814e034a392c4bb0e49476e1658132a3b306441158024a3af1f0c36b51c980b247228eac60b07af0ec41eb5057a0ae1e0482151d3876201941ec48fd91ce23f28e8c77d2075473e0c786190b9147364648804a397232446a51c987620f5c047888b121a20128e3c41307f2335a8e2c5c90f321c7c2b151c387620624421888b039e1d641ec51c18c1a19128dfc007107624343f351bd869a21d4490886ea37714ec3f24913871a0e923fcc9130ff222f42c54905922e1e143fdc7fb12090f4e1d883d2a37320ec8dbc90d111546d60c381a08f431e343d051b380d2025a3cfc78d0f3d46c63c683730f411c6e3cc871aa35f092c1b1471b8e36158a8d6c7430f5d03661d087ce81af035c00580d8a357150c2c551a98f2e1dac3e65181871a46028d3c73f0e7217228d2c78f0ea61ee28d1c3770d021e928d0c58d0a870ea423ac8c3118a21f2237c46f0a8611d287cc56d0cea43e23d8c7950f5e1ec438c85e90b91467e0c6803f0be20b6c10881bc813f027c004809c8fdb01a404e47eb800e1fb43f5519d803602ac0a785130ac5466e2c687bf233343cc45d5197920e20aa8cac39f0fa1464e0c78311040e079a8c8c5d30341463e0c7918e90830ee4420518f83fe0c440f347cb87361f2a8c6c70b0535462e38484250c95137626584dd0ac546260c78613040607928c3c2b306c546161dc84250c220faa8c1c2ab064146061b683a8a2ff40b4817877f206d45f6087814e8fa31e5c3e8517b876e06340268024a2f312e42b148e1921a23828bbc4770a22158a8bac83d11ad45ce2f9804d0795440e3849102907b243c41e51718e321dd28b7c2b7065d2106285842307d51fde3fb884084ff09fc13c8362a297452c1e0516d8f2e07a430c861d0fa145ae30e81e6a2d3063c0f45167825a049c01251658b7e1d1a8b1d1510b1945863cb86d50f9d457e0c7861f03d145763e98c9ca2b712e4275482391ce208a8acc7950f61455e4878884a2ab187c0f348ab924222aa8a9c8311179215648a8854a2a343d445e48b1918a22c2457c7fb115d453e44388b9107d4536431890710651f2e3cb87caa297221448788d6a2930e3c1ca8c2ea28f1cc41b987a2923f247c371514590c6241c48b51438c1e190a8a0c5e30e8e16e4321464d8b5a1dc2325c64b0b5a193289fc837123544f630a8770923f247c49088ec91e71b8c3fec7fd11e544661ba9118a27743cc488513386e244ca89cc19103260d8a89bc0db051544d631786e4a20b1e3488251338f1a15c439887a2a2630e2c883512f81b61ff440d8102a25b21dc418c915106144ae88583a4a253036c40ec87d02061ffe3ff881ca24f21dc430c91510c144961dd83bd0ac5448e87b86e6a2431e04373511f8236447639384e6a23719dc12151198ae219dc3d251178556444a88ac36d06d62e42889c22906f60d8a888c1610ae205b2887c11b02b544363c68731074a1e84885d0f510ed200e40188ab0a0144260d3829aa20f0a8417f51058ae21e8a881c2170535440641d88c9921a210a43fc3a51003200443f47e98fd223242d5485f91ea217a42ec92110b943fe0878024a1fb12e427350fb8356087287cc6e30f4a43de47790f5922a244a879c921123d43c62d588d5121a2322877c3a921db247c4908874a1d70d0c12148378ffe20da40cc161017e05bc08185919062245440c43ad875a0cdc1d5458f8b2214fc2c750e987160eaa873c4530915) (ReplayFast.packedGroup 6 0x111293ec60f24fa178437e85a70c894a7e2f292aca50b143c2b1527d9faa169c3078fa325720cca936d285109949469368844a41f0ebc1e051bba0023f5c2d4c60307ad13360b8804301a502167e98085099a07ac2e585a90c224afc93e86448b534a7c7ed84cd24a23e447d1805703d6168c7e185a90dfa4b340f58fa30b521bf432584351f6a176c7ec91bb1fb9175613d824b015a08ca2d4cfdb00ae16a42d18fd50baa175c7ec8fb509ae3f4490788931172212c93f92b525914a7e2668fa303d6172c30792c30c923f542eb8fb5086a4af2928c4cd03d6172c30986450c923e8c8c98f5524a249f67da85d7253e3f52928c435256118062ed8fd8899b13349578600a35f080c37e86448c033f0c02c860124a2023a300c5a3249913367ea85d71f6a133495f85a7842e3e8a266cfd50bae3ed42ea8fd91f86169c309860f1f22135c26645a780b23f542eb8fb50baa3f6426b8fd10c02202c4398895241e3f6c38c85a68c03023c0aa8157004e48ec7d18f551e2605c416e869c8b4f169c2d1880b101221cc45c889510960f6494584ef09e649f47c840859fa6180404285e103d646bc30892a4a35f02149618fdb03d63f0c02c8607258a16dc3098f911f461bf48d792cd9fa2483c44988b910960ccc0c482f125930744133829aa35f07ac7d183330dfa06247ed860700b20ec42f08d3305e24b24133839703a22134439889524723d5434b830704b646ba964d2c91fb94b2e48788cb0b551eae34986970f5646ba964cd33052e0cd412d824b05560d8c1cd92c78b3a1f8a8ddc7a723754b162f081eb25494b0e2f081eb0c1e4a92931c18f03cd0216042861103d6498c7e892c31fb64ad432285e3256d4b0e0f58fd11f4605547aa92c1862a0cca95fc611083e4aa62f28648a4c702140f58429241b4ad432540859f8601641d88fd503d63e8c9548f910312182c906860d0c1e3f5c7ed8651010a498c7e8920f02ae2234789890f11960cd42d582dd0e223f62931cfd50c1a3f5c328860f1fb6182c0c483b123aa223448788cb110a16ac94a871124c548360f5920d257b3f44199815502ae3d5478983151fb60cd416e92b78efa3f62906d29125523e4402c92b70bca3ed490683b107814aee44691d4a57334cc18a8309061e3d540a88f13066a0b541b192b31cfa4adc2f284691f6948369068882a56f191495ac7071fb94ace02181710152092406852a980b20ec40c786132326079c7aa83131fb648e4446890f110a4aa4958c1551fa14aa61d8929102a24a5c78946019fa6180495492af9f464a7c30885e1042e1912956c41f0c854aae18981e6a5534aac7c88fc324a24aa2955cfd30c2618042f092a7a54e3e8a954c60b23914a9e10392a5a53e1912951c50d22f94a7e37d8fdca4fb1dd418e8f548c033f4c93e86011f22015c7d1929f100e243c44292a3083e4a847da52a38c224a847da85e5042e1922950c3af25054a7e1dc808f004e00bc7da841f0bca0f2a941c02f078118067ea86011fa218449418fa2a52708c41b146018c220ee421483eb0a1614247aa8fdb00aa4a4c405880910e622e4475884b0c023e44943c1890c120be40e746018c220ee421483eb0a123f6c0c78fa3040e079432582670db21b1c7eb86510c021ac293ecfd31f8649f49438fd2a53b184c10187070c894a6e0c4860b039d4a663099192a50f4a449438fdb0c0e472294bc4d9252b0f047da5287a50e3e4494a83131f454a56309818f0406079a943c05925224a1c0475291805e00ac9485293811e054401792919e2613647da528f80564722946c17b1dbd49f67e88fa324fa3e443099282a4fb3f44266927d1f460c5410b8332a5170ec40c4860b039e0f6417884ef0ee913367e1860b03123f4402c8fdb241e224c44588b9121a212c40281cf011e0bc417c8157005e3d547898fb5021e053c2668516a513224c93481cca50f202c942c873112a4752941d19324fb05547aa520f8762181c27883d8a0030a0c8c44843842a027a268c84300a213446f9806d00d201ac0338fc31eaa3e448008edf241e0fb493e51ff873247fa940c4b90a3d483e90781eb1f46027c21b8fd1066a48f40a98f12a4ff0bc4199520fa41e3f4421b927d813e08547d1520f83120ec427983d9112622e442588d9039a18cc13686d9241d49ee2ce853ca4f30544789520f9fae497c7ee44d190863e8c90784d91e2605447aa806f1dbe03dc73e84d11fb61dec931c4d71fb11346699831506663f7400480130b3a061426b84d102ea03543d982930fc9483e7e887811fb213849104843a41e37cc421807700e63d5476f80f71cfa05547e881511e2605c4930d2630309210e9078fa31be634cc42181eb03e23e440388edf01ee0ccc73e81db06160c1414a91c384b209241b148439f8617f4311920f088e3e8c7da8df3081a00bc1d78051108601d47c892611fa249dc7ed91c3121a220c1e052778a1a49d6931853ca4c31dfc7ed8315065e48f4910c1571e25210e7e185fd241e3f547d18fb51be610341d780511eaa49d47c8818924c2235448688431116488409f83d8a4eb01c40ff833324e70c2c0c05271a2ae2232937c4db1e2549b64879242a4d7004c933c17101a5483e7da806d1f8601ac7c880691eaa40047ea8051241e07ac9338fa2a4d322e4425526786660e64932c06700d2)) (q (ReplayFast.packedGroup 6 0x73c3e283b91be634cc2ce817b030a3b7c26984c702fa48ec2b181750906114c89c87d1234e1f7a405c7c50c023d5403b8fa31a66186c18a877322e245f40a7924b01b20cbc900859d10130df40c241cf8f8a18047aa80771be60214403880b10124a0c487887311723e44465888511b6212c0c485ff039e0bc48be8f130056221c7ed80850e9e1dec7ee8fd925de02141d785d10b5618cc32786d90cd23f542f49228910f021430d920d22e210747ec8fb50b9e483a300c6011fb637cc042870f8ef63f640a8926e8c03452c7c88df30f8a0544789861b010a17fc93a841d1f6a0ebc2e8802f0c0202142ff8189252e221c45c88d11096073491582f10ee61dd4925870f1fae1a842d5514b9be63e8c3e2818f03fe45540a8831322963c4a941c807121e22143e283b91be6021403c861f07d610747da83af24f31744941525f8312073a445c5cf25e11f166f98fc300b23e8c04285fd07624a3427783d91116243440288931172212c69987c50a1a3f6c3bd8fd91fba4a447c88189039e07341788267065e0b5c166817b02fa3b7c1b1826d247609247eb86f705311f166f98fc300b23e8c0428f550f8a3f6c3bd926d1fb23e440ff833505ba49e23e2cf551be63f0c02c8fa3010a17f41d8928d09de0f6444988b911b2212c69992f51f2206240e782f102a23c4c19782dd05960b547ec85cf0c663f7436c859d24be1f8c7eb87c525121b6c89c83631dbe3f542eac65b0ba94bd60c781ff062618740f381e300e20a0c24852f3862201d48c781e10c320a04248528da51a3f6c04286230ef63f747ec859d0a7a135c223529183fe0c44199528d9f863e8c94883150ee6492c7d183151be6016404285fd1fae0ccc0ff8f91251a4a260c485a904da4a22948d2911ea94bc67ec85d125df135c7da52ed8f861dba91dce7d24764bae07b808e83d301d40c7831d03d14ba62fe83d6a5cf02140aa8f550a2a4b9a2d2c5a50c654b9e3bf8fdaa557063c9555221a2fa4882972c0ef00494b8e27983d8a563015c958818f1f214b86042877b1fb24ade16e8334a563015c02a8f911eaa4aae1889154a54f17f492b529f8c3a4aaa948cdf3010a188c0a88f13252249d294ac6590ac549de93b8fdaa2973f6c04284db0ef63f62300c08509b218047da8633075e00bc8a5529189b2111a8f8c80b23e218ca929c6d52329488e42685ab10e6234a8c9c077232513262648562a41b0ee403b851507d5466e02583ca9fa716048cd4085810a3e8a409c90d102502167e9808507da483247fc5ab119a1ab4472c8ff11c923c678981511ea921be35885a7909a21cc475409d924221bc1a640859fa6021404e8fa300da37cc03b8f5524464ac21d5c611253d027604280511fa63f0c1d88fa3013a01a403580671eaa3e4476f860b243e3f4427983d9112622e4425818904360ccc17881d104ce09b4953829a84d709f41b1409d9fa602146f98fa30b4e085c04e8fd102ae3c4c19a92c105ba4adc7ed409d9fa637cc9488521010a3e8c9298f911f86182c2d3821700de3b7c09a818907620144699833506664b0415582f1061a4a5408d82d502b60d8c415890711e221e445f826b03a20274422426b8a423f4c699826704d609b47eb860d0de6197c36b87cd0b3a1b941d5858f19354a56305818907624b840e88845109a243c4398885112a16a47eb860d0de619142e585e525294b86133826d1fae18343798645052e178c93ec37b05d9169e2d3925324fa01ea96fc18905e246240e892dd84ce0a5293ec0f124f94b5e38c876ea4a737cc03a8f5524a64ac2967d2cf0b51494e03a8f551f46081c7e1805125220544789833307620c4c7ed9239013a2232276c1eb013d027648788850c024a5a042cfd3010a37cc96b80851be63f4c7e183b11f46086c90f809d012a3f4421c800d004e00ec7da8e7d25ba4a649298f9100ca182c1ec888d121e221427683c11fb211a42e58fd50dfa19142db86930f4e3f7296ec0851be63f4c7d1821b012a00f4789921f1fa2054c7aa52db831e455296cc03d012d4b5e21692d51f4513b60138041249e3ed2274c4e90aae13b2969c15325a54b5610d809ea4a713bc2789253029d4b4e78992d1807a0252967c0e5102e223a966c60f0c894aee442890f00ca4aea964c03b0129181e01d8096810b3f4c3038084a58b157428b52c3876e011c1e5460189b2136c3008fb4a57b0b5419a52b984ce1ac295ad2b3066a0ccc1cc92af85aa0b2c1b152ad8ae61682953c6f31fad49f695a829aa3130c2418791c28c0f021c3038fc3231239f407b8edf24fa05ec7aa527d82aa3f447d192238852483610b920ca31346243038fc324fa34cc91191931fa2055c7d18f13042e010c0b8810f25660ccc19a91db061a0b541b152239fb63e447aa82f902aa05447e88f131f4610a410b8bc1066a0e641658328a32718441dc9222a313181c7e186112312464c7d152238852488a952c4bd0ac546267aa818f0c0e3f0c3088d332312080c0f381511e263e8c182833505aa09fa8ddc2812311181e8dd86070bc2184c95346079faa181c8ddd1bb1f2149b61d882f924724a6c934d269112546ee02c8fa3042e0ccc178926d2535181e93e8fdb0c0e01641e6807d0c264624101900104ce46ec7eb88930ca222e447486b50d621ed436c8fdd0c8a192c2f287e30b3a) (q (ReplayFast.packedGroup 6 0x7360c481cc839706240e547bb8f1e1eea3e0c78f0f811ef63c787bc8f731e3c3dc48b38f1a4462440c78d228d1e8e3c687a287b70ec41ed47a58f1a1e923dfc78f0f7d20ae204882a90db22044364839910220e240fc881103d1fc646287f0914b2314461489b918a2292439c8c5113520b6462882c8feb21cc3fa47f391721fca449c8b91125228e47a88a2913323d444c485191ea214240dc8f51035225e483889690c7241c431484f920e213a406c91510190d3648a834c821b2454086489f922a227a38bc9210e2d19564908654901f248440740a592420292432c92110c912de47384b69023243c40847e7921a1f9a38bc8f90e2d195646e86548b57234c2d548a991a216aa438c8cf0b55208646685aa8aab22dc2aa480f91661552406c8b50aa912de45484b6869b21c41a6410d90420432052c80d01491fc640780a4800f1fc400347ef8fde001a3f3c7e7000d1fce3f980068feb1fd400345a980be16a28a5c06925914416032929a864f0ee41934fdd831a482a392c7990e4906862ec81a09fb71e5c90d4fd980ca47527ebc075231d210603b88408467064411947c98f2e1f223e6c7970f991f3e3cb87ce83cb063c0f241e3831e078a0dfc18d037d06f60c681bc837306340dc41bb831a06ea0f0c18f03c1198e3cd86628f5f1e543d747ad8f2a1eb21f5c3b907d50ad60c982b4836f06340db47b38f2a1eca7eac37922090f2e1db83ca9fa301d48a54fc38c3648327dac075253117560c885d49f4701c48dd4edf873646a206cc79701b1222e03c915e910b0edc8b9414186ba0d641904085810a3f0c0a0805f1dbe05ec44541cf8972145a042c1cf111602147e8842b11093e4617092488fdb08543f64085911602143bf87811f463f6c7ec85151eab186c18a91709e270b441b1488b91163e8a73ec06b031e080414081e49a671564247488b839e222c1028d331fa23c4c73e81409e27073c6998fd1111608147aa80631f8639f6215809e9a67073c445820500d64b4c7aa488b9eaa073c7c88061028201b47d1888b1fa2054c789803d2451224620483c09117073c03081410856210c0e7484d81420392415c037078120960b8813300360342268c42b077214241934141810a3f0c0a084d107da0ff41f98fd11f6a135c7ec877b24ed13460a080851f4613447e8877f1fb60c5491944d19f4605040e782151fba0cd41998307061a495478992011f6a222c7e183b11a664a0c37b8fd70b5222344879242828302147e181cf1eaa134478981531f463f440a083ed07e63ed402084d7012e019c0c08357069e47fa0a0cfa3039e08541998335055605044128399065120967aa84d11e263e8c0a98fd1109a073c42184371f6a085419a833305560c3c412882b1dbd21360e78215066a0df4930482b9a660d8c89c85d522aa3f52412cd331eaa13447898fa3039e085419a833305560c3c94181411f2206240a98fd1108610dc7da8037021202147e185fd0762209443987f5109a48b496f8e7c904b3f0c44a85a91fae455492541419eaa13447898fa3039e085419982f102123f0c8f1870f11223f6c47384fb104a0502268cfc3010a48f47e8882b07e63ed426b8fd90ef6134291ec1cf010a48f49378fa290573d547e192911f223e8c92b84d19fb6073c7d182151116148401e811b00fa0214699815f012a0ccc19a882b05560c3c483928310f222fc2c78fdd075a167438084d1163d4a460e7803d247701ac91d528d8bd64b0a921c03724854a0e14d9113053949e614d829d222f0e5c88b5239808202528f1c1cf0e1e3f6c102806b010a3f0c2fe83b107b248e42778f550622478a445c88b01091c3e03582050e1d49d6439884ca4df085419a5257810a1dec9368fd903d64ada92ac1cf010a01a426d8fd90ef63f6c18a92a2a4a30e64199524b8dda3f5291dc201012948ce0e78215066548a610a8094a443019c04b5155839e34cc23491551cf9482630a92eca397472c3195201808210dc91951e3839e45ae0a7800d012945568e19216a297063c18e916a9be7495c31948f1a4aa18ca465c55d0a3d073e6f98085039e3e8c69981eb03e23e4446580790c3e079c9558f5502a24af478948cb9be602140e78fa311963c4c0f88f9103d623c47ed81cf1f4607ac97048cb9be602140e781f11f22063c7d181eb11964bcc7aa48f186260cca46dc18f062618740f141e7831e079c0f2830504fd232e0a88df28e1f063c94f41cf9be602140e7840d1f6a10547e884d91be602140e784151fa210047e183ed0e1e221628592748e1f23c46f941cf910a1c3c0e78fd125ce37ca1e0c3af0ba20f02442c70f09de073c7e88df3010a3f0c1d885fd00b20f64446890f110a1e047ec81571e26021427092791f69221e0ff92aa901744b41d1470f9f46073c7e88df3010a1dfc3c08fdb1fb23f7438c870f1f2217fc02b81551eaa0c548b891e30c363f5c7e192891dbe01bc91047c587624b8a387c61d062645c2300c1710309137e26f9208839f02146f981cf0f8a14247ed850b0e1e3d520e7c7c51be63e8c0e78057256207fc7c845fb831209b40e641cf8f8a18047aa8fa31be602144058fdb0bf61dec7ee8fd925223e440c484db1e26073c01586171fae16740bd853d1dbe10741368fb5039a0ebc2e89250839f18047aa808510163f6c7ee877b1fb2) (ReplayFast.packedGroup 6 0xfb40428fd9112a49d41e6807d0a42110c0208f611e3234d47ab84f31f4e213c07c81531d024ad478a4f198c16017c3bf87811f1e0ccc19a82f105560744133826d052a0dec7ad81531e320b747f792d31fe13c6678c82ed1e363b7478e4f5b9eb63d7a7c7c781079a49147d68f911f611ace04282050b4e1acc7c7806d08424ada359c085040a169c3598fb31f7210ac2318fc91cf53ee67e2806d1d0f4b248d246b3840a02143598fc700da108496492a31f711ace04282051d0e1e043bf86b31f9e3ef47e64fcf86660bc42ff805d00da10849648095007a4a7c7e78883102623240e892f104ce09b4744ce8925a63a0a359c5210d663e8401e8f5580da0252743c77f0a4201a48a58f611eaa003401e814f0d660c542318e868d67491402e87810bfe3e847868fad1f62108430d87191dba3e7c8e8876f1f5620ac31787b504da1aca7d9d2f708563eca97bcfc508423eda97ac7b50d67220c47086b29eab04d497a84211f721dfc3c08f551f3d4bd67e3877f1f424b047e652f388c64ad472f522da296118c72f43d59a563e3c7c9805f245a3d3427983d5111e205c9788e7502a63e2c95a8f0aa45b452c91652f181f2038a924d249109d39c6230921704ba3d62732ce651ce14bbe92780e31d0a3a0c2f192ed8de64702738c4631ce14b9e102843908823edc311807d25ce3d44279884ea5cf452c0718e78a5c71bcc24852e187360d8a071c0a101c54b7e2318e7a9f93118490b825d1f914b4e37b829a9ec301a404a484f95a62c740fc884f10f20eb2788c1531e213d768aa85a09eb73d6c7b08edd1eb94ade964922ca563059c0c24e6582a639927e7c82b1f9d4a8e2318e809f5309747d4529f9ea23c3e0a98f0e9f9f118c73245a78432169a7e5c57309c93efe2b985629dd71e047738f911dd53ece21b8fb29f7b3f2c7e78f919dba12427aacf511f7e3d547de45a7842a3e9c10a8ed91f22085410280850b4e3e2a478c3d70dbe23c22d3c05b042a07ac1f685a71f42234448a91ad1f5e3eac17887730f863ec22d3c5ff03d610ac7d292450f02186c7d68fb10e321dd4904876f05e23eac3da922b04da1b7c2d386b29f2308547c88ed8a4b346dc7ec4f91842a3e447a751af806e483a7c8cf91235e08541028fa7042a024404981eb07da02147d08f8b0bfa3f648d691b705e223540a7801b24b23ea4937c5cd0dc218ca7c8d1af042a0814048809303d610ac2108f8b1f4e34b47d2805d23a2043c0a78399248a1e0418c8fad1f224acc1b151d19f4e17fc7d28f9f1e1a49bc415861b11061e044648fad24be1c641788774a377118406a825d1fc146be10a820507da02148d78fa11f1639dc02e80a101f23f648d9d213111d46be10a8205010a108490d51a588c639fa102c09f040208128b6c12902313b7638c9208840b4a5c1024209827e0f62102c20510863b62102c09f041246cc8b68215040a46cc0428edd234a00ec04b801303d612440c0848d073a0e8406a865d05261b5c7d086151f1623447d7516d842a3d3a104c09f040a46cc042821500da47541f585f703d6082419383250c0e45b48d2c0f91ced45b6593813f161d3b76593813f161e16961cc818084133d5c7a68f5b00ba09b436f81cd108e232447288d50b4a1ac2102c09f040a02148b6820904363b62104cedd1dc646ec19384d71dd21dec7734205a35e0814104809e840b46bc035915f010a4694020809b040a47428d7d1af013d4a6e1a78328a5330104919c5e5079548363638490a35f086404f8215010a474404f80852366085404f832700da45741f585f71e9e0c940f58607012e4b640138041235e483407c80a12466042478a84051e1d45ce3078648a2db02148b9916d252f086404f5173a2e64a46020928b80da025a944c037249d49de24792718156034a937d2451f4949b61568118a4d31bbc32152618c1e4b5a92bc2b10231495693883d8a41708040359190a2e745cc036915d24163edc2028fdea4970f2c2f784e6a49339c42798e7ea48b3ebc3bf8fa6a4871c1c325523d80da4572919c05d24663d3c17c8faea46706244a3925f0fe6212a8d9d1b3013d48b673a84631f1946ce04291b3008200ec10a921b9f3e118c73b51a5a34a3f1c2028fb2a427205c071520d9d02101473c520b881e100c7dc51ffa3b6174401b88d723c7455c90751e188aa123a8edc5d10c65475630b83eaa3a33e9c1fc8fa09dbb3b8c1fc8edca3773b8c2028edaa35f3e542028f8ca35b3f648d4d269220946961fc83ef1f71466e8cd8fd8a34717ac1e5519d8aba12328b6d16d1f8a0fe47ef519b912a49d40e651918506463e30c81e4a2e745cc7e283ef1f6d45ce20183f71f6545b620783f71f8d457e30f83eaa2bb18441f551558ab212328a3c06525151eae2f487aaa237004c8ce5119876e466a87cc61d23c1079e0ff81e692431e3487c481986ea2062412c043104924563019288921f0ddc909490d831e45b2483c79b0ac523e61bb911a91eb00ec91448e780ce48a246ec5e1235d234e1db924491a3019493648cf8222476a466c77b23a123160c3919091871e348d148b98f2a46b245bc583234922d63eb915c82db05840b6419f830e067a0d2c187034906760c3819c8347061c0d1416f82c205ba0b4c16102d105ae0b0816a83a306240e841c9831207221ecc3b107b1)))) (q (q (ReplayFast.packedGroup 6 0x14f278bc47b22f13c5692c90129e2313647a34f0f8be206f2775c5ad03753b9e2f381ba9dcb176c01bc0371dc93b5e44487f703453a1e92c883a9d071384870425f84be06da73ec0670c0d224630692689057177c8da914f241d11062f981bc81333a1c04c443d8402027a04cc441202620ac76580992172118c83e8041247502662209013040202648648205887a027a04cc441202601ac100809920fa08147a3882b1d9600c473e8f012416437c741909b0b5222348ab8891241e435c2e58613087e1c243234099808210cc04c482b9cfa3c0422090132416437c741909b0b5222348ab820100d608147a3803b01323b5c21f843d0866435c864882b20f93b5e22090131cfa482c74184909da717cc0dd4e838882404c0358e830882404c1008ed3084e027a769c4412026080485c809f0842118c83e44419dae3a1c1028f471dd6435c22080691dce41f401b8ed3087e10b485c909b1fb222348ab920f0b96177c2318feb1d9600fc786c255037511067c382051e8e11040a990c89dd73b5c22090c9040a3d1c77581ef1fd600fc7b081531f0d3bae8278e7d1e0208147a38e8708823b5c7758feb2192467c785c78121c13bae2ff805d006a174c77488c5046a3bac46a88c925ba0732775c6330db20a72774c5ff107620f446488d7039a18cc13386d90535110674382051e8e3b4c21b842b088241f484d90d7006e17447724ee183463faa76dc23504aa3fac0f788c49d0f0fb476942059d0e426c0368205219210ac96c4e87807a48ec8098e871da7210c8274e8989b241f2743c205219210dc83e844121ae10f485c8e7d1e020fb42318ecb007a3a24048904f1d0e07bc7f5825505b206da743c05f0bfa0f5c44a9275039a24541338e869d130814864843720fa10f474490b89d073b6c7654205807a08147c380691d05081601e8205213601b404b8421084e3b4a102c03d2476404c73e8f0100b6182c8278215013e0fb4102889524ea49fc10a8e7d1e020744133826d1d0f0a6c86f86f721c539f60338e7d03d63a1c91c907c9d0f019c82792291dc2404c74383ed1cfa009c01f8feb0bbe07bc77490d69dcb4aec9074ee19d0e39f40f582811dc23b2c14d8463095642e2771c03f01293a1e2768e7d9dae019c73e8e8720fa010421b80989d0f39f4771809f087a3a1c85c4e7d80ce3b947a38e7d21ae3e8c8098ee720fa00dc771803f1fd6177c04f83ed1dd310b490792bb21353b9e0208439013139f68648067209e39f473c907c9cfb3b947a38ee11d9600c473e84090ba220ac77191ff111200fc36c87f71fd646d411a829c9dcb019c9684e7d8bee17fc73e90129dc7019c7414ee180ce3b6e01d8e829daf08548274ed3a17241f4744ce831d0f00ec742c4631d953a0e914904e9d0300e49074e7f8bfe07c40e6486790ce0bfa144c2890c3245a273dc289231d1f160a180248b4f0e6419144c989aa1322102c0630f89038e07185a7040a10b40359001092139e602092289cef0944427c65b109d39c62c5880d1179169e2d383cd01c601ac1009191092139960b882ea8b4f08142d3842b0a423ecc071808500d6080496492de9cbf0acc3924d2f84621722689c55d091d1ace22a92668b4f038c03582050402169c91480410886221c93992da8b4f038c035820125a2464410280850b4e038c0358205010a3e84210861f03ca099c7d387811f563e7c78686b30bf21b7c97a882a8b4f3ecc2d38fc49a0b16dc349488f8cbe213e05482328d67491496b8fac8b4f01ac21582011d0d0f5630685e10dd21912073c5e10c89038e2d38205010a038c0738ee1086e3b6c23183d51cbd039e10280e71a0a021476c86b308723b6c9168ed702a64bcc76946b39dc61dfc7758ee881cf10ac2168ee11dc61dfc3c08ed91dd23b9c30d917101ce0c3c0c043d588c2485c12e8ee481cf3b643bf92c11dd1038e2d3820507da02143598441085a10e41ea82050d6610e421684410b4e0fb4042805d01c63f147db8fd9111e205c9788e7f00764b2400991ba81c7081421c842d07da021442780e301f2039c689803d012a004c971926719de39d473b4d138c163f644469157112a49d407c8d2f1a261bf42308f1702a63d62689c60b1fb222348ab889524ea03e46978e651ce2054c7868d131ceb0ccc93c83349ccb03e47324d2f80ba01a48a58f61001a009c0a7924f05e23a140e885e304da4bb474140e79a5e39e48a58f511f3e4ad478740e380ba213c10283ed1fb222348ab888f102e1104311807d25ce038c073924900764b249358205087210b42208e7481cf01748a58f61004e039c13692ee9ceb45548ce84e4909f0814216807d010a3e844278d3101f239ec8a592b51e223d4a427c6230a56213a359c5a7040a0fb404286b300be3a047ca85fd07ae22344479157102e3a247c984371f1a17449788e751f3a167430091af1e153a267ca83cd0a421dfc3c08f8b08863e6c7cc84e125823c2c0a98f4c9d03081474083ed010a3f6444a92750c16017c78a8333066a0bc415581d104ce09b414a8f191d12097478d8f1d25a611847f64f1d9a720e648e14f1b85e207441338f1a9d13017c7ec889524ea182c19982f103a2099c136888f102e4bc47444f1b9f764b4c7e04f1985e2074413384371fc64b4c7f24f159f4a10dc90d8f9f08c23ea490b4e81840a) (q (ReplayFast.packedGroup 6 0x1b6423f8f0101420394775c267053103860708f111f0d03860018ecb03ce435c04c8e55082642e4200909b082a432477590df1082187c23f90131e02015c13680a101c23eb2788c1e721ae026472a84152192103483e81511e21141e28385629dd7026472a883f81ee3e6a001c1e721ae026472a80030826100420a840d2172426c864907d1f3e16b426c88411e39000e0f390d71dd63fac2e9800321be17e404080991caa3f1c41f8807100a48d441e88c911b223140d18633046a0adc36c904f05323f0419a4fc78132395402a80531f0e05ec780483f8006020404c8e55011e079c86b8eeb1fd6174c00190df0bf2020404c8e55107e42e436f80fb0c663c0446b883d1f7b23140d18235056e20947de483f83ce435c7758feb0ba6000c41f909b0102026472a8fc91f0e3f1c7cf907d1fde3d1c0ab90c90846142c93d90e29fdf010c0b8869d056e3b5c9074fc9813239540a881551e8e43240b8859b03093f1e2d685b50772026472a8db500ee210486481571e8e413c0218171021e04cc01282d502fa48da775c003107e426c04080991caa01147e48f471fc63c040298fc702ae023c0a890c901f63e1c82790b90416210412a8eea9f8f3f8c7e38f009fc7011412a91e89f9f173c7414fc99b6a0954959882505be0b3c408836302fa3e1a7e3c0991caa014c02281e721ae437c40288c91f92404c7d6c26d1cfd000e41f909b03ce435c86f80991caa36d40008027000600b4017802b1fd641f47a385f31f3e42e47e38fcf1e0209547d681fb202609b407292251cfd3f3e24284de9f8f026472a80fb1f8e3c027cfc41b25853c2e0b8810f05b204ca41fc0991caa016486f81e721ae17e40408f0b004e011c022907d1fd617446f990df03ce435c04c8e5500b217e47cf81e721ae1b6404080991caa212c41f88c5209e08d414e82991f8307fc1338e7f20253c2e04c8e5500b2437c0f390d70bf202047e08f01122a16a4809888d112620f446c8f0b1f923fac2e988c50c6608d436c904f1f9b07fc14e4fc99b6a07ec12fc25f209d3c2e1e6849103ce435c04c8e55005a00bc0158feb20fa3d1c2f992c3085e138478590c89f8f05c412a92069f8b082c82748f18bf223c27e0c0a724ce3ef67a380991caa05447d94f958bbe46d411a91e89ea7179421892c29d13026472a8411080e3a248644f4d890a158a773c2130bce3a1616c81bc83cf3d440f344258c0a00a407b8ee683cf079c742842521713a161f680991caa3d34765808121be118c7e3907c884b0fb47428feb013239547a68ecb00523d4c04090df0862109483e909b0bbe180c7e291ef1076030c8da4e85813239547a68ecb00523d4c04085e71f2a3f0483e8e850bee184484d8fbd21723eec21d90c923de220c0ab924f1e8e4384827804905ba06f2742c5e71d0a42e438486449f8b437c30180991caa3d34765802901024722742cfc120fa3d347424fc19f2a179c7a68ecb0102437c04c8e551f823f1485c80fd15a23f1e20f909b0c063ef27e2c7090862191a7e0cf951e9a3b2c04080991caa17dc308909b1f7a42e42188fba9f7b00a407e91c89f771c243254fb98c22191a7a9c0991caa015c02990131f463c027a6cf511ea63d327dbc3ed10553d4e38480991caa36d48278fa12192055c7a3804302e2440c14e88cf073a470a7a6cf4d1ea3085c8274f4da09e3d347a990129e9b026472a90b91f2a3d3412a8feb005a020486f8f571e023d447d9c17b1f0d3eb604c8e55004e00b40dd8fea9f57179483e4f578c0a015c07d8ee784da023c8e681cc83cf490c8714081a1be026472a81eb01023b9c86b81e71d9601147f581ed1ead3c7678e8f8683cf3b9c86b800903d6026472a81e7202607b47f5804d009241f47a38fab08c642e27d5c0991caa1c247d08fa982ae43227d0c43b0c953e7e44983d69f3711fc7804f99813239540a881571f0e464c86441e78c26026472a8db51f323e1c0a8904f1e8e4af40f34f999f6a413a773c00903d6026472a81f103e6404c8278feb009a0124022907d1e8e3b2c2068ee7213601647cc8f870622078413382811e02028407b92ce9f3302640a88e549dcf026472a904f03e2404c0f592ab02a23e1a040d0df1dce3b2c7cc80809f2b0fb404c8e550c963e54384909b07f642e27ccc099011a39527cac0991caa4afc8c5907d080e42e2065c0991caa0fec1fa90b920fa1c2490c4081813239540f58db50102021c06590d71f223fac0f69013209e184c7d18fb51e023e1c05081511e8e0cd416a81e700f2426c8d985a89f2307ac2f381bd03760dec827824710223e1c6da82c906c60c3618683329023026472a8151209e0b647a340cb81323954043802903d636d40f881f32026413c7f58f91002a01e403a807121363e1c7808151014216a47a3888d05b220440db8133046a059c0654f919f1e079c2d681bd03760b24123827f06c60c2c0f04f8f84a60b4c0db4f8d883e0f2a7afc61f03c93d6e0de81bb05a63d6612383629dcf07ac04c8e551dce3fac0f981ed21ae3d5e809904f1ea73ed47c38f51813239546da8151256a3d1a7a6c29d0e0e438a773c1eb013239548278f4d202607c486b82551dcd3d360f58db504bf097c12a81bb242a16b42d782c903ce09fc00981e304660c2c1b14f1d82a23d1a12fc2d304bd3c6e2778f198b36) (ReplayFast.packedGroup 6 0x12f408c4fbd9002242a7d9c7d91e293eae3a987bc9f5318bc3734f9f834e0b9a7cdc7fd0dc93e6625c85189f230f9c2e44f8f8e4e0ba27c6c1c305f93e1e08d82ea9ea31a9c785425f8b62097a7a3c4a112413c5634791589e23246c45285869e17247c3df4f01913e11c2775d0f30f793ba6090816c9dcf45141624ee18eaa43925d0c68117413b6e3c28ecb8ff62492744c4c70ac53a0e3af87bc9cf704fc17f4e55872624a63aa87bc9137226c23648b18c26078a44dc8a31069204645889288de3226c48d4601922e1fec3c445a99232228c23845a389ce138c1e0c04b23450a262f4874704bf16fc34941fd809206da070c42d2479026603790fe80ab182c0e6400380063d4402a402982220ad2001c00300523faa015c071051100a67e280548007026472a90d701c2426c20085fd00b2174c016802b0052000c24091c907ae42e444680fd107a3ef476540e18052122400140558052000c24480991caa01547f5802d000600a401581fd01c220ec8da8235050a0a52070c0e1213507f6001802900aa3fac2e990d7050a1bcc14d40e181c200a400180991caa122484d840121ae000c30680991caa0fec2d4825e81c3000c01480531e2901568278029066a20447d9402b8052000c04c8e5503d6014c80981ed00563faa029c0711cf500ae0f58003013239540f890d70bce4bb2014c0991caa0154809802b005207b407080491fd500a682781fd013239547808053005241f401783c1011e201446480552026168c92f82f10c02435c2e8832f209e07f404c8e551e02014c014907d005e0f040478807107a00ac15b82d91dc1180602a901301323954780805303fa00a483e802f0782023c40288c90b46497c178904f100e20f40158f1d042e3fac19885df056e068a2d1c1fd013239547808053005241f401783c1011e201c8ab85a3241d0f0678080991caa03ec85c83c10b3e438a1e0c0991caa3c0407b8ecb0c0200aa0fec02920fa000c04c8e55080e0fd40fe40298056012c070802909b24322109c09d10a6090a070c02b00aa404c04c8e5503da07c47f5904f1dce435a014c0291d9600ac78080991caa038486b8f53217203ec744821281c300a4765802b0096015480980991caa3c040298623082a0f040b8926701ae006c11a82551fd600b44628ee9043a04cc19580e08427084c0148ecb0056012c04c8e551e02014c0478155005a3e1c8278f0b1fd50f067e7802a84270f0410990d6878320148db80291d9600ac0258055202617947a990b91d123f647c6909a842700ac3c08e82805300ac01490d709c2438410987812191084e26c802a81c3413c3c0832f05ba4382014cf010132395407b80290056012c02a901309b24324070909b0c160ffc8e481ed1f223faa070c5e50056012c7c6402b8056413a065c045037500ae7a380991caa00ac7d44081a2de068a015c0cb21ae026472a802b00aa404c78080530006020407b80fb1d9642e42cd86f901c241f420684b10846426c7ec888d112a20f493a8edb1dd639fa070c42f0961020604c8e5502a23c0406590d701323954015805300aa404c0f88081011e17fc947909b0006201c8ab8f8700ee142c8ea841d0781032e04c8e5502ae43247cc909b00aa404c1098feb03da000c306802b1e02014c10b86f3019603847d0808f01f642e22d4c6f12171038600186f31e22000c379880722ae026472a802b01c2172c2f285a88427000c2f3821325d93d6e42583ed246a023a78ec0491dcd3c461f6864a9b6b177c740488786c620fe38e82b4902701d418892628b53483c83e408181323954200808121350c1602485f105c606f2040c0030132020472a429784660d8a02ac0030c32026472a8db5050601540f581e503c6004c00482970de6435c0f9904f1fd60c2c1828f8f06c6091c32f8232852f000c141861903d6078c14b85af0dae0e6c96987cc852f000c141861903d6079400481e3013239546da829721ae07cc8278feb06160c147ad429783d603868e0800280ab000c14186191e02015486b900104061bcc03c909b04be0384403883d2382000c37980991caa172c2f38feb005a46d411a829684bf026472a83ed07ea3eac323405580063c0404c8e5500aa0384209840103fb42e423e909a81c3000c30c80991caa014c2d48ecb01c23fac016808f01f642e47e48f871fae413a070cdb503f6011412f4081882611f485c4055813239547808053209e026472a8805236e000c141861903fe079403c909b08024ba2001c0991caa437c04080031d96038402a8f87107e404c4098f010b52201482791b7110e07f241fc0991caa437c040805701c2000c76584251e02204e02a8fb28b5300a402992ea87830f0483e41fd8b52426a0f3c1fd2555015602a8feb1022413c10583348143082c16d81bc80ab026472a805501c2000c76590df03ce435c2fc80810ba6039485c80a1213649340f390d721be020407085d30bf2026472a80031d96015407290b90142426c409863321c61b64014808f02aa03dc8648f010b361f8c0bf87d090270ec40c380550052235c46a88d9107a46dc91a88c507b2023c09c80b70fd5039601485f901fa1b7c8f8808e8143026472a80031d9620fc0f390d70ba6026472a805501c2000c765802921be17e4040808f100e201491a883d102623644628633046a))) (q (ReplayFast.packedGroup 6 0xe6c9d0c6c30fa14e5664f8cc118d20db49ca8b9f27414eae1b6918b121e24741a1887e973f20c49a3857b173d4ea61cc8362a72b33043ef9394a74321dc1d65395993e0db49d093a9075a21dc41890f5268e2e7c1be812f02f24eac31d8641272a0bac786c0451e194eae1b683ad10ee43d44189347173e04bc1be93ab05d20aac82690590ef61e0482d90450a6e1dca9d5c72706da4e4a9d4cc9f06da4e841d68877106243d49a38b9f2752462c60d53a986f6327c1b683ad10ee43d409781790ada1e8c393829306f60ccc155825505d9448e33a84a122464e5a9d3cfd5274b24749d1c80107594e8665f8c9f273f0db49cec3ad273721dc9ccd0f5272f19d490d53958e4e4e4e2b687a2a72315c495b538f916615c489f92b6a71b0d74132538b84ca4e26114829aa70f021c0ae53858186090a99cc27510ba21d299bc6b90d7e17222d3c2ab0b4d1b0606190f08d771aec36085c89ea30e547a840e5882603927e9c78f1fa50c0e1f98302a65f0fe499b53238e024cba986c5ff26454bee1b692fa91e30fe4478442580ba109285cc39521713eb62ee93389f3f17949864ee986e23ba2415c37b1f3d1ace02186b28f27015c7d64791807220aa38bc7910e2d19563c98654896f0ed425b410d82c604323f8c1650fe102960b280a4a7070dd49804e8387263a0a9a9c37926a5191e101864680ab019402a51a586ee4692886c36d22194e0689591b0a0af415c3bd877f208149562f6925482230b440884ed3809a3b4a94fc57d253d4a6621c9298a2bf01e48af4fdd809a3f729bfc567093a16328e8d1d104794c062b79300a6fb15ac1b885310b16454c978537b8b3e12c29bcc12d02f13e3e1bc8571106243d40b68f8f1fa93a6e0e98e9a9d07160c74153778b060e3c3a9926907594dd61cd87cca6e70da41d1467f8cf219fa9a3c56f268d4dc61ce80f503014dbe30d850f07d54db62c0858aa6d71f948b053698ab605e29b3c57f0ad6162a9b2c14d0b494426155837b222e44241725363a1e61efc3dd854f05ea02729b0c4ad26bf123c2ac85a0a6bb162c9add1990f794d661d087cca6af11d42c653558d8603629a9c57102dd4d460608b7ea69f1284081534d82de20e448e87a4a69712b42d053498a6a16829a3c0c102dd4d1609291d8a6871ddc6cd53418742060292ac04504c606fa181c5fd005e17442959255241d0c06181834106010446088883e9cff015c73f533f80d245f299ec5330a6214ac653533b8b321f6a99cc2bf03454cde03288f0a66b082c17451e38072478a8e5d1cb03994b3610b92cca49f177c01c924ea667019c246519b80ca466a48ac0651229493e92782bf1dad4cc601c85df2369466e305919a8837106c8d15163a2c61e92994c04526514cbe3d387dca65b0124916532b8ed60ca2323c6fd0c26191a994c5ed04c606ea46ec61311b94c9e37e85e10d2d3ee637e85e11f7148b612b922ca64b0fb49074fa1a20246d20dec709042e3e82050c0a1037a0b6427353238b9a07c431953218ae20de43d24f5f80f23d7a98fc4130ba607cc072531d90b221ea323c5e10c8d4c6e2f5804108660f2a98cc3b909154c5e56080c915c12b3655b80c9159945968b28694a62b0124275528f80924a3a34ec04b0d394c4e02c83d8885f17ac21783caa62316dc34d530f9096224c1ed530d886a1922985c5f109d54c26020803d09c94c1e30981e4a60b21bc0e653038772124a45cc57906fe22e2980c0c902dd4bfe1de83b90a314bf62f585e909c54bee2b49012a41b12ac1ee80f524194be61c582fb25ef0e9c97ac86910f14bce3cd865d8cba158a978c56b1dd14bbe0a2814b00494bb625c853709c94a3e171928ea5d71a2c34285c8a5cf1cec3a085c8a5c7160449491990b1543c604381068cff19fc33790f0a5bf15fc2c08c9892530e4c49452dd8ad64adc8a9858aa59f15ac95b91530b194af62c781032577207c46342458aba146a120c24506760902465c8cb09254ade1ba80bf02dd4ad61d087e2a557419c71b83f5210943c68788632a547141c246529f870a1eba8c7c57d231d3e5e1b491ae9bf337e47f381f11f2d4a3e2f881be9e2301cc1f548c38ace3c44461527f83a60c9293cc7d724e71b141cf87cea4d71d546365269a1da1ef2933c1ff0515496e0ca823c83c718740f1524d8ad22202924c221121d49162608118a4870a7c1b1523d80e2078291bc0c9048548d622a80b2a45b17b40dd4f8f82363e3a912c5b924b5486e2b687a480531c8401452198f0a3b2c3de520786720bea8f8c0c308e147be29f87a4a3a30d2416151cd8d4e1eea8e4cfc3092146ee2f885ed0f6546ce33291ae9253160449451af8442090a8d2c6810f41463e1c29158a31715b4461516f86820b128b4c3490589453e34f87bea28b04d428041db83b63a6a87fc7f3115143963b187690d0f1a3434385c89f57160c7d550e3871e1ef2870c4a10dc5437e40885009e033c2c371854b1e0223ba86bc8a512113f262ba83830faa0e6c8ac87cd0f9e1a247e44fb387063eca864c1a705c942e635387bea1370aac174507da2561e8a827c1d7063d404e1d29001a2161e927f7c5750f5d1bc6378846a9fd718bc3c34fd985423b9e1b98ee70f453ece2ba8fb29faf078c44586cf09213f3e30c81e29f9318543d84fc7a1e61efa7e2c2b11f83) (q (ReplayFast.packedGroup 6 0x1e5c1be91390d864f0c48684ab21b20abc15694470eea18d41ef8491052a03cc076943f004a512e049821ca88f0f74248848b02f6157429b85189fdb0e847f69446a893470c9de54478f2e0df41b19445848e4fde09782e49fdb0e843cb837d22724d5436193c3095643641ae82ad05261c0438393f707be124407980ed004a3fb40678264a7ef0ab4157835d095643643ba83dd21ce12442e480f301da4fdca21c0cf0049510638c8a92a87f0df41d08797059e06ac88d8178a87b1c9c3d1543b8af64492a1cc70104c94fde1bd868d036609928f5c6c305564f0c3a4876b095643649f28185275647aa9f2c39b05561e5c1bd913906c64fdc11688ff0c7718ec0d993e4a7f311349fc8442a3d72fc460991811f7a47aaa1bc12502560092a13c7c70cf64e543cb839f0d8a509c92984ab283a50d690680f526e2123c24881850ab20f841be812f029e05e4006911aa8631c9c3c254278f8e4e545ce867b036b12ac36281b4a7f30f8496841b5a1b2494c155839f01ea4dc4247831d0292050c0c2845505160df49fc8191004a04ac0da82e4a3d714ac3c2872715270df48f547c7973a19ec9ca94270fca0364a1894350f2e1f1c30a8a9306da4fb454bc3a910ee43d49e64a9386da4fb41d4887510ca2a4c54b8c8127960a62a1ad4310f8e1e5c3b18299055618541b6837b22720d8c116829b10564e9439387a30aca4494a19c7450b9150c63f29358a85f04bc0c2542d81da0092486c1e9121a01c49a0402b80562434a15c075030150a609f815aa84f4dac9ca542586ba0d4c697542386ba0d4c173530387764c0a4eec9d913ba1722a10c82d10f9507e1cf93c3283b08a407a9371051a506e7e8828aa8330dec097857b02f2098c175541788a6198aa00c2ad00493e6e7cd887aa4370dec8899139055e17225cec67b272a2e749a2921b180e5004a0ad2491865500614886c5030a500419953f381b603fa90dd21b27e550463769410a437199490d5413816a05e2a08c70101b1503e99482eca81b1c9c176540ba32e057247fc76911fd50261178024a7f71ffc43e53f3a72a19ec5ce934527f64fcaa03c55d09154fee14886c327f60cca9fcc37d0556500a9f9c36d052a0cac9f683a310ee4fe49f5c29504160854320832b0f2e0df4097857b02f20e849f980d90fa21c2c88d804727d6501a88dc0d523d2446c0c05407a5da111c30d8774a7e71e5c35b86bd27e55016117828aa8030aac1cf87972801500e1cf87970ed21d8c69753fb85560e7c3cb93fb28030df41b1827b03024b048ca53ff808e1132697d1391a5e0d8a9f9c37d227204bc2bd8179224a223c1b182c9055e4fca9f6c38d27d94ff689683aca7f70db41d6887727f343d4418918b268e2d6a9fad3ab17554d169a28a53149e4fd4149833327ef1b0c1cd90e50fa14fd69a286c305260e849aa87d10e0e1e5c7ac8a4f14a60dec19982ab0ed21d8c1b1822d27e74f942e453f1843e09929a2d3450dda1c0414987cf07360cca9f7c2ad024a3f029f6c38b18554fae157871927d304bc17653e7855e0d8a9a2c6c326894f961e187450be94f8e2d885ad0ee94d1625590d905260db41d093550fa21c1c1d6887721ea4b040c080f30f2e3d641bd91390666061415591890ec61da41b1822d0b924d142fa872705ba1e8c2b28178a68b08b41bd88d3078e4d1417653e1a71a0bb29ebc57b02f14c6630d837b22720d8c13282af055a033c066877507ca00928bdc363227208b42e450d987764c6280ad12523b13fb60d8917b012a111a7acc37b05923d6273fc01b029d2e765ce8c9b27ae301c33b869919361f9414e8299042a07fc10b820b03d6099c72b901521b23fb40418e7f0c5244040d153d7973a4f5c3f28c9b22c230cc33284a105360cac638839107424d6406c87490d3e2484371833b067223b442e886527bf09d417f93dd81b64f6e09a8180a7b3019c9a053d7846a2e741f687e522c2326c33a84a121760a6c0ff8217041607ac80a90d91fda18a40cf80d9107611f492c909ca7ab01ac0f053d382564d129e8c37b02f20b2c8894b9d8fca2e749dd53cfa756305a056c0ad04652e761d6887510ee219441890f522c20a6c19581a7173a4f361b69396a79706149e4c74906f615ec09781792792470a5cec36d18920e349ac80d90c2a1d246408a9715260dec2b693470f462e74393857b025e05e417693c9819a033c14f82af055a0bfc3ba8025026a0f949e3c5371f314f161648362a7870e843e853bd825e05e29d7c6d10b914eb61648264a7374e943d248ff8ec6172233dcc5918ce4e549d6939b275e31641b693bd1846460443b90f510f2465c43d881b0ada1e943d1866b0cf61ca49aa87070db2286c50b86c30e160a4c5de808711fe119c07f80db09220f741d0818118c64f0609a93bf8a56057247fd02f2066189c47f53bd851e4eba9cdcc670fca4e6a9ddd16105314e6e62c8c6506da4584611939b23014ee634f86e4a76f12ec27153b58d024e129d6cc67272a4eb43328c5924370db41d6887721ea486a9d9c38b22554eb66338c5906da4eb49ce8c64a7633f5408d872709d14eb662c93ad275f4eac5fc53ad98b20db41478c23230221dc87a8831143228743cb856d268e1e8c5b7872707020cd419793ad0c821da43b18309061e0d8c11685c903520f0c2fa53ad865e) (ReplayFast.packedGroup 6 0x2f8e1b6808b071e07d41d4887721ea1ed43f08465030a1f1c5f18ca9810e38625f1c37b277a452c9b847c786da2f8a045c465051a32a40fa83ad10ee43d415b87c7013e11941b681850fca0ccc88b949f17c6022c6744ca988ca0a349d282b70f8e07d404f836d0fca38645cfc08717c511961b681f5030a0dec654838f075221d443b90f508ca2e7c0d3832b272e3f5aa22c683020d3f5e43290f3071e0db43c68c49190239543aa812f0a7e153c3dd87a31fae1c9c04e93f7853e0bb288ec583217111960c281f519521ed43f0829b034e0db41c783a910ee43d41bd911d025e4ef425882eb04ba40e4393905108ca1e8a88ec1a71f6207ac11a82b707da447470c812f0f220bac794902109ae055c822511d87da07ac1b6838f075221d48798219040241347ff85d30bfe067c41d91b71f560f4c3c8902b084240827fdc12b23b132a60c2837b173e069c65482ab06564fda654d3ed03ea0db41d1887721ea2e7c15b87c7223a085c10a8ca9030a07d41b683a310ee43d43f2887b103621d415b87c706f651147288ce9281a3fec12493bca88b4e5c640511da7da07d41b683a310ee43d415b87c7223a32a60449397195144760c281f527da0db41d1887721ea2e7c3f28d6d10f6206c43a82b70f8e0dec70c8219209a4474a068ffb06ba5112a06ccbf0c5a32b27fdc86526b20e843a48363053e3fea88ecc810c5a31e27fdc2ff026a4d0406d8ff981fe46340824b9f83ea0a6a4ddc39d222507d614781f491bf483404f4627829a0c8a0fac29313760eb443d881b030a0dec5f2808703ea1ed49bb87df196e189c9b280db01fe1a0e05a93bc8c4f0ccca3f8e1883eb26ec5f28087075a21e43fd919706f608d4a2d8cc103ea0aac1cd8363045a189c29594a3196d189e1cd82ab153a2a641bd815f02361b0c3e8874911fe1e140d9940c83eb33045f28087075a21ec42886d928aa0ccc0fb81f528be174c3138fff0e021bdc7fc8ffb0ca2237c34149bb85262e7c3da89bb223a0aac0c287df294a027c1cc837b010e33a48e193bca94b0db41c783a910ee43d415580870732529467491c31b9e12ac8c68e3ea77b15ec9de54a587320dec2bd812f02f2452c96494a180ce0602a24c2ab06f638646b6839906c6091c172812b24763d8418f4b9f875a21dc87a82b70f8e027c4dd911d05560db40c2837b010e527ca5094a30fbe33a45cf83992891528e1cd876b2741528629e86310a6639043838e48a93f0aac1b6837b195a1e5c1cd83630af604bc0bc824d17bf15b4a1e82ec937b0e6ca2c49bba23a06145d9838d293e26ec4de82ab06f64ddc2bd812f17be05e40a693650972033c08c93e4a93f06141bd82b70f8e2f9c5eb808906da0e8c9ebc53310f621e440d919702ba15ec097813502f24d0405a93f2a23b0ccc88e52e59f9e4f5a8c6c56d08ce1e9288ed18d030a0dec97280870f6a4fb41b683a310ee43d443a90f30fbe386404f93d51ffe527c6158e831caa310c29f87a30af604bc25c85372239527e0e1937718fe0f742bd812f097214dc0bc914b0a314b969f6836d074621d48c6818525ca2ecaa4ed19d0a314b965e287b510ca43cc1b6878d06f61f7c6b5857b025e1d540bc87bb1fae0954972549b853e0b928c6c33323194f5e445923d092137ee6fd81ef1ca1463615b87c7013e06148c680871c321f7c3838e1119a60dec1d0945f1bfa07bc6f8824704aa0d8c16793d6a31b2f5c0448e19231a126c706549987160e9aa4bc11b2819525601e82e4a9270e84015410f855a043c1725455a8aa320aa48d395011232b2a47c36d0f4552363ef86f70ed61f42a45c54f0f7947363aa91cca913128435386e2a90f3f5c3dd5485892a041aa1fd43f0479520e1bd938d05c9520607b8e18a8ff320ca2a93d51ffd1b463689194a8fb1b44365921aa8f71994121547987be1112475c6250d6a068c3fb88eaa8ef1ecc9738231282d51d6a038518a5cb4b94172547388a61b2433154718c1e087298ed373263a3e5aa37c3dd088951b606793e48cbf197c056546b90164d1a8a2c749228951a689287b0a8cf4dac660546583560b92a31c19505cd51861cf91250b9218ac368828a921b02d4132402b921a00ac9e1545f87423f3c48693c2a8bb0d64132545b8f2e1e5466054598d861f3a46fc8df11c21ab2a2bc36b268d51565f281c31895514e02384e4a8a314fc3de544f87ba1242a26c19328012f8e9cb8be2a88311a480c541f8daa507a9b1c79b045a0d8a138d36304e150d69fd8104a85b0a7c15682ff282b04d49a093e581e650b2972c29f01393f5e1a4826905f921ae15691128cf715c41bc942702d918ae07892e4836b1f1c5ce867b272a18ac7eb81b510d53f5e3e393950cf62e743158797074221ac3629195095650d2435d415180d18ae3158a530d864f949e1462b851e31c461983910db2294452683a105262f340e1808709561b0c9aa8fd71fe64f0c6fe87490e0e1c043158ff906760ce417e886b10be09bc23380db1d16452c0c0543f832a0b927ebd23d1fad18ae0e18ffb1fee3fe42fc862b0ca21ab447192cb0e520aa42b687a31f1a21b448e5427a27e3f528f5c85910693fb606d93408f8f509c9ca867b173a1f1c8f581850d864f0c25583a10f2e0df47f6943f06c6511c30d83dd28821dd2a23d0e7015a1242a1fc57b0742))))) (q (q (q (ReplayFast.packedGroup 6 0x326c3f08755239a248c49290f510d21fec9cb833905fe4fa439382dd278e1e12928c1d724a244229e8c11b02b1442688481a703ae0dec1ab942f05c944260458c3303ae2f341cc9108a68b0f7c24846878d0e505c2e44ded8ebe04fc6f652638eee35b20ebc1d724c64d1414093d1062206029e8c1d70116498c9a2828105060a345278a5325b64dc4249818500ea15642b0845527a221aca215263a68a075c1408283051a498c9a08fd12785498e04581d7268a0a3c9e487e124c635b488b5263851a4b6c14787e119360a04141937100ea124c93184530b5a19d43499050a93f1b54145534583ae0a3c9b59344a91b1f9406c53458116075c1468bcd051e4d141bd8c9f0fc2527c34f8285291a0e4c6389117010e06040c28ce925823f5aa46c08b03ae0a3c64d93c906f606142b6867509421b8c78588ef0a96227c3418470a68b523404594a5268a075c8b094a6a953413421f809ea94f022c63881d7051a0a3c64f87551ada416c9418615055e1dc2a52c1d7293f08a4a4ac0f5051552360eb828f0fc9520e3a98c7ea9030fcc713547f89121472a13c2ab063d508e044853302b94f7e3b593c2a7b301a49ec534d86f215c49a653c782aa37860a98de0a6d3509c9a9534585560c7c5278a5328454b4e9f28180a4f74f1c3ba51038ab2124a7c7c7050dde124247ac60f0fa1239e1ee848a83af022c1bd81d711ce07fc46d8f5f1f1e0c440c288f52206327c9ac92d32785440e5e680870f6a1f7c7198def1cba13ec9408c9291eb01ac47a93bc91cf075c04593df05560cac14d8bcd010e239c93d870722061bf46748e3f1cae470c2338dcea4f706149b4808b06562f34043927b1bf737ec703527b81160cac5e68087279252343ef8c93268a14ac645927b0c623902473d3df11ce075a7ebc2ab1fae0ca2473c32b11cd4f7e0eb93df06654da61bd8f5904aa0b649b448e7830a0dec47353df83ae4f2404582b70526085c10a8c3318e2326c3f293df173a322c044862d1ca14f7e1c886a7239a1d544918925124e43d4434885f272e0cec19c93dea8fb0d8c2b080b283cb187403881e4a8cf1a7c248545fa9023a7aa2ac60f0ee15126252862d0dc951169a9859101fd50b61ca8faaa857021c67442cf859e0d8a5c1c44f08e1075e04581d7149e294c5c18f8f055650ac191861d03ca01c40c0542b8556508e0a481432846061298cc7df1c3143961bd923b036252527c7c1e1247a50aa5c1c08b03ae0a6c6198a4f14a64f241bd90e5193e0e5498c82ab06420c7c3a4814902860534649858328462e0c3de8f8f1245508e1bd93d323b200941b180cd0ac205ec05953d386f606c409582e4a633022c0eb8c33053643945e6910998e2070c3ef8ffea1cb022c5e68087149e294c9e4837b056e1ed43cb81b51916027c7fd8c7105560c84872936306c6470c3b588ff048e508ca4184db267a18c42f18e409ff7070c6fe41d79ff6022c1498c9b1866294c0d3837b2212327c3f086a7228e0aac0eb81d905ca4d8c36b8dbd030a4f4c1b1514798e2326c6198c9f0d4e1d5482a905b0c324c62884c2930f2e524c155910910561f9476f8c9309b614ac8224ffb8116294c14981a706f6451c155831f1056413c17287e50286053464984db0a5636941b18ffb030950560448c8aa79701a40a75147811630cc638829319361f948a387b50eaa1a9c82d90550c2a4c669128770a28f0a4c3f2808b149e294c64f935901b250549e5808b193e1e5c1bd8a53149e1f949ac80d9282a0d8c15781a700fa087430a8a4f14a607ac11a82b7030a02240418c8b1ffe3ec40ce863f1076172446491b70cae451c98c902aa82b18540d3837b06ba08ac116942305ca1c643ba85c90bc6087401e92ef26824f940928184a7970a4c3f2808b193e03649ac86150f2e0dec1b182af0eea022c64f879706f60d8c15782930fca03649ac86150526326c0d381eb046a0adc7ff8fb11c320864826862d0c52322c0cf883b119246dc8a383dd20554f260458c9c9ec73d8c8b5c06922d54d0e006814e8f8f004c06941f5807a0baa045d34303ea022c65e87c7075a21d4879832b19060e2c9e48cc10eaa47343dd8c4b0d3e08a41ce80f524cd4f2604593c9011232ac0fa87c726861f9406c93590c2a0e843cb83ad10ea21941958c8307162a7454c93caa79307d40458cbd075a21ec40d818506f61284a2253438f8e07d40458a9d030a0dec3f28d6d26860aac884839906c604ac09291d9209f0524827534383ea1f946b6808b197a0eb443a886521e64d0c625838d153a2a640c28c83239a330406c83a126b21854a0a8089279232aaa0ac08b03ea32f49a18c4b071a0eb443a90f3239a33043f28879232e21943e38e19282a0864049904d0c5a32aaa0ac08b2686312c1c687c7034e2a7454c818506f650549ac82e50e9250b2a0aca9d1532046c0958125282a05629a1c28d0f8f07d414d87c701162f9404381f5197a1f94199862f222e36bc674864b087e12849a1541d8e921a7c3dd4be390ca209a3e3c1f5011606145f2808705360eb443a90f30fca5124641946707161d541ce905b0f761a7ca0e4465873e51f2045c465051a07d4045838f06da2f8c1d3887721ea1ed43f08465030a0dec1998397222e1f1c0438ce911cf4ef4067914b11ce06025f1c465051a2f8a7ebd14b2779) (q (ReplayFast.packedGroup 6 0x2e740c2813701160dfc3ca83a1227252f409d42ef87421f449a08515092104de04582ef27ae022c14c8b9d030a52cc341813713f248f45ce81850afa022c1bf879505de463c94f86650bd21cec16e82cd02f202d4427931d06c6294c527941502fe4bac99b91468d0727e409b923d173a06142be837f237e4fac3d986650d064c729f5c743173946fe2be837f18e2327c3a187b317664ef409794ba9767324c45a8e83027e502c49249f9826e2e740c2857d01160dfc60d8c0718020eb443a90f311b61d0c60b83499cca4a7a09bcb9d026e0dfc0c289fb02761f4c0458298827715f48c791090cae036209bc08b17e230cc1b482ef189a0e3c1d1887b103604dc19583991766021c9bb8c432792036c06180fe826f022c5f88c3306d231341c783a310ee227c42a887510ca43cc4fe89f9173a06142be837f056e30ac9f581eb0eaa1d0c3de87b30a9614fc33280c3048609042398349044600e42ef82ff034604ec09b91bea7d70ccc1774b9d81160bbc5ce93d786560a52673c08727e92e76045818519ce2e7460c8c9d06d24fb41d1887b10f2206c8cb93d71956022429994a702ba03fc09a8feca7af0bbc045829926aa1c049f58298973b06140458ce70f6a0bbc15b8b9d27ae52fa9c9d3d9012d339e045818506fa0bbc19987df298248f49c98c191982327464182210f1e0da41d193770eaa21d465b90f304e2236c3de869f197a153c04e829f03fe08546738089195612ac1ee91a4a7270614a6092492725339e7038ce704da02746ea82f302f637ba9c9c78d29820bbc199808b06fa306c603939318021d541b683ad10ea04bc8798e550a9e51a414f820b05d953060458c4b297f2fc49d58c32a9734b449648178916b14ac64942ef916a52e404582ef297b1f4c14c4e7b8eb239eaa5dc4b909d6139c29b928c9023204427e546586fa04aca3254b9830a0bbc3f188b529671d0c2be837d1ccb1c043d94c3ba32e056a45ac8b50fca0bba45ad4b305de30eca5c88b5071a022c60c8369075221e43fd88770442061445a83690d864f0ca5d80c31cc952ee3a486c315321c9c3c285330a5632ac65b857b025e12ac1ee92ed0ece439c4694e6590aa08f40ca8e6505d605c467a54b9987652cc3da8185056e06d49ebd24906fa022c6038c0f27ae46029f9d3f3268130eea5987b5030a0df415b8c4b186606d461d83ad27af02249eb54b781864d3a7c8c48f0922114c7c8549ba936032c17254b38fbe0bba908d18b242252b2177c08b05de0a62a4dc2e50be20ba28fad1f5020d0bbe9aa88b905dd518e3a4851ea34b1244245817f015d2a4e22a849285df52cc1778cc1193e022c60d8221071a0db40458c1b074621dc42a93b485df0614a5991a501160bbca4d836904420e543c794a110ea2a4c14f8d6b0139399642a837d28c608f467981951cc9526ea59808b030a469417794918442243c64e543f80ee053a177c37d180e4ddc6b68c13052a15ec9de82ef22f2115406a51a5a966022c0c2939304420df415b91a51982327c9ca949106ee0e34656878d193e0eb429988751ad638648228295013a083426d949aa34b022c0c294b32726469464e8369072a1e3c110837d075a35ac43a8877013a215414f943f2779469604594b327261c9c11091a4a87f0df405a8171287d52d69f282ad1f814e4e3938c0718320db48c0887721ea4e4aa59cc4b29663132827c399209d52ce619808b17e20da4a5094b190ee52be87a918aa7530aac9d4546390aa518c1a654ad81861a0412054ab810e2f92a53c37d0d0552968f5824284e30e5442e8270a9430e3c1d450ff838e071487f5487810e057aa34c39121e62194a43809ca8c70a7ca31823ca8c3021c0ac5443a2163f52313c2ab0c4d506e2528106a7d318b437351a586ee469490893b4a79305340c053c78c361dc291ec391072a3212872c61d0ee102be2b080af08a60a5a6e8c5e90bc61c32165c55f0ab61392128c0fd1ba1022e045837b030a15f487287b304a2069c91e93e906f60b2c928c25d02f148f6045837b030a15f487294190f6543963a1808aa02b206c0834fcfa7b2087447ac60d11e93c0625083950d4e3c023e3d2c900761f1a47bc14902864052232c3dd0a310946232808b0f2a0dec199818505560e641b188f704a24ef247bc08b030a15f41bd8fce8c33207c47b86e688cb022c3ca837b030a15f491e913921ca08a4147886b2226186415787e3224a49443d986910d12095c23285c905d64f0c30e812b28c149463ca857d224a444c435822906f644e43a082d108ca05e49e180cf0c56506c9a050e581160dec0c2857d21c948f604581850afa0dec1ce90e5a1ca0a6a8a3c4ab268944263ca935901b21854a3448f391e621ea872c68f1f9f1d0c3d94ded8eaa1e1246dc3912399232e7b094a101291eae09a93708c330dec3ca857d253e463c344825d0f560b440bc41d78c321b5a0b5c0c102d5022e0eb839d01150c2e06680b283c30de49a3408b83ae0e840eb808b221237b418581ff111631c464f8bcd11b63f3c91e81e127aa01d404388ca9bdb442404581d71bda1f7c1cc8293228d37b6884808b193e075c7af8bcd06ae4394043839902fe05f46388fcf03c6232e6f688cb192544461bc9110a213022c64f8c3303ae0e241ab93c906f644241cc8c7124a2069c1498215030a) (ReplayFast.packedGroup 6 0x316464f818518664c043538f0b0dc614fc2c188ed11de3c04649885d10c202d49e4817901b6046c13a833b22d10aee0c28f470116327c8c7929f0bd20aec638832f0eaa416ca63882d8b6e1a5a15dcc07193e463c332929f0e4e0e142be8299011631641b79371026a053464988b529ca2404481890921e621544168fab02b60d0c08d9413048508fe42a834d057608faa5fc5470f493d1e04594bf051a327462c83731936327c61986a71e8d52fe64e808b18b20dcc64d8c9f180e19dc14c87310f42244448b891d10ca1fec4009371026a53940a68c7107261d54a5f550d8cea1a0460b550ba7fa3ba2a84c36706d62dbaa83c38306c554162f68692a7e306549f85503873653fc36487d08d4b1a9431286e4aa030e843cb913922b21a2488454298a5650a28a6d14d1dd153fe2e488ff0d9e1f42939c37924e553f60218132a9f71c8c26082b4a9f314f427454f785660c82a7ac2a105854f9e1c793e6a9e7109c04b54f185424be2a77c01b001a034aa76c57922b153ae1b394a0a9a70a84a6954e98a7e2202a73c3dd0895539645a8c9329c71d4c3c254e186d651aaa6fd12b226553761b99396a9b7202c77454d989020602a6bc48722f1479609f91e4a9ab32f488e8cb6a9a71e3c3aa9468a9a333046258c8311b632f2a67c759226153361c5838f1909532e3168782903b20741d65129a2520eb2a64c6650e4e1ecaa63c7190ee107760ee828aa98b1cac39985aaa98718442e454c18fa64d52a5fc3a3220e31c2980c38d072a327a8f5d1af23d64c0211cc239058530ee61d88328cbf12f425d82b4850f0a1c32f51e587261d7c8f28e82a2cb17a48b254bd82420b12a59c69f116d050613c8140a90700f446542779c324b44794427384ee0d0c1394e658ae239948995443a5ee44c29fac5711dd14f3e37980d8a75f0a84491892510c221a43fd82c505fe054c3c25335807a04ca939c1e1227e4e5a933c5ad0e8d446e08982b4888301342204fcf8bc61d1a787c36d1d37510c1d14e65923620dc7744d2f801a005404a4741808a3c3a39dc01d001e034a168c04500860b920eac7d324e506d609b9483190904de3aa87591971022e0da837f0f2a04dc0c2857d073a44e49e7808b05560cac8278e9b06c651940a1822f03a909fe7498e0d01ee3bb20ead1250049022e0da818506fe4ef40da837f030a15f40ea8e65279e3f5c3ca8137011605c43f1827f06ba0e7407a92530daa499c427911a84ff4cd417641d59cca4f3c7eb8185036a0dfc3ca8137073a44e42be808b0e761d043d387e3224a07540bc82dd05a204ac092928f1a5e09fc7e793f483ab0dfc3ca839d22721cec3a0857d224a52cc1ae81d48d971b2c9d741d5873a0dfc07a86d503aa0a2aa59d125073a0d8c697822f04fa09ec9e193410ece4d0e9ca934301a94f3e045829d1ccb3f5c0da81850afa0dfc9e78e64a95b124c1ee84b0a91b0da4121547d8cca0902a3bcef51d6203dc71a540985d2012417353cf8e8606d29cac0130012035298cc77320b53f5e45c81b483ab0754a3b481586fe1d0c135c5790f65076e255863507be111a0dac137011606d4155839704d606141be81db06560a7440a945b1fae3302891d3c3062a4d0240ac26b036a327409b839726ee32dc07a93c884d704dc0da83970556022c0ed832b030a0a741be881504d61e5c7ebc6c506c64f0c13d8315030120561cb8311102909ae04581b503b609ac0a69015026e0e5c19587df062a4eac0c2837d0d06327c6498fd7121f1d4c72e426ba6e204da0edc809026e06d415581db072e061448781d31d360a44a32832102f605340a187e504d6448c2e385bd0edd448e891876f0b8a50244fc51238b761854a028024a02b301c60d93771825243e0da808b055648f40c2481585020602135c79704d603620dac1b5193a04dc0c2881529560a4465e808b18320da4641838b074621ec3fe881b10ee21541ce890f0cf21284a5b80c304861b8c06d8ce7843e1a7c933490f997a306434c86790942414437187e111bf1a7ca464815993a022c60c836919060e2c1d18879232e21ec40d8137294e237c40a8cbc91bf041c24d8cab26e2483409a93bf196d205625080c3020d06d60da88df102a0eb443b90f506da022c48748158116237c14e81eb026e099c15b8c071936020c03f88149767150428048df826e022c1488ce6836b04dc0da82910116237c5d993ab18012ece09b81b50522022ca59490fa72e4f3a46fc08b202906d60c2808b056e0a7446f890f0f6a06d4a3e490f830a0ccc3ef8e1906fa022c90b93bc91bf0ccc045829d026e0adc5e688df0f6a49cc0da8707013e322c3188e1091bf31c41998137056e1f7c9ca931911be2eca40ac377272e448c48789190446206c42c94b7295a03a42e981a3107a2052a59d01506da4f3c1c58a96a02b301c64d837701864e5c250901512314e569ca809f1c31526e11c87a09f0f1c9c7c3548587ba5272673cce70d0551f61d6887b103604dc36293c306fa03d49b88fc3277a124405a9484a81716fc2db8774a7eb0094315822f28f9076e0a481daa7d717a434a486d90da242a9f3d0ef0f7d4f5e1179234a527114c8bc523d86fa4ef48dfc12f2935451e3cd92928d9b1b3436985c89d3b05243e24b9d8eaa3a724fcc79927cd213e021804505d51a0e0438bcc826f))) (q (ReplayFast.packedGroup 6 0x28a42bd45f1de1088e1118ef08f430e2ca2147359ca238fc3708e568e5b00ec8ee471d891212042214683822619f639082b48ce3065c5e64307a216244a074cecb0f0d028e0748cbf01462f9c04584a1066a32a481c862f295103a604580e918ca028c5de8307094219c48c7866518b20eb443d87fd1f5119c60458b6f18b20e3ca84946a860f022c0748c6518ce316413bc38f03bb0db454b40e981d206141c0808b04ee1e542be929f231e17a4344867104520e741b191390e3a0e749b880f5224a044c2e486cd03ba0ad213bc185014603a4045867104ee1a0ca55838f06ce0ea443b90f5173d09de1ce822907024dc413b832d1ada38641b188cb2906044c01f8f29107e19f213bd371073a08a41c0827719d20d8c1838e1884ef4dc40a480f5073a08a41c088cb2906452c008800f007e05e4132855b06c60acc183831705161b342f482770cfb3ec415f90588ce3028c14d42bb8af60e04067937884473a7c07c903882cb17a47a340e9853a028e0c280e90576028c65f8223011631a464282a107020eb443b90f510c20d9c0b28cc10afa4a7c8c78727058a046c9284223830a03a415d808b014632fc1d688790ff621ec3fe887721ea0594660929f231e1c9c332868909421b9c3718623281a1a7c11181d907be18843a4876d0f0a14ac65c422395422a948d3416598d20d9c9cb40e9830a0aec04580a318d232fc1b383ad10ee43d460d80e919824a7c8c785e9053221ec40d839d04463214150872d02c9088e1d6839d0bd221ec40d81d302cb306c65f8697226e52da074c67722d1028e0f580e9051a028c0748185231e4a7c39383850afa1e540b2808b0cca0eb443d87fd044621dc430825d049605e408d81c1053e0a841b1867107325224615467187323202111cc23291231920e0c367058903a60b28299071e0614051918f075a21d4879929f070a022c0748fab26e2318c0a6822281d3059414c838f030a028c8c783ad10ea43cc94f8385011603a419781c104470e742f49371028a20fc11141c18ee6416c09b8fab18fd03a60b2836705320eb443b885510ea43cc0c280a3231e4a7c1c2838f03a60a64178839d04ce19942f4937101ea053480a81c101d20c1c111d1470d2d03a67ff8ef1149a072c02e80e88383088c05b8242814705940c280a3071e022c14683ad10ea43cc33881c10e6a19f4a6847359846473462941c1875a19c443b90f5011607049e68c6683830eb4338887b0ffa0a340e086650e6a52246254735871e44320e0c38f075a21d4879885d051a0e041cc867d15322a7462586a729aa1eec0a693650e92036c13a8273043e0704192832904160ac4a3682648cfb0d9c9ce4671875a21dc87a808b18ca32f411cc56d1101028e0b283ad10ee43d40458bfb0472028c9cb8c668147059414c823901460e3c1d6887510ca19c43d0910c8ce3320c3aa9371026a44c2051c165053208e41d6887521e621dc0458bfb01460e5c1c790f50f1e19c439a8667202919c67d5867084730a6413383ad10ee43d4430887521e6022c5fd838f0f1e31945488a95197a305c88688810cfa19b429f85471caa438c11c8c810ea2028c0e991c510ae085410b88d72022381c044863299cf044c41f47a1aa1a19e460c40e9908e205c07447358cee03d43d287a10a7e151c11f8ce70f7d1cb61ce81c105024f6c97c414186ce0da45fc40a381161cb41d6828d10ea21dc5fd90f321ea028c6338bf90cee47bc0a040a3875a21dc87a887521e60a340e98fff05e20e3c0a0853f0b06028c338ccb70ccf05349b840a381461e920a0c39703a60e3c87187bf0e921a7c93f8141054b05ec14540a384ce43cc52681cb108e205c6b5878f0ce2199c33b89db01ea215c77882a500ba03a4051809c8e5b074c7ff82f1071e1e3c0458c65197a0d9c1d3887510ee43cc52682670396211487a8861152a06246b5828d182e47148d887350e5a08fc1128856a38b19f433682392595293630286090f75215e0c49223039508e6152872d04720272429c25d05311ffe879878f291651a23e0c14b07d201ea38bc3670751154e1b687a482cb061404582bb0ffe0a440b242fd808e47a20b2cc71193e1d5462c82a107261e3c5288a4d1866471494f918f0e4e19943478c0706de030c11082130486153c2a9816302ca214c42b871721e6219443187c105fa0b0c16286a9006a066c87f51c598e2327c3aa8c59193a1cc419791c4a82b43cca69854f1ca9471682d9059298e1c6493351a58af645e245ac61b23891ffe0c282bb05221ffa42dc7490f091ffe5278a53193e0a4c6039491070a4a7c8c786fd0d0a1bb438180c30ffe469c10a81ff10b618841f383df192622d429e94150ea6391a42dc3090c3646923ffcc33180e08840458c5906de1994121885b0ffe0e142be8a4f14a6469c0ec94ad064a18841ef814d192622d43a9853d208552b60ec83990c36122c248845501b603cc05780ff22ce0ac418c807d02f24b4c022821ca92330cc1499491180d4f2624d8106a60314cc0af434d84420dbc1a651698e621e8289bc657046244da7a3d17908a61a5a48fd4ad091d23b643082c4857706147a3918f0cca327c64d82bb094223b4638828d193630cc353891f11b523b60c28f470576463c332929f0e4e0e142be828d11d93c2e067817891db0e6464d84a10116) (q (ReplayFast.packedGroup 6 0x387c97c8e40a91315742ac84e6a6b74d6c2c64fc79f8e22eaa41c58121c5078e7e885a503c551b622a848ca8d305240c0545fa58a124aa29c581288f0e3c8d0544388ea0eb2a20c01b001a0352a1ac57d0f6550ce1c78fd2a81b1584245540786f2302a9dec37d27794d76015858526b9500605693a8a6bb1c049ae42ad897a0ab28a5c08902b90abe157914aa7df0f7c31053e9892e2cbc9718b0ea78b103483253798d1e20529aec8150fbd4d5e24b8952a67316042c652e1a5c241bc1fa908ea62338d47bc81511e6d4c0e9708e1f25f30fcc71452e18802103482f527f86da528292cd4070a3d494624b849f15a148c61d6858126ad488e5c480c1164947be1c7884ea3d745443d15007809a401a8e6c75516f147161bf92e70f6546c62c0935ca31313942738745079545ee0f48516a2db0f2c00785c8855b0ab48b651698b5a4c42171c88505c5452e39e8724a26f04c404a42e389ca0b8c2714e89a5fa1a6a269c4d31d112d1606080c31689435e1bd917aa0fb5104818501590624e0a804d0832146100471a4ff786ae0d3c1764fdf87361d8ca7b42d385a64f127d3c79705564b827c5cfa71f1607bc0f98dfc9f1737c40f88f8a9f4f3e9c7fb81ed1c213e4e7ef8f9303de07cc7004f939bea07c47c94fdf9fbe39040f69008a00f0dec023804b27c13e3636194a307360fac3b487d09d970d741a982ec8a1f143c7a6402b80563abe2c281849d1f0da41b689e49d0f15a4a474e7f897245e423b8518995344e4a00836295271564245484f86da41f2261cff5207607bc0f88fa5007e383a057c3911f1900ae1be86c30f2e16141d093c3227202bc015812f0af64494427934115264f8c65484c307963f0c2728cbf8aba124a261c4ab268a12443ba943f0e7a130a654c53d09564d1424784910eea157420e873d09d5213e0bd94b4805700ac1be8797074244e436193c305561d8c3b4836326c60df409793bd0af60934892943305d904ae452858e815f0aec015c37d0f2e0e8489c86c3278600ac07a9371260602bc5498ca91cfd02be361802b26e24f0c65f82ab062a3b2a015c0af06fa1e5c1d0913900560aac1b1812b109e32a636193c3260632a2427c0ed015a17049f28e9d27dd04ae1be82ab0d864f0c3a4812b277a01141768727075a21e43fd90068a2714c43c3402b87421b0c9e1837d0f2e44e4015930326823a1c9a086c327860df400680090256053c28a85130a1a124c2ac945302f100ae1be802b23d24ef2015c3a100561b0c9e1837d0f2e44e40088e8f1d5e1d9c3b0884ea00f14c43c24f4786d20db45744eaf86fa502c05689f90eea3abc47a8f469d1f0e843cb90071d1d128e29780890946105a747c3a102561b0c9e1837d0f2e502c05689f906c61dd41668e8f27793f5ea1a83ac9d1f1614918804703b653e2057c37d0f2e0e8489c86c327863a3c1558363015e03d49b8822f26060c547658e9c99533f5c9a040af8d864f0c74782ab06fa1e5c1d091390fa632a40579341062a3b2c7ebce9d08aa124c24784ab1f853b2ea32923c815f3a3ca5187d30a620df43cb83a105560d8c36193c30e9202bc09793bd0af647a4022856305da12cc39387851d9624044818495115643d4a2383cd1fae325c8c58c049faf15fc27e4e8f8d863a3c07a930326e20df43cb83a122724f0c7438cbfa6e203d465f4ecb8a623f5c3c24e8f8d864f0c1be8797074244e43e98ca91d1e4d049de91e91d961d9c3b09015109f0df49de857b109e45e43a284530b9140561d08797200f04ac1be93bd0af612e4023917909d60b340574fd7a1ae163a765ce8f26820e8401586c327860df4a0580ad13f21dd447a8ecb1d5e3d1e87d82949d971b0c9e1837d07423a3c9a0940b015a27e43ba861b0f2e0d8c09582cd0e16122c2ae855902f2011c2754eaf86fa48c49de4e8f8fa632a41d086c327860df43cb913902f632fc743ca931cff35ac06a93bc9527145454992ee9ad7004c73f4cbf8d864f0c0068009029e145465ec70b092132a653089f113a649244a74c4989324fa260bd383225a4dca5fdc38f176743bc7d54aa5819219e48f54a4d9766220209dc13b03011cd62bc91a70f5d17562b78ee8861317c43a3422387361f3a09dc68306c5045e1d08797070a44e409d40a381460e8406c9359030a1e5c08b829b053a08a4142838106c606047eb8682822f0614051879707422934146823503d603649ac8fd706120cbca498fff04464d0408b8e9f03d612042449039205603f470c820d04323ec4552904c84470e040bd868306c6470c125824704463a7c8288fb108fa068481584b110760fb492c4309830a028c3cb83a1149a0e0489c813b1fae0a340f580d90d3e4d641788bfb2682036c60b81ff042e08548c4830906c6087c2ea84810912312439a8ca901fa129474791ad1d5d32a680390b3211a10048d64c49993632f46249181071a4ce260bc0a30f2e4d6406c83a103d629347eb8bfb26823b7c60b8e9f05e207ac6548fff0902122481c902b235a0fb41fb853d208932a61008e19090203f481c4c1781461e5c1d08185070244e406781772386449415893e497f70bc40bd831d0d060c548e182231ffe11f481584b1173f0fb48d64117890e045a552c03307f23a1c462411782ee470c2b181170cf92a4618a832e8d070c643414a4da776) (ReplayFast.packedGroup 6 0x338423f8cc904da0624ab1926f19be194435888e325961c44671956519a52eb60d69226909b079c2028409081a0fb40d68077244e336203bc5f10bda17441d7847f109a014403b807900da33346688cdb19be338c66485ff08fa3384328826d03a255cc67241d183121c4417c85ab24ea0742426c5f1077e156c2af93150b5a11fc1ad881719b654340c048418fb633a240bc1ad0135079e0d685db03ce33741f692268bb706342f392a083cf102c20383ed035a364c6ce8d5f03ce176c69395731b5a4b6c6a582f906c20d6c23e847f1b520a2c686826d011a2eb22edd573035a0d6c1af832926e23d7a0f3d5731b5a55946d587110bb60ebc1df81ad00ee210428581e723aa17dc23f8d4b1b5234340c4805704da45f417881d1108a211c96588170ca2369c9948cff01ee21328bec55b0abe45f427546f58dea363aabecd5f1aae345c37091feaaf7357cabccd650c3f1e046ae41fb8f361e641dc861e835b07ec0d655778f321e5cabac61d0edd06b610581acaae71e643cb956ca78f1e643cb93c6aae30fcc944556f99b2103c66d556d8c3614243b7556b9af61e046b95569881a35c26ddc77b1b7555963cc87952ac9559e3cc87951b1a1dec6c5956585b60c22aadd157241d55463cc87970ede1dc427782f1254d552e3a98dc2a987167c6c852a7a352474a950c79b0f320ee4a61528f88020164953526f8e0654126b4c5d1081a4a82692c3b9116910be2ce8776841335240ab8d14835b08241068cd31a8206b46ab954d251e356421786110c2e35a46af8d6324de553430b8d630c22357c692954aaa931decaa4954eaa9755343088d5f2a965542947d28f041e357a947c1ad1aae55341068cd31a82015c200928f254e55469868d612a0a1c046b6528f8db254146b086db0dc2358c6b68d5b0c2a35a46f9c7950f2e4cecaa741ad9a8206b46ac820f1abe17441068cd307ea182c02b81eb1be6083466983031aba1e543cb86d92a0a35843708d6d2676356a0d6c79b0f3206341dc81ad1abe179ca6141ad9a8208241068cd3085e35a430483b903d610340d686171ac634948ed926f8db21b6ca828d609a4b235446487932aa106b63cd8799031a17240d69566885f1e643cb85150c361dba104c20d03d61e641ad879706be0c7c1078cd31a82357c69285ff24de35a4947842f1aae556c1048d590c3605543bc85091ab9556e3cc879723b61b64a82913d2aca3582104c5ff00ae235446491b704124412217c20d19a6083c6af928f00ae1e6c2b0855b031a0edc2f988b51ab24a9caa686151ac606341db855b0f3615842f988b51ab201341068cd3041e357c94781eb085e556c6b2442f8bfe173c3c0932f0c6635746ad86db085e3582aadc15509ae3572947c40d0802355c6ac861b2a9949be1068cd31a4a083c6af926f0ef6359494781511a2d49be1078d5f1a8207ac692923f119223542ff820d19a6095caad8d61082649baab3c7990f2a1dec1848d64aab7083c6af81eb041a334c12b82551ac233dc2348d572ab6552e20a954aaab717346a08d25247e232446a87490bfe556c31995532acb1b6c6b155058f361e54a8255538c2e5534aa955638f361e5436c86db2a0a337aab0c47d19c1557e200840d1add55766bf83f519d1556e6a08d251ab223446b45559aab2336c6c183f51ae55566aac8cd507fe35baaacc3f10816335aa2ac7990f2e5152aaad5551ae610146c855578a321dca47ecd5d07fa3562424c8fd10915556204840f1ae1554e23e8d70aaa305ec684554f8efe3572a9ad5350ee555363cd8799031a0edc2f985c8aa971dec6ae954989ae3592aa3c59f0fb555163bf8d68aa8736146ba83f519b955062e885cf1af554fe2f790fca2c7127433a9162aa7b19e43408b3eaa770b6490a51cb8bfe472aa9cc4752931150e1c785690a850cee1c683a9067609d2a9bc6a71fa554ce1bb867722c5483e01785d7241d1d0616d8740aa6354c4a998e32aa6b0bc4882552faa5e42348318403212954ce831840b212954c6a988e4907ea41d2a98c3f107fe3892a97d52f20ea0fbc856552f879a0fdca974ed384aa3b4a8e9c60b23a554be83683f1211949a61c7858324d249faa96c831222154ae87790e2aa5315cc27155278aba15642715525826613a2a91c49f092e2caa9adc58126b55486298858ea7030d9c33b9380a1fb15cc29a90fca7c30dec0d393e0a75b0dec1ae93aca52b4bf4349879b2529479615091e48a870db42a1936caa3f2414a47500186da19dc8009372aa3b1b8c3fe88c0aa3714b42c75519825621f2a8bc6bf0915545655f930786ce2fea291c57f0a46162a038c071260d07963a9850483c707940f15407872a46c2946c4eb09ce1074946416b8ade05aa181c05906054f5e1b594069f5b00d47d652f186e24bc28e8c0ef27ad3e5601c8f948f8b0dbc8e8406f80de1f128b1c56922c5544e1e282ad004954461c98c26a9cb0daca72550f871e0e545d74fc78b023f1c2c5550d8a1652b2616c38f071a0e2c61655099c3e101472054f986ee1e8aa7bd18b16a9501e1ba9406a9cb202c0b754d5a1e650b2a69d13f231553468c58adea96f457c24854b58ac2123aa56c07707d50346009800901a1187e30f85c8a957139c2728745258552a67e88516a92338241f98e0aa91740741fa90268d0f17241168686a5f3)))) (q (q (ReplayFast.packedGroup 6 0x1dc19881ad06aa0d7c6ab8469102e33da03bc741084e17e419886db0ca2079c0d6807711ae23548ab88c911c255945ec85d119aa338c2349289198e2ea46654bd9835a4ae47af45d1aaca455c19881e7035a17443c98d431aa211a49448cf11a2a2ea612a953a8ba317e42e881f100ae497c17891570662079c5ec93c7241e35f203bd56507720cc40f3879b0ac2156c0c68bd917d21e045d488b52ae636846a4930d00ee34325f4cce31b7e4c346d08d5097b35594311917d0efe1c2c8e34ba99dca368a3a0c42706621b6c00181e71ade335c6ac874122ae235c9868d451b42559a3a0c1e7035a11a467d82550e8248546c582d92512346a40bc25501ae46fc90a44278006108c2cc8d58884700fc0368427102d01de66d842300ed26deaad88d68ba311fc6834599835a156c2af919f040a138a198c003066249bc6c343318bb60cc49378da6866349bc198926f1ae636da198cd9f0f0235ec6d942cb800636042ed8d930b3207f66cb877b0f023664ab98d9080070cc400185d1136e26e416581ad244e07f416c8d5a8597000c19885d11b2a095416549c580d602524dbc1ad0be226e478682cb1b29174619883cd0f3615843cb89b70ba2183437989c491c703d424645d1936e000c230846311c6079c0d689b90dee369c68082551e1a3f8c90a85f11a1e358416c85d11751238e19883cd0ac25414680804504aa47a4246400386620f343cd8795000635d42f388e31a3a35da4e2c6d7050a12324dbc3cd06625032471c3311ae2238c2338cf891c706b40018d750bce3c32001c00311c635f46ab89b71b4233540f88d4293731e6c3ca85ed23bd26de8cf956b085e35fa001c33103ce06b40018d711372346418289b71aea17f4aa089c519f24ca46bb86e10c6623548db8ba92482342a5d4c05f25d1271600181ad1372346402483311ae248b42338d76936f000c198879b0f2a179c4e28d77136e1a4a4dcc33100061e6c3ca89b91aee17b43498ced0dd635fa4dcc331000635c40f381ad0f2a26e45ed868108ce2ea412a8cf89373000c4e28d750bfa079c1988d71079a111c4dc85ad17b235f45f495511a852fa608d870f2af92f6600189c51aea17342fe81e7066235c4370863311aa0f340d685610f2a1e5c5ec8ced1a86014c2464bd9a36e23241d88189220a474c3ae875f0fd219ac5f449b98662000c6b881ad13712f1e306940c938b06b419880030bce35c44dcc4671e1a33e24dbc3cd1afe1bbca064599aaca356a001c5990236156c2af930b00060cc40d68f0d08c20b2e2348cfc8007166419881e70f361e540018d950bda1a4c36c8d1f1b2617f48ff40038b32046c165859902360cc40f3855b0abe13ac2f88df3031a1e642b0879b035a079c1e685f1000614dc29a89b717ae172424e951717b1000eab285f1079a06b43cd85610f320d6c3cb835f00061d244e289b917c21d545e18321239e122a4e2c7490f361e641ad879706be1d4c3ac89c5178e0c848e7940c800717c43cd87950006477e12b869a80071e5c6d39261000537ce3cd87950f2e17f48ff86d90d261f746db45999be6118c6f9859908c206b48ef8e8505b217b40fe82551a01477e0d68d61265233da6f9c1ad0b320cc46f98d9508d233f48ef8331079a079c0d687951e1a09542f3844717b61a045d451df84aa485a6f9c1ad2659347e37d8d9a9a3b1a4c374940c99db0f34a064599866234740d6846108c634849948cec86630cc42cc85211af5166619885211b510cc61988d5d0f2e1e5468f85990e161f6a68fcd6d0663347c6f983311dcb35cc6e143318662347a6d0c7990f2e1874189877086630cc46b9c5990eed0cc6ab2855b0abe0cc427545d1911a455caa143318ba2079c0d68e8505b207f42d685ed06620c4c1028d731aea369c12a846919fd35ce6748d5503e2554268fcdf3079a079c0d687990f2e157c6b98da32aca36847728d1f1d0a16b43b791df0ee13b961e687990abe1e5c87c8ee51a9137ce6f9933b035a0b6419a533b9be65594913c55b0abe13aa3adc75b259537ce6f9870b1ad9471e3bd8dad2675075e3cd87970506075a6f9d227262a36946f991c6aa8737046bf95711a453a160248e84a67755946d053158f2a1e5caa352278ba236746d68dae9be755946f98d6ca38f17446d6917d9b5e3eee3bd8dc09b5b1e543cb933a8ba3174421d8dab9af636a62af855b09c535ee0d6830505952ec65ee8bd90d4e2ec22e8c1ad1f75079e1f681e71af6174444295591b5636b46d4955c9b5b36b41fd83f51ae136b666c83ef19a936ae6bd83ed110a079c2e8955919ae35bc2038d811b1e36a62cc87950f2e1c143ed45d18ba235ec0f383ed110a550a2e8c1e71af61744aaf8cd707e633526c1d1c719b210046c04d7b87da06b404f4bad881e0fdc6c2484d909a2eb46c183ef1b212eb620183f11b0121366b78d7107ee35ca0f3c3ed03ce2eb442641e783ce176c1f68d7b110a35d2693c7951a4e36ba6bdc1e7082610543ca8d0d1af61decaa495651b2e36846938dc09af70ee40c6855b0f3615842f988b50f2a368c6cc8dc31a4f166438587e49a1b1e643cb8d7311c655b46be48e38ef6355cab28d7a909b079c66a85d187da22120f3c18d0f321e6c1dc884d0b92185c2fb855b0ac222d40fd81e7080a10342e883af07da2eb466c8cd119ca) (q (ReplayFast.packedGroup 6 0x167c2eb83f11b1d226e1dc83bb076e0ef437a952f100f16542b1442387720eec1db83bd08621254211952f0b2e21342b14423876e16742c984228a5b226c01185210a5a201a4dbc3ed116b16ec2d9864286630cc41dc83b714dd226e01183ed0b7616cc1dc889b116a101c1f78405136e38cc5398e2a916b226c45a881693731034a4048b5916a163a44dc89b00460fb42dd85b307720edc53e905d20da26e470e840114e6419a53ec02307da0ee41db8a8514fa418420989b91c3529f61dc83b7150a29f48314a8580460fb41db83fb150a26e47124a8580460fe41fd83ed076e29f44dc8e2094fb008c1f685bb0b6629ce383864294df29bc70d83f71c3929be20183f11c4d0cc620583309137226c40b45f78bee4442535c2ab06f643224dbc3ed1371250ea6993829137008c1f684b1092a250c011889b136d250e24a8023128626de45e951a9287008c1f68831137226dc9788942937300640088096936f008c1dc83b726ba418c71284010e1241ea4a1c1e11285256e2b886f1264117c62cd859d0b26366c89245d7a98636922ccc4450be2110a011c599004614ec2eb40238046205e73287da8047205c01188b5917a226e41890f526a611a4990402380465482441c3b9077612ac2f948418a961632416c0c11135205e01192b10863205c2cf85950861205e1db906d1ae21bd2403c5710f3a16cc2e283b712c21f6c04588810e8e246c274883702364442388c59d20d9008e2cc80230e220de429d8807123620dc9a38960900f15c444087da8e23008c29085710cf622f429b86218e22162a011c621076e059c3ce85b3004600442e285d712c2022c3a395248fb725840458a1c8deb165c8924621876e1f6c31086f48fb71c4424a83b925fe0eec3a0c17b09191c462c0857f092a0ee41dd8a8f09161b0c54284a712b51bd62b885310b1519ee1bc883121ea46349a945f18c8202522ccc5f114de254c24f85f114de54842cc83b70c4322f441890f5276244422fbd13f264117ce361848a8be316642ebc3b7077a15cc2eb84e50bb71c9c08d867a8baf0edc1de95288b330de40b38011003e14842cc895301a603049a38831107222f448e9367264229bc2ce83b71d4e11842cd8eba8ba31e5c89245998a4216641bc857114d614d453785d10b1516661dc83bb0b32176c535853514de16042eb45db87720eec2c185d794fa122c3618a7324e6254a2ccc599092a0de42c785d1917a20c49a389528b33166c5374431876e108e6bf912486630ee41db841107fe4172182c03b27fd06b62d6882c80f3174c319407786ee19dc2b487a4805f186c469400380f200bc03b8d91000655340d684411ab60b6c6cb87810efa36643078d9285b3022c56a42cb89e634a203bc2cb035a000c220807705b60c1468b82d9035a000c219809e85b3055c66942cb835a01dc03c800308820b6c6ae4077835a000c03c80770be63a142ad855f09cd01de03c800300ee10c4abd41e78e16551a0dbd54f2a8a368a050c37922564c82017c4950006553401785db178d00be0db8003092a22142ad87950f2e00bc29d87dd0b4100be001802f110a06dc0f380a10f2a1e5c3ed8d6c83cf1e543cb8437108106de0d6800308823b4c9de8885036e14ec0c241b7800606dc24a8885009a112c91d8495000622140db844b014206b402681e706b61e5c1af855f1ec20c7caab41e7800606dcaa685f3076e1e640c693370c4106de0018885005e17cc1db879b0ac2156c0c688b5083a108466d80a12a8a3372017c079000602840db954d1abe176c306802e836f01e403e849500065534311807707be112a050c0030be601340d6855b0abe028203cc0770a76000c0d684411da64ef40c24077910a000a017c4952819000e0d68077092a000c0178f5f00f20cc204dc5310a8500be01780030bb601dc04d84611ae9026e017809b00ee079c0d6879b0f2e1b842e681b71a864c343a088d504ce23242338cf91e1a3f8c2d68d0b0f2635e436b86f71afd06de03b8461005f000c2ed83b9013601dc0f381ad0f361e640c689b91aee369c01784631a0201141658db10c2e17242f88db3084635340f880571fc6095468781b701f6023c40391572512348416c8d60884726e400182cb1b6206b403c9190859726e403b8003059635340d68f5f0d3e125414042cb937201dc6bb84631a02000c2ed8da7013600bc0f381f11eae3f8c6874003800635bc03b89b908c2361a04dc003035a026c66b803f012a01dc24a85612665026e165809b1372337a04dcdab00da00fc0d6809a86634644140c2812969026e215809a8627338c3bd878119ca55cc66d42cb80ee0b2c2308cd4859706b401f8f5480ef01dc16583310006079c0d683131ade36141d785d70bce1bd478e95651a36362c94488830846363c3828644884717dc306860f0c2636246c68d450ca21c440c487e8862701dc2ed82cb062655946938da88627176c6af4077800601dc1898d6f2aa635e2189c07705960c4c0018599084635622ccc5990847108cab045998006166466b431380ee0b2c00183131b121bd4ab285d11b511bd60018d588ba31bd46d68d8e862701dc165833103ce06b42e8956508fa36e418986d9262a36f2189c3131a9e26dc9864313a5b60c4c6dd474183e2015c8e545d180ee0b2c23e8d62884f1e046b240778596) (ReplayFast.packedGroup 6 0x4c6c68181a11b6d174626c8d228b8b16b43b743bd8c2a55421dccd6d002207ac0018d3f0f361e642ad855f013e33a40f981ed1b5e35540c786130c8e172491785e5077206f427143b99afe36dc2308d9a876f12e429a84e2825705e427284e7008e17bc1e5402386ba0d4c172401f803e008c75884611d45008e233846920c9007e8528ebf08c641c200cc36b2931004600880230b890046298897907720ef4008812b14d200645308569003e4b8c45f8a2d0ff60edc39387850e921d4c2e88a4a876f25e44a9898b003229842b4801f117a43d44408a11076e0ef42bd8a528033254c4bc8a73131500465e38979129e2964253858f117a43d445d90f312a6262c2c28019002229a43f18581217224a44f88a2d14e629842b480771102274c508828d222e0254a1589b292f3510c00f4973875a129ca8c496d93c6259624f9518877722e49bc87e2803f007c1dc83bb0b1e1254245447588ea21324a9c585256124f6253858e926334a427d8dc2909b0daca50480b8b0242e23fcc4a7072a54da2f8c58112f116ee45a89288b674aec2c445999bf607b40f9901086071fe43d2428387f2104c70d4023803e008c86c4037a276462a00fc5990b8a060c00f40238b360c0a00fc01f0ada15bc2dd89a8803f16642e283030022007c011898b01a6253c06085b3093614ec5224023804600dc2dd8282806f1b0c01b45bb8b32202c2e240238b3217142f885bb1262008c405896c8b77213444d80230b75238e060889b871e5392426c5990b8a0c0c24d89910a724ddc4cc45f18b3217142f883028b7716642e280370182030c44d45b38606166c1818cfd0b6516662b38599109a16042dd858c8df32294a9045998d3e213424f80370d8e24f41ca85670df23f1c47183b9003200441db85210b31238e24f9356909b2f1c53480370dee2f1c426849f12e52136426856728861632426c037178e1be41dc83bb076e0ef42bf8a8f091a036c4b9849f20da05ec37685192176148423492bc8df31be401b45bb806e1a7c45d90f30b7517460a6851e8b8338942e08e328b771efc1c783950d8e27c201bc5bb0b8a259401b45c187e639422d9c593224900de2d98ba9006e17c40c245bb8b6600dc2c985d08b6717042dd86d70b66238a349d51d0b1d16ce01b859b0b65188619b93968b67171424a80370a421a7c2c788bb1182231c87987fd100216cc53981848b6717142b384950c4216cc2c087bf24fe0cdc8b18a588b672abc19dc6750dc500de181803703090cc61ba8aa48507254c55a4037a8760c0c2e2833b175229cc34f83310b8216ec36b85670b661a4c24a83b9076e007c1aa836100061f846db8d7f1b1e34fc2ec8621109a099414184cd1aaa00dc691462194c250cc55a433b8b76170447186d70ba215941dc83bd077612340bd851901b60c0c2e283310d3e0edc29886211176231c42e880119c611144f9833b1489338e1dc801900220edc04b80950432110a471c3b90776238a4b2c49d12c925862b5896092cb127c4b246218c42163a665c49d2a452fa62008e1c97b3162445188c0978f3abc5d4c79728752a7639887492a3d294e09784ea937b00aca2c499fa02a22f2441c7d3137917ce1c1868f29d904ae4418a45066214842b385f326aa1f4c0158a61142204ac44049618b12454c97845f3892a17ca403c12102b517ce1dc83bb0be5171640385c48fb70e0c78a45c58b8a1f6a43fc15f232e21e41d348179752522c70845c594a62a742e2856d0e620db44408ee7123a0d0443f4807900e29cc4cf4807902e2a743ca83bb077a15e42b145c58236201c2bd811b0b6617141db83bd12c2022c2758a730e8d28767de8788900f267c090880714392a161c28178900f2a144034ba9a92210042069016950b0edc1de87430af213aa53ec7e3014529e60e18ffc94e71e542be912494df44b40b649e386da52624dbc38f236126be37c80d892f3127c2c64101826a05440c080db020122d68cc8586860715cc18145d7a22e0cd2181c5d7060612bc45a489b93523ecc4bc43038bae0c0c384889b116b175c18190d90dde168244dc3311135175e45a84a90bae4ab240cc4a11031254e01189ae8baf22d425490d907720eec24685c10b76175c07a86d6916b22d4181480b8aea1e5489246f58aea1f542d045d78f2e1bd2181c3b9076e0c0c218c4a908850c0e1988a4507720064008880b092a167c2eb84311b1e36946d78097060633a2405c18306620ee41dd848d1322254c1b5817b26e227cc9a3838d1015226e2ba857714f2008c4c8484d8cea1a044f1480780462a72296c5750b410cc600883ed0032025c19883b7077214b4403884d113504ae095891a91370edc1dc852d136e201a426c7052a61201e97083ff082a102c830452d8662213440387050a5a226a403c3b7077254c2296c3b9076e201c1f883fd1c410cc6198852c91370ee41db92f8909b16cc2dd83ed109a0edc1dc93030c863902426c5b30b760fb41dc884d07e210243218e2a909b16cc2dd83ed076e387c1dc8e1b07fa190c71048079c36102471545d787760ef4403452d87720edc2968e1f1c520fbc71a452d87720edc29683fb080e417a296c3b9076e41941fa908288470db4a9c858e8047008c296842307720eec1de85d70be216742c983ef1b1e158a2ebc89b08460ee41db884d092a))) (q (ReplayFast.packedGroup 6 0x6844628cdf046a0ef63808698862709b402e91ca837b06f4189884319b90c4e03187950f2e1f740de8d9300c60ee40018d351a9607b40fe87011b4e1ddc1898293077a119c67f43bd8306035a189c7950f2e2f245ed8bdd15a249fc07e88771062060c9a98b4883fb018c0de81fd085e364c6ce83bd175907f61ec884303fa135c1898413080a3352189d56919b107f66c18313082607f21ecc84307b1191e1a688768ba31e543cb86f70fb9142e00185d30b9e34ea1dec50b1b26367420184111aea0ef466e450baaaa0ef41ecd56f082610546c843bd80da39e21dcc06307721bdc0eb43b9a81a07fc140c2811ebd0b2e020806b2451081e2ad855f249506f603181bd0c22156c2af842f042e262a0dec0630f2a1e5c0de86ef0fb906f6031856109161c1498a40638772018c1658daf0a16363c6b68207037a0ef46d283ff253233a21decd6d059636bc10b82cb1b5e35b42858d8f00c606f42f287970abe45cc6e183d91a52147c27d8be0837b35fc1f783f11b3606f46d2420780c60b2c6d7850b1b1e35b42af82070c1e515434a83150a320ef43bc420780c60b2c6d7850b1b1e35b42af82070a2e147c1de870f07b3480467483fb1321081e6e1820700c60b2c6d7850b1b1e35b41ec8d290c8e36943f6821b19d255740a885d08fdb35b42858d8f059636bc03182071b860f643238da506b60d7c3aa8bc30652184c3bccf9f0e1d191e6948dc306b60d7c1ff894f19d23554194821b05f22f0a1ecc063059636bc2858d8f1ada3ed46aa8755220a211441e83d91b4a0ffc3238ce887b3018c1658daf0a16363c6b683d90e1f487caae43d980061c3c69f420780c60b2c6d7850b1b1e35b40018d3f09de081c6aa86951b8613c43af83d91b4a441410d88452aba20f4387c4d709b237047d68d228d2b1e643cb85ab8c1e1dba1ecc2cb1b5e192c2858d8f00c613bc2788da50a7a12b46cd940d07de18347cf8d7e840f13bc7da95771261018e1658daf1ada1e5c03184ef07b2355410395772a962f721eccd6d059636bc10b8011059636bc1ec8dbd0c1a018c277850b1b1e000c69f879b0f321e5c4da8bdd0b92172c2f28d7f23c6211488282f10ebe1de46e143d9859636bc2858d8f0d3e0ef42d5919a877b0b2c6d782171ad9018e1658daf0a16363c6b683bd0d2a36f43018063112a49d41ec8d5500ca073410b85ab84ce15843cb8bb10e12122a1ecc55f0b55018e8e983d91aaa018c7da8d288d2b00441de82cb1b5e142c6c78d6d000634fc3cd87990abe183410b89b50b92172c2f28d7f23c622348e98d550b573ed46d0851e877b0b2c6d78d6d042e2f52165c5ab1b4a23446b680031a7e0b2c0f781f31aaa1c3c67442cb8a16363c2d58da507fa35b43cb8da11aaa55442d683bd0ee60bc418a82cb254d0ef62858d8f077a36f42d58da507fa000c69f85fd1ada157c277851923a61fb434a802d19d10ef62858d8f0b5636943cc87970abe0ef46aa90f90b5623446d243bd877a23463bf8dc2877b000c69f81ef07fa0ef22d5c5ab135233a22d5cd6d0b5636846aa89530a16363c2fe80031a7e174c01684012aa216b430a8dbd265e366c34a8f1b26251a560018d3f0f361e544468893107a23644628079046a1b6436d86951b6d16ae4a9850b1b1e35b42af8dc3135233a420085ab1a52147c27d88d117aa07fc6aa45ab8a16363c4d48ce90802000c69f802d1b86254c2fe85d30c460ec40c387950f2e25e46aa928f00f245f44e986d905e2266488292a71b6e211493a87530e9a20f42d58cb30cda23124e9c50b1b1e10040018d3f005a17f42e9879713a627cc3ac89f1262646e48da49f3a54e1d4c63e49f1846a188c8be8401000634fc01685fd0ba60ec40c387950eb21d3c989888d112620f496588d9034619b403c82b71b6e1b648b249d38f2a1e5c659875518f526660018d3f0f361e549f5823509ae1e446bf49798a16363c6b68797062207fc2008bdd0eaa2f024a9cd6d000634fc0f989988a170ee46b689791b4a142c4a98daf0c22464c26c8f9f1a52348c10d815119d126ce036860692a725e46d2850b12a6370c26b8fba8a1725e46d289531b8635b44d48ce9136606f46d789d31a52142c78c49d382a2348c26d8fba9367366c6bf89531b861e6c3ca89b31a0627c42308db704ba1a6c7dc89d293e3254c6e18d6d042e35fc3cd879508c236dc12e869b13a717a48be49b39b36118c6bf49a9908635b24ccc84319d126460de8d9a92f325e46bf89531b8635b43bf8daf1322102c96a8ce8932300444a98dc312f21dfc6d786111ada1e6c3cc89910b92085c4da49918a42156c2af85e309c525e64a989790c2226446e1497992a6370c4bc89918efe36ba4bcc0110f361e642f2916c92a735b4ab9861b1f86369469489531b5e25e44c892be92f336946b689791323086c0aa8ce892f3156c2af897893174afc4bcd22f09c5254e7e18d291ada55cc6d280031a7e254c674870f1aaa07bc2ff806112f2103c2048d9b1afe11f498d847f1b7a36dc68886510db609b49824979800634fc6b6895319d21c3c6aa81ef0ba63f0c69495731b4a1e049e38dc105e248ac0a988451a46455c2708e811afd254e7e18d292ae605546d2494f8022063c3cd879907fa0fc46d78d7f0c2617942e44647800634fc1fb83fd07e2366c6d78d7f1ea6) (q (ReplayFast.packedGroup 6 0x14ec3bb4aaf8eaa28e2552c6810cf22a9a547ca190e622a62539c9690e6224fa537d17728bd29a67808a6494c349244f749dfa316277a52cc96914a72134525c8771062515a240d34101b212042d04a45818625d2516c39d140528461b894da93eb1e541c291389047022498041239046048a4e3c9c70e6227924f9c9c7024225d24f8c76b24a509ce8d682728cc71a143e7834f06b245642ac86628f97084c3e547c98ece1f224e9c6c50fa126d60e991829353030c0608b6093332cf43aa8b12932354f4573867515d1262e7b38f2302a238324bcc08b1651254e009800901a5253e1c68c1692631d0ca0c881491ff2c540c18c81093e31cc0c18c8111fb510ca9048e18b3a22e246cd2bb020923563b3876100f123461c788c59f5643b4426488d86da404a077c229019a03bc91a48258cca20523f6c36b14de21323dbc11b2a591a76273869d09c51ec69fd81068f170e3c3bcc36729bd1dde25485a08eb720c487a9111223e1e8a3a7c7d506fe1eba39ac5750f9a02043e747158e62547a387c6cf0d9201e2130c02d03da015c7d0925e849f093c13083628e0b028c4ae46cda33a4872365c7432976205235dd3fd256d020630a91590cae0202357c12127fa05a2354c6570c2e01e22c8c0ff0b2205ba34ad10b13c5026622986c9091d004600880988d0f00448b6466d8022544a329c01121ad18ae00886868c3f00448e245d1802251322e4c0111951156e00887348a170044a1b442f80223a72213c01129fd0f660089502877b004436643b980221b2a1aac0111f210c0e008933685ef004496942f580224f92140c0110c5509a6008921a844b0044a124213802223fa103c011280507f600886ba83f7004497741e780224baa0ebc01125cd072e0089166837b00447e441b780224762072c011234d020600887b080f300442e4402580220092037c04108420f2a031c9ef13ea4ddc50240598ad216048d8858b066e47aa017c5690b020c0a002c60702f10006031842f00b200043cd806f031e00140db9579005e01e2002c0011aba01bc02c8001000a01e63cc87970abe43e40db40058002000c696806f00f201640008063031e07ec0028d5719a607cc04087010e1635842308d5a810302043ca8caf03ae358c2fc878123b6359446b85e9107a3584340933081031b640eb8d630db61e046b085e91ac901e6000805900de187c0c78d5d11fa359420481fb0bde355a002c7950f2e079c002406f80b2000403c806f1aba1054669406f80b200040018079037a018c03780810db21c0438586f71ac217346ae8d2d19a635046ad8d63084e089402b930d01ca138468488d719ee355c41e80431f2901be02c86230002000c03c821d037a0d541af82e500de2eea03cc06300060204380870b03fa39f403c8cef010a119c69b407980c602040fe800100b2084c03392d91a8217fc36c81bd0ba601e446b883d00060d7c1aa82e5040e009c0d1806f839601ba103c55b0abe081c27241fd80c607f404042258ba60c4c6b142138e165554020922103fb1c2c37b94b4837b000c0de8d2c83971e642ad87950abe1d1c2f784e4838b480c27240818102018a0dec1ef1a81016602c80630e0e02063ca87970fb901be0018d2d1aca0afc68b40598002357a002c20124160a02000c00100c6167c3bb400180c6000c3cb81bd0002174c2e6850b264634da000c00100c60ee42e881fd037a072c0e2800505e2000c02c806f11ae235441e91b70426020469e421380061e5c9e3877309de474c6988081805a0202037c5ff0f2a1e5c0374059837a018c1dc85d103fa00040e581c5000a17fc3ca879700b2235c037c06f0c6501661128213037a018c1dc85d103fa00040e581c5000a17fc0c48059259508961dc81fd037a00040e581c50f2e1d5453d4213877206f400081cb0e9e0712104d1bd0749016603183b90ba207f40de80010396071400282f505ee1e2c3ca87970eaa32cc5ee8c9106da0e9443a887721ea0164608828d0526310465882270d42331404e4059844a19b4a5f809c800b0bc40e580030f2a34ac6a38d4f030e174c01686df041217e403c800500b2235c6a2883d278e23146a982350e9e4b2c32882128397000c0f881f31a55071600081bd03fa018c1dc85d100061e543cb81c51a72353c2ff805724be23243ee88d50db201e20e2c001037a07f403180030f2a1e5c2fc81cb00ae497c0e288c9010a235436f930d0fba1c0469b41cb837a17e400081fd0772018c00187951a56351c2e9802d0dbe01e446b883d0346231415b8235039633c40d08213877a35320e5c3b900c6072c0004209800634ac01685f90dbe01e446b883d118a08d42e981a3056e4c7c67881cb885e209410441c58bf2497c46488d50f2a1e5c03c806f8db21f72000c011108606f40fe806307721744001878b19b233446708ccf198606242ff86df0ba607bc03c932f11ae235466b883d119223841898cc900e60f6405a80a70d2a0014000806103462314666836f046a3f0c67281c5039609a410982670532053438083eb19be16f4230806f008e3352109c78b0f2e31f463687b70d520e9496588750e2a02720e2c36f000a06240e282f70542084c3ad86ae8427194c32882128d2b000c66781ef0bfe01e446a88c924be0bc49e38ce5247e05ec66643d98006333c3ca8cc70066) (ReplayFast.packedGroup 6 0x134c1a785db048a1cec7d989950aea16f42e384ad28b22ad49a48a650ede2904523875309363ae2269c5db130e09147d989cf270620d4451856f132a15d43ca91590f5e19942568ab50b422904269849b170526560608a448bb726942cd85db048a0eb443b88310aea4d54a2b93491329269612285db0aea4d2a4bac38f071a28122edc24512ea0eb443b88310bb60d941c1837f065e0a649b8814d22c24d1c4ca45db8b8616f45d881910f2a064c1b1839d0dae05fc4ba82450e76003c00b92290bb63b4478180f71cb125d612287950b8616f40c8819312ea2ec41b1839d0dae176c82a49758e76003c010838306fe04cc7948e9f018627ca122c59d0b3e1f543ec8795001e008439d824522720d941c1837f0f5204cc4d289a123f625d24d2d347106221dc1d68a55139e2834250867902423cea122c5c30b7a171c1c4839d073205fc0be86d70ee2123c122899501825384532898d14521d547674995930e26ac9bb8994933715bc06094e114d229524c6ca5513de1a9c53245db87120e74a7085da8d0f27d41cc86871469231625395368f6f129c343c58d118e200487445db92f6268435389aa8ad70dac2b7816c8643283416b8a19144225fc2b5836b064228241c5801929ca21dc43e90f5114a14c48c6858e86430c844bf82d7143228841b58531066a150c5128c7b1762284c1c39367051a27aa190c97f05ae28641cc818f03260c7c0a685311426510c9b3430fa8fe4f0a16bc8c50a6a23144bf82d70d0e0c3c53a818f032606344cd85db0f6e0d3c190876b150d1ede0c687b71286272a3dbc36b071652643db8e9a861f23142da800f0042171c50f868705ae24fc4bf42d7918a16d400780210b8e287c4bf88c505ae1d240c8898d061e1e5c1d08bb1255e26924c6c9d50e922abc2e4c14d248d0c3e0c8818d156225bc2b886bb13ce0dec9238bb301420c3ca7242d7918a16d400780210b8e287c4bf88c50d0e263416b84b90a3617245d9c38b071e053451e4a598fae4d624c6c36b074e3a6c43b872710623042343c8c512fe1a1c1c7838b156231ec51c490d8e4e2f82343d4e112d10c3e332890c85af23144bf800f00421a1c18782d702660b545d885bd0b8e1dc418a898c85af16d42e390fd0e8e0b5c5d88a5915610c3e462897f0b6a003c01085c7143e0c3c2e4cbb317610c3e2de85c70fba1dc4187832b0b9227564ea8bb385aa269616b90fc8b9316f42da8645001e064400b801d13862aac4d2862f13ce36bc1bd85c88d0f23142de85c70d0e1dc418a8a7517660b5c4c6cf99032226349d44bb3918a25fc87e811b17662ac41c7884d0fda21d429f8eea97674ff48884a75918a16d400780210b8e287e3a3813321f91a1e462876b0fae0cbc50f85c30b7a16d42e38573076e1a1c9a44a1f8b8616f42da85c705ba15cc25c934909ca1a1e2578686927f0dec2ed48c5918a25fc53a8bb11cca2a5c5d9837b143e49cc49f4bb392fe231453a8a97176215c41b585bd002e00842e3818d070e0eb443b883121ea44443d1811b0e4e0bac14e829906561dd40a793c3050a4d02552d3a511652a2e0c9818d24f929d65458a2112fe15bc774897f1516288400780211066465c0998bbb024225a439d80c1104639b429d8a7495172314545837b17612a2e4bf88c5151627924dac32b13692a2e1b593830192305c4a788350686280c42c824324f22a923dbc72710ee1edc17545db83260634173c2e70bb60b92543c9a513cd266e1c7836b0ae2266a4eac38f06d6064c0c685711d36525c3f6499b9d363e1c3f648c592fe266c545838f13aa231454349d595160e3c1b58193031a15c44688e9b0fda1c9c398811b14260bb41bd89d50d76255a545c5c70b7a1dbc5588a8b0ae206440c689a513ce2ecc41890f526a64c8444080b50cca331c5124bb386d6063c0c9882910ee0e9c1c48321065204d4732852b02ba25bc51280870656270a4d2c5710d7625ba4cdc97f06d6064c0c6899b156228f41c580191d3621dc393873110622894888811b05da0dec4f3939112dd266e1b58193031a0e3c426887510ee43cc41890f51f562a1c74d911126a644cc393811b14260bb41bd80c913a9260e3a9926892ff26941b6899b13560e3c4bf8bb3132925fe4bf85350ae612e44c1814d26ca1464661cf4d131b0f74000498392fe266c4d589a50a6a0db41c783a710ea24b443c919721e616f42e389830ee239540e7853f07ba330c4c6811b1045266e4bf899b152f1f5c9aa499b933626941b68a971341266e4bf89a506da0e344bd9279273a26824bfc9a5133615a44bf89951993510c291497f934a266c2988543135625fc63d898292ff26944cd8cc912fe14c42a189ab13c621dc87a8bb106f6462c4ba4cc98a62150c4d58569110224744008c7b13c6260a663c37b04c933161b693b30f45330e4d2836d293221dc87e90f5287932ce8a88522996316d42e3832b0e8d32be29587590f0932a67248f8302a23d0263ec92912dd2f760c1895c93d722f4463883110020e9c1c68bdd13d531ee1cc818f032605349954c11a2222f8608d90fc97bb4bc44bd42718f1e0884353827097b702fc0b44bc98f0a2f1e7de83ac97871f649a54bc18a62022a5ddc52b150d2ec63cb83a122712eb61b48ba9817e1aba5a4c50d0a792a162be8a8495a30e9c7de8786956b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171c1c3898d14ca1dc43ee8ee0803b173c00e802117620dec3db45cf803a2ec40c9c3810309018e031873b0309018e00e8399125a170c2de816f070224e436b873b05e208d401085b5031e003c00b819305361f846aa8dbd00c605ec194831f259a48a465885ce80c74d94510826d00c51cee0b780210e760a6c19587b68b9f33a46aa8a1f1b5e37042e785ff04c124e63cb839b22711ede1c3818314ba283473289868e77007401083870306261c52e893f0f6d05be00e873b02de2ec41c089870742064c2de85b50f2e171c3298a0d0042399452e492d870244e239dc16f003a1cec1c08bb08e7705bc00e802112fe2ec41bd873b12d2280c3dfc38d29c11cee4bf857112ae25fc0bbca4b075905be00e802102de2994502896f156225d48c0887721ea26842b6884f111a1c9c332894502e22a2c4408a2482df008400e8293031e003c0c88017031a05bc4a58a5d13de26c41ca8177070215b40c18a4f012a127c2f880871fa6230440d8107020a02d413694391c0d05de0108a5d130e0de42b8894b0322063439d9347018220e49a6891d0cca09941bd8881141905be010897502de05dc1c38a990ace510c2f8417780420e1c010897502de05dca70897e82ef25d40b7801d070249fc43e88a50042064c0c6856d23de22343938665128a05c417685f1151d05be00e802112d224e41b6918110ea21dc43e90f3106243d4452838712ba16042b485431d0e1efc446858d0a421c9c34f8665092a46340b7892d070225140b8817709ce157c689817f227112be2b984af0a761682510cd112271007600e8ccd13cb008452e49dd99d248a46b6401d93ca277400e829900423a3c501935512ea288450249e593ba007414c80211d1e0e3453089e526aa28844f34a6180423a3c1c683a910ee43d44ee801d053229848c59355156129861c68a21199e25a2510c3a910ea43cca41887721ea3a1c3be854293bb00841c389dc938f1d24a7487bc870f060c16b401d8b0a003c00e80d5004229841c38969138e25721c3c02105321bdc3858a61031a27743ef8cc7138e00ac5d893c30a422794510838702e61d2424f80c31792021415f8e6a999f159c24f945294c3252c5308a5c998f0a643858021198e271c666c94b14c329844e74cc7803a003c06a896913ca127c06185311d61271e0108299138e1f7a4abc939071a255a4fdc731109d27762e185bd0b6a171c4ae8a9913f649244ee4bdd894e54ca4e3c56900560eb443b90f51d0e154c34089c694e70dec7d349f581b63f5a4abc96914e6213a4a2c191031a0e041324021804227d44a583ad10ea43cc4a2895d0b7a171c5ee839902fa0e84496896f0ee20dac5fd895718fb12e429a851a928b0e641d08c7d128927d601089f5125a33341c1894b198e24d2666c7952271331e1d6901510ed31ee1ce899498234d1c5d24be18792549a2e8d2db295103a63a98fab0a5603a218dc1b10ba10c5e18d831706c52eee1589244976716b41e54b83a2aa2dee0bd8518956b13a43939368920b15a4398890511012abe1c294349543178c2f087ac801b0034004814e950f0ddc9cd4a75885e4dc2534cf2502a2383a0f2c58303c9291e5d89108849f000c12746cb8af21b2a4dcc405137129162b99348948315cc55a46638fa6198a4e9c03d1ec1073e29a81ce876f0e7c4e943598ae60eda112c359044923fe47f8b7a943f000c69f423f86de08fa50cc18921fd1ffe1c887fe942735ac9a14a09871a4c72315c3030c551e861b387a093ff0d9ca7844278736109a4f9c377276927ae0018f5885a7000c16947c181e61f024ecc3832a0108961b0822493ab23543e649ab8972266e29b84648e6b1f5439a402f8a6200ba4cac7952a0d25ee060934c8f6f3994506468787d61242323c56f29c9091615081c080431e54010838322720e243238021070606440c6839d073205f44ca89d5093e091413286650f6e1a1c4cd89a10df253844bd49a1a9c226aa4cdd4e113411ede53289ef14aa1be62c08f508d0f191c3db86f90ace1a1a37cca3d21d21be443e46878b023d4434347b78c8e28144f689ff0b02159c3db4245873a0e640be838913aa191c12287e310a6266a4eac99500420e0c0078191002e063434782650526266c385873b02e2025419989cb893e262a4cdd18f0e7526561228a4f011628641b389fb14620e8c43a82a10c8e2a84366c7550ffd191e010838317610bce2ae84830a2d0086010800f003a0352099d35d0115008609980210b86063c0c686cd13ea2a141ce839905320bcc10e82dd06930e142be834885e74c9c383918e826709140c28295073a27d2010c245031e003c00b802100fa48a44cd89950116276450c8133018627d41c48a4f073205f41ce8e731d1633d46799373146227ec1798646932b09142b3849f132a041c40d887b118206144fa838907320e844e59373267229924e5c9cf21d2272a4cac49f0ace265406189f5139e0e8491889e6934b12e4232499b950a1b3612281848bb70dc49a344d387ba1b3216ec2dd065d09160c185db130e134c52a82450e7615d44cd91590706273c05f86791d99266e26989a50706266a4d2c5c30b6a1a5a4cdc9a50bb6261c269879522720e2433285c30b6a1a5c14689ef1762266a4d2c5db130e134c52a82450e7616f42da8645136218bc0608ec889a7) (ReplayFast.packedGroup 6 0x841be82ab025e4ef4172880b016a060c1cc8b1f159e14c42b48311117622f445f90f310aa43d43fd852306c209ec58e87cb164a231417687270e8a1cf4a7c87850f122b7c3a4862f0ca64f0c35e8b20918b087c05a8195049a2b7c1bb823c8f97087c7d5942d0ea60cdc578805904521c9c56f925b05d9148e1558fa727521f7c59280030002369417685370e4e538c58e431185b200840c18b1f0ad20df429885230b162c742c0827b1f4e2c9216cc02103060b943e582d906fa0aac09793bd07320c441d647cba77a02d40c18399075a21ec43c881b232e1f2c04580870a6203fc9ee815c8f970df409793bd03060eb443a90f305560b9440587cb118a3e9c9d487df167a0004691838f1f562cc40a685371a52054c6d248c58f960df409793bd030600841d6887710aa43d41b682ab17be087c05a8195049a08f457247cb86fa04bc9de8021075a21dc42a90f510fa22941b682ab016a0e642b48e870a461c9c84d82ed032a0b4c10f824d04f608f4571431190ee43d4743872721360bb4169804501520ef446940218042060c1be82ab025e4ef4172880b03fa1f2c13ec49f11f900860c1837d055604bc9de82e5101607f401087cb016a0e6456b853104fa2bec1d6887510ee21e4879885d10aa1fec462831101b64d049b28b43285a2cd2462d3bd019e234a188c38d15d23d1c110823d04de06540f782ed05a31c9c3c4427d86fa0aac09793bd05ca202c0c181fd00424dc20fec08b167500861cc82e502f60b4418893bd11aa0ef406782ab025e0df402282ed0e8a1cf449681fd06c2451c03c880b0d36060c4628495250609f4010870d12671844248492da77a23541de80cf05ca0a5246ac2d1062205ec17293bd06fa0aac0978399019a02a44fc82d305da1d1414a81fd851607f414e48c591fa1f2a168c2e5277a0aac1be923d05a203341de47cb918a0b969de812f05560df4195946505ca000c9d480a90f960ef415648c5a77a02d41be8183025e0aac4058bd116463274298849f1189234e15682f4918b163c95d90f0901720543a1940e8f970aac1959465209e0092330c7491791032e155909b05da0cac065427ba77a15ec1b0814d26ca12e415685630cc21f2c13d80ac8f97033c16b4209871e1e3c110836904111ede3db907b07ea42623dbc40d0802418a3a3c57b039613aa351c68f0fa6463a2f8c56d0be117768fb8edd22fd09a62a0853f0ea613f20fcc07322b9074601c826880b718bc0438fa90dca057408281f903ee1e243c386510d46016c2ee81d08e771ff4428881b0c5e021c8788fa9047607e239ac5670be11c3e27a84f11ec91c164bc8c608d5308a4145466d9eca3db42788f68841b0834771462b8bd2196403c400f801e275230fc00f14e9173e00787ca8b8f003c35445c3801e1c3a2dec00f11a9020600780808b6b003c39a4011801e00422ccc00f2541156e007866c8aa7003c315450b801e187a217c00f0ab5109e007850a87b3003c69243bd801e10ba1dcc00f084d0e1e00783d886ab003c1de4321801e0ee2181c00f06a90bde007830285eb003c17b42d7801e0bd2140c00f0501084e007821283fb003c0fe41fb801e07ea0f3c00f03cd075e00781d68397003c0e541bd801e06f2127c00f11a5039600780e480f3003c03c4025801e00920ddc24f037509a66da85df1dad07ce030928683e300ac9aa41938a6246aa0c8c707279d063e6fc818f201e07b4725418f83e607bc702418d8e0e1bf48c7416f9d3e40e4233905080c741347ff81ef1f6100863ef9123066500762b6888c802f16646fd8f9d03e23fa2007c01d001e1b1c0c78191073a5252007c01d04ce0084031858502de09a414689c1031a2ac43f0800f145a064a007c18f001e005c16b419394ba44e41b28192831b063400e426994ba099c7478a2d03262ac40c6c0f50319064e0c781910b020e3c1d4887501ea43cc8a7828a831b063c0c8839f293d05be0b7894b14aa018c0c6816f04d200741ce802100c606340b78585031e003c00b87e11362064c89c82d7943e0e1c6aa4193853a018c2c2819284d3007414689cf14ca16045ee416f82de0db403185690b0a0074010818f001e005c1ce818d0fc209a4146892d012a287c6aa8ce903da24cc4e182d7137d09a61d6836d0ad221dc87a855304d219dc49a89e705af129ca29426990ee43d44ef418d803a018c2c2802126d505be757806382de018c01087e480c705bc01087dd003a00843cb839f00c624b416b8a55004224b416b8a5d129649cc4c3416f80421c1400e8063051a173c0b7873b0f6e06342e185bd0b6a171c496826905ae1d1c1908a5d0e623fc23dbc01d072e06341998fb082df0074146802102dd1cee3828063031e1edc7ff801d051a16f42da818f001e005c0c692290e751ede0f7801d00c60a342de85b5001e005c3db92290c8a41323dbc5bd0b6a063c0c6873b8c8a16622e7c021031e003c00b8a1f1aaa05bc1c3c1ed13b905be1c389b080c700840c182d7130e273c52a894b271e297200ec01d00c605bc01085cf145228f451c89ed146a46041c38875146243cc40545cf803a05bc2e780210fc21c143db83ad10ea21dc87990f50e760db4494939715551ede0b7801d14ca279452a894b13de0e542b488c48e77280c558880b154d173e010816f003a170c2de86d700c6)) (q (ReplayFast.packedGroup 6 0x10d47154939886e10e4847473d816a14a65ec846c882f0b64045895e8623070c18042d985b225341888a4309360b641888a430e7a29242948417129924d63ea91608e7b14d439e48a187d2025a39ec73d05b20c442998a428e7b0b641888a430e7a126c4a6473d85b2253416c83111486022439e441785b20c4452183af0766060c4c4856f0182105c450846c925f1d2463e490d91ea190a471d0f5106244444868fd490171f6445c473d8e7a167c1d783b110151cf61d783b10e792356000856285b30b6449c473d9c6a420c948906485b30b643eb84ad148a1cf2447c3cb06b11cf616c888f06221f5c3618fdb095a4d7c2d08a930c363c4216cc2d90e7a15cc44785a10fb224e216cc4ad05b120b62b78a1085b30b64447859f12c60c4453883af07620224299880b9c9241d494890948e7b0c4439e818311c60c442998a7b105a263a39ec31103062354471880b0e7a29ea471c93514ed202e1c783110ada0db4471898f0936105c40583a691ab25c44b5892f105b15b441688d48e7b1cf44d6493592d61cf44d3488f927624d4447893512760c4453d873d12e124fe1c68a10927724e42ce935492730b641888a710306268c4b1873d89361cf220bc3af0762022420b46858bd21a142de8fda926b14d40c188d5871e24d44cb94e112b12316044887e9143225c45048738cca1c9c55746f1875e0ecc37842d986220ebc16c88730aea060c4c7892f118a022446a89ad0faa27644bb8679018647d246ac2d9030624bc188898f11aa1a9c4be9371026a24de1d694212845235616c81830622263c462862d1f360eb2462c49909422542439c87305b22352439c2d906220ebc1d986750ada0db49cb8919114611ac24c8183131d0b66462831112720b62405c87310f90b6649b82d9127623142b78971127e23443f689590236202a49fc97112820e3c5084937918a24dc18889398932254249bc3a105b223142b783af076624ec2da8939070624fc453846d019224da49fc36b100220e49c1949913990b661d783b305b124e6462856f073616d41bf8938927723144b54939aa16250249ac52b0f451bc61b6856d0de1223e0c189ac8b5f04fc3d04523a74a44ca188c4a90b5e14ec44788d50dea15d43ca8311075e0ec40c185a1125e26b43ec89a309424ddc4cb852320ba45e47cc83c508aa07ea46ac183134d223e44783110a7616bc46a896b0f2a15d437a89710a5621344ac8877097220c42b183dd08aa15ac7cc811b03f624b61e292ec91ab14ec18888d50aea1bd42d087d9125a294c556492d918a0c4246ac53b255a0c442d788d49213085c10a844c91ab1cf4060856f09422aa43eb889b15651e8e1c787a2911f14ec2d7831111aa25ac3ca85750dea25c41c787a312b212e444748d582ee0c42462c4a10e79223e2b187f7875e0ec41ee84551f32417c1e281fa8f470ed41d885830ea620447d545af8a7616ba378c6750de24e5a2d7c7f70b5e0c441b681830f4626b42b985a10fae4e744d147a386221fdc2d785730f4616823e5d3e105351e8e3ce87cb2756515c418887723021e8c3eb8a07051e27a23d1c7dd1402507c4f0471d87ba1464a3a949d097e1304377871d05ee0f1c16b45af8b5e260c18845af86220e3c2d7818329c2265a2d7c311071e0db43d1853f0ae20e9c43a90f31caa438c3a49247030616ba3d1c311071e0db441683a710ea21dc87990f50f461c9c4408359078a43f4188838f0306260409482d726ca26143aa87bb0a46519a416c38f06da1fb44868e9a8fef0c441b687f712e20e3c29d8183125e15c42b988d112b21fb474d84b9223d1fde3fb8183125d1fde3cb83110a7615cc2d087d712c639944a08aa5126e1fdc33a80a08fef0e2c1c68947222e24ea188c94d09520c440c189890a761bd452f85730b421f5c3e58a568b5f05344c2431194ce16bc52f83110fba29023e5c3af0766128416c43118f9629242c1818313121e341da83b302c20c423e5c4a90a720f743e58f9902f612347c784550886112c02081fa8f9716842ab8b828b5f299c3fb87cb14ae16bc41a88a30ade0ebc1d984a1018211b22d7c1610f1e16bc0b585db0b06046c5078a4910171d0c87e47f78fb212ba3e5c18313111cf61d783b328ae15bc41646538cca2aba2d7c3af076a0ecc2b780c1101e20bc44e945708da128452b452387ba265a188c5710aaa20e40f042e58cea4c8216cc67512b50b4e1cd85b484f73d8417a424d85f209820efc24d05a506961408180804300840c18311011615a416c837d055604bc9de82e510160adc0ef8fa727521f7c0018001143e348c17683ed006a1c9c13d8da509ae14dc6bf92df0bbe36d42c58889117a1fdc87a94f90349077e1be812f277a032c0ef827b83062f0418840cb81520e6415582ed008a09341de80cb055a16bc012823301e206020efc02103060c44045856907320aac1be87270e8a1cf40ef8903121243d445294f90b1615fc3e5827b26c60ee213dc2d904f630120efc73d0e8a1c9c01081830622022c2b493bd03be148ca7c891b114a162c3e5885b0ca51f2e0c1831101160b6413d92de8ca74f0c190888e8a470b649de82e5174e09ec3c28789180a1d243a9862f181a30249e183b7111d077e39e87450e4e4ef405483610af60e6415580cf11ee194c156802503be216c194431185b2) (q (ReplayFast.packedGroup 6 0x3c32e87ce8d6f15e407287ac8cc708bc1de462b87361d8c3e844178d6e198a1d8c453120d0cf69e184b9127a4d0216cc76b076d08e619e82d904720ec439e43e58fca028a1d8c33d05b208e42998a6d07622a8c4ce857b0f2e12e42b183e50472148419e82d90a66269453643b1867a0b644ce82390a420ec437884170f2a15f494f918f11721ce42958533150229b425c85630c560f8c7cc902b029a0cba20bc33d05b208e420b873d8a562a0220bc33d05b22a6c39e8a51071e0db420b83a7143621d443b873121e643d4a28948e8de30b6419e899d0de22a6c3da82390a4214ac2998a8114da1b2c52887e314360e3ca75887521e61cf43dd869f09560f7438e87e182f6124239ec33d05b208e429087490eaa491c0a68a328de31ed416c879d0fbd150e08d8a848a5307ec0c04245a24e0912187c30f268113fe2f185e1155d128e1f4851887cb11541dac57b029607ec0e5892c87670e8417a43af8cee2a1a19fc73119890cf6298823885730f947cc4239857210d43788239067e0cf21a5c57b0972256a1a2c4b912d10cfe3c78569067e16041da83b31ce20d148d887490a8615a44a6858b1182226425c83af0762128c4b48a42867f15a42c0833f142a14a4524433f8b0215a42c588c710024ef405a87e113c6292219ec2b9067e2a2411c86f1086a16043c7834b0e7a046c097833d14290d2e24f8958867f1bc411c85810696297c2b3833e86971bc411c84ff069521ce22a81ca89ff159c462434b89fe046c37882390b021e3c21a834b0d960cf4507434b893e253219ec567075e0ed41d98587117622f44078861113e0cf41a5846b10e60b124abc6650fc6463a27fc4350de208e427f85670de208e4462c581067d13fe54280b50b0213fc4a642398de210d415c82d904722a023fbc76d01c908e616c8a510472046c16c896b0afa105c50d895f06ce1e541c782d90972158c462895706ce0e3c16c88c50fee29b24b5c38f0472046c3da82d915360db41d3887510ee21e487990f5232e04bc50d815b026a25ac4e3924692d70b6454d83af09b613643ef8731210108e616c8a51071e0b644b58a9b06da0e9c43b90f505b2257c16c808b0472286a4b5c38f097215ec16c879512ca105c3938a1b0e2e21e43fd87850e921d545199365029a24e67a6851e8de310d415c82d90de224e454d8a811546516c2be8a51022e1f4c1d68a9510f2465c3fd84b90ac625ac542896501561c9c5e487890e9218b44b18a6d008e4bb24b5c3a112a125a629b921c92cb2a142be94bb155d1b2e09786cb15091a163e9918f0d0a4a7a4b1c4b9074207ec9e18181127b122428f493992720ae421a86f1075e0ec449e8ab314be25ac1d089731552528c9aa802b274228ec511874907160d9c1d382a110ea21ec43e88651132229417f84a30b1e04d453b84950a6e1c7249ec939086a24f4533894d0afa1e541d783b12982295c253858f11822264251896892b714dc273493d927a09f4a6089631283127447e493d84fa25c249dc727179124e615c84350de22a345448a4912b225cc54188978fa6045a378c6f11492256454682d915020e8449e895b150626f450a46f192721bc44b88a6712b6289c010896d147d1bc649c8569112e0e844a686f112c64e844de893a912f24e44b287970ad20ebc1d889411102245c44b84a30af625a625c8a430ac614dc3fb494192820e843ce82d9141e26f43f249418f2e0ec406c8941268215eca6b462787421dac31349659272256c4b9896512d125be36193c292d30db43ce9499074e0e244b4876b146e26f4505496985b225763e687d10d861f924adc569274a220249cc2d9154615b416c895f07420b64528879d0116286c38a88810e9224749ac87d110021f94362893892af14dc53646f1893a1bc249ec93d117a231c87a880100ee46044eb941f13ed0c1e183918a929713040a2812524d925069ac850d0a2a425239ec567075e0ecc39e8a8492772a744a042b9857210d616c818485730ae421a813f026a24ea4a3c569196622021a3c4a711f90cfe2c588c710020ed41d9833f1ce20d1419e83a6867f0d1c19f83a6927715fc2b387e1016a4ef44a3852914160e644a085670a5202d49de857b018624ec4e44947816a15ec515894d0732030c4e8893b85760e040bc812705e91f862b384ff129a251c01089410a530d9c1da83b323560d141a38e7089ff0ebc1d98567093e14a221ac2b90afe0ec41da84ff115e22fc2b3858a857b1c9ca7142b985b2267421a8aa305b2105c528895f14361f841d6887510ee217445590f5127614fc15c87d311022a6a15cc2d90742294420b8a1b12be0eb443c919710ea2174455893b12a2153c2a6853f10f6206c43b889f10c221541da83b1152a252c4ed895712b6140c0ae87492786494c34f89fd071a08841a6827505720af407b87c492b70b6409a815126824dc406d89fd01fe0e3405a9001150a2a6a4abc15b026a4dc414c4951823604b44a8494b8af60aec4a5811b12a3049c0ad813505e9252e1c083af076605e405a84a108d9251624392a505ad24ee3cb857b05b20ed41d884ff09fa04d43a493412786036c34f9253090e27f42b1838d097a09d416b82210576276a49cd18113f91f8616c935501451e8e3f080a2886b0b643d18a50883f10d420e8421083e390221ac9391c52) (ReplayFast.packedGroup 6 0xe543a4877303c61eec1cc826d03024b046fe48cb81b6026c54b8c99186217cc0f0882f21e620e448e8fd50e4e03049a686651066465c4a18c05052625344aa8399030204d40ae88cb0efa3732465c8cb13a6401c55a495598de0ccc5ce494d81b60e543a4877303c61eec1cc826d03024b04745494181124f2249ec8df01362e049398c94925b1dec37246198112506a252c089094a18b430c8106920f0e6c482c7d728b10c1618280d523d2478247cc59b1c9123be2cf859b20e9237e0c18077813601dc46f8c93196e23e414788ee91f3324c65b836d273a32d247bc9f52681237e03b8cb70136237c62148efa756304a46fcc930116318c453c38d114b15b44fd489d89d2139c1e184bb097a154c17b82d7268919de1b6838d074621dc3c690010cee08849c08547047d21ae2c0819290830e2c614481f87320604185c86b077a15841b0830a80ef026c24f80768f1704ec9e1407791fa01da2f8c38d188d01de04d878b0ad206142f88077051e301424f918b0d02030c48c891b11462294420847080ef15a464a84a7103e30145ee80770cee152c48c88a323e1207e64a941f25be207c22d8c56903f507c64c92df01de129c9b880f5073a15a42c688bd21ea08a41c0867522c61e7c19b87271fa61a7c14580750e7a109c1af800305d917c640f8c5701361e2c2b485f10c6a0dcc64a84a711be248244dc391220d207e61885f1192a1e2c0c2881f044201dc48c8859294e23e240fc09b0f1615a42f88635074230c464a84a7030a301433a889b0a960aec9de802111a602d4637813508e20e4444e88a7113e228c432881f11de24649a786e3272e09b4903489b8f1617c464a809b094e15a431a86750b1a23043fe88df0dc517c63c585f107424e844de85310e92241462b45f198621e2c0c2809b249232642b485f1117a43d444d888118ad226e64c8c050be2127c460881b1136021c1498bca9137529c083478b8f16026a438c57b01b603cc07681030396504a435c3bd11ee203e22a830a8ff302d41df846c8f1709f464b473d90d6445c0a746af84264f0a31acc9918621fe464a45f39cca315a23ac53125b9116e1b99162859749cc65d4205a08a3864102903883ef07dc136913482df1c0c8c7411d870616d204dc09b0a7e2c7408e83a102de0b2c0c185b515860dfca858b028597047458e816f166a116c56182cb08ea2b8a165cb35023a2c740b7809b0a7e0b2a22dc18302dd0b0e2a7854d013a4fc4161416f963a0474598816f29822504599416f9662047458e8b3508b617cc0b78af48be74dac08e416f963a047422d8b33071a19d497d411d823a2cd458e8b37071e026c29f85811662060c5618a11160605bc40a86650e861fb408d884d10ee227c3ec8b330aea152c2cf859d09d2139c1df85eb097a12ec60b846b15c612643448b2700f20f141ef84b785ae46720b7c09b166e1604598811d166a060c5618b1d071e14fc50888b91605047659b811d02de2b0a21ac877003105be04d858116622c744a18ae306da0e3c29f878b16063a6c05087ed29ca1c9c332867508ce11a408d80b5166615cc256816f0b3a13a42739489200e12f416b86f7091d05be1bd816f20da12bc9d6888505d90b9e1bd81a705560b9a08ec09b166e16040c18b308137026c598811d0aea2c7421a8b3707421f542da818313b20d941bf8ac315c62c0c06486ae886b026c5988435163a0e3c25b8c1715c512de08e8b1d06d612dc59985f315ea0e7411483830f2a213443a93e721e61a7c871875501ea4dc45888317051517ce1c790ef217112de08e809b16623ecc5718b1d071e305a08ec09b166210d459a809b16622c744a18ae3023a2cdc23ac4751666507c496890688eb0de43eb927914b22bd43a4838d095e0a4c5938ad30a6618c4568411d823a2ccc496895a823b08e44a18ae3051e2bd41c783790ae205843c68955109a226c43b8e9b01421fb49f3872f0e5219ac22e811d0d5621c425b880c85972a5c1d78b3281372c741d6887d114a026c9bf8b3281370b2c04d8897166e2c742b3853128864db204dc09b166e2cd458e836d129a116e1d08569137a4e8458187490e6214c4a8f409b966a026c58e42cb958624f42f982cb163a0dac3e98b330ace116c571941f15ea0e3424e91a088b72b0c49e85f305961f4c39e8b3285972cdc1658b330ace25ac56142cb927a2b0c58e84750af2159c2c585210b1a12541c7836b0f1e05844af8ae307061a3c9bc849716062c9ca7593e70fda539443a87b30d3e046c233845b21e61ce439f880f21c6154c25987490efe18d41ef93ef09ca411c165844a92bf032444d493d95862cd41bc893d129b458c599493d929a24f45718b3515862c741d08379051e26f457a8b03071a537a4a6c5f30b0a1f7a49ec93d166917ce4a6895f166a17cc59b896d8af227622f9c567158617cc599896b893a2c741b594468be7257c59a85f31299257e4af8b3715860de48b193551665257e56183790ace2c74a298b1d158619ec4adc87724fd25662988fc6929b2b8c49e8b35158622e49be8b02927b250c561492d86f24e62483caf510ee4602462c36d1caa43b4a4c473d933e4dfa21ac18315850bce1799178847308e40b384348de30e6c3b5895c810302042e38516801f0d3c3e792f3001d197625c85790f2a1eb48ac873f069e)))) (q (q (ReplayFast.packedGroup 6 0x1e4416341638ade03040528c99104a3c0209bc18300e902962ba87d5022e27645c08331180901d60c2830b192601d404d8007112e32e41c780a5051e03d43638c1301864dcc43d881b1282329c2559345091e114c081c0e506910296003889719720e3c2be83850136022c631836714fe310c23a8c13018608849b9887510ee21ec42a881b1f2e08f44a086650332065c65387b3095604dc08184590e7e1ce417b8163014a036c37c40a590ba03fc13a826f014a01fc355925f02b2212a0b1c16305460822081c4ab0206036c39f873905ee1be69a2848f0d27114c07244758136310c003889719720e3c0458c6306ce0ea443a8879232e11d409b8c7f019a033c1de857d02e21be440f4137826e0a843ff4475800e0e142be868f0f661f6c04d8a850236136c2708823194e12ac149870727f10e7e1ce836286170c2c04d869325be1c8c602839f08ea2e021cfc09b093e1c8c602869319321cd4460881b0d822f2c03a82910136127c3918c050d26326439a88c1103622f444f80c30ace01d40038c311282040c1ca8c8901b63f4c255869f091e4d142278453073e11c2391c69325be01d4003872317024df49bc8c568e47026c3498c990e6a22fc8cb80070a62159c9718c6f0afa0e6415d8951103e05ec37ccfc505ad1a4e0c28007112e01d2329c0cf004918d61b5836716d904963178fa929921e0a089c3bf08dd01d604d80750226324c0458c6318260dbc0928ba917290496089809b024a29f2253c39927b50496089809b196a1284092439f81ca194a092c1130136001c3ca8075196a022c6098c6306de324c1d6887710aa21ec40d87fd070a0e840618679024a040c371821f01b61a7c3c541138616044a118d2fd0d2d044e04d8007022601d460292df192a129c64c92cf17020e7c1ce87e30a624a7c8c795210cca17a445d88c10d2643cc39d869f12522f2c63781d301ea0a2c1188696873f325464c84a71862255c37c4113992a01d40898185013630140038385094e1e542989521117a215431a8c5706de0e7c25380c3024a4af410f80db0276494a31ac4a72a42230439d87fd117a227c42a82670f6a0adc2538567018619e4410847108de090437386e308a200e44754113992a01d46028c310442026c2539521117a21540898c5706de049606186790485044e602809b094e5484460873b103622f444f8855056e129c0618679048225040e8846e80eb0614089809b0116001c0928cb5094203bc03a4113824a026c31a849f11fa210203ac229073a26542be879501ea4dc4089814f279620fc15a8075155e1c8c1458563051a097423c832d04fd210624f8267192a326496f85670b1a230445f881b10a21ff48cb87fb0a62016c3ccc28d179503be07782bb0c3d18d6a0f8124868f1a44344807883ef021c31781f71fad0c2e13e809a8597021c7d48469020d0496092809b059629f2011c32b034e0aac01193a88597049404d827d0ace18d2092c00701360b2c1858c93196a0614250857d075a21ec40d81248617061416580070136127ca9088c1103615f4092c383057621c418593408047008c82793d30456049401242cb800e026c1a38c93196a0b2c0c28c7f0116318c1d68879232e21ec40d84a10f320eb443d87fd10ea21944209107026a055447b48418e921dfc9dc93c28f33022c3cc4347830a026c24f834711fa32521a3c007068e0cbc40a88532779208631486730dcd1ac635086690dc50d1e04d83470136001c3588531056e129ca9088bf232e230440d879987420e0c3ca895110e22a149a0825d2386339c55746b1800e24c462b45f399321d5463745f1a57e12422b4c38f0be10b2e1c6884084a715a42c691512315091e8e68b9a8473091c12983628197030c0608b5880ef38cc1fe8e50800f001c04d8c9711be05dc5cc4031813e3e2a003c0cb000e00c403b41098d62239441040318136060c01893fd03c104163cc9186800f001c1478077000e032c04d8183283e041452982ca820b2e5c13b8b9a800f032c04d8077127a001c08281e1106a20c442c8877152e04242f9927f1829016e11c805a915308e4a62489d8472286233fc2390cfd1fbe11c87ee8feb08e43fa47e784721f9a410c23910411fce11c88a88fd708e496547e984721fa20acc2390fe5048e11c87ea820b01dc0658105127904269d58bee820b001c04d93ab03062d62018d3ab16b1001e003809b152e515c41888770f7e21346234007929a2a5c256856d12aa026c1b69181109e21dc43d88790e4e43d440d9197000e060c2b982930a762d2c043803107323fe406d8181026a056408d889d078a13a205cd18d01fd00c65a58b9b0ee62de497283330eaa29e2003c239230221e48cb887b103615b40c18993171627ec04489370936208c4a08105021200c405c80df0246001a49ec0cb00ee256c04d893d24e6026a4adc95b03062e5a4adc1dd12ab0e344a6c18316cd24f63df8c44919700047a640cb91be01dc065893c8be708844f940cb9702250c602828f1702026c4a18c0505262f2c043809b17022a5c64c8c311286301406081e1107224747ea87270be60a4c41a881b1282322429d837b105e43cc2568833232e0de42b8859101b6232c4a992c9129a25541cc8181026a05740ac877d0236339406593a892ab2f2c6188c6f25ca0ccc7fd494d81b6) (q (ReplayFast.packedGroup 6 0x32e1e3844880b33abc02c8797097215ec2b1845508a60934a5186c30d460aec1c083a1283e032c9e1852903f6234ca498015024e1d843b385bd1e9a11ec197817924f6181c149898b24a20d2c3a38fcf06123e2a1a5c8850bca3e2a126c58500b21e5c25c857b0ac6115422982bb0742258c29480cb0ece251409380d90fca03944b241138c12177c12640cb81960bd203dc0530651016603d8113164a016415d8585024a14c43658b0b0e4e12e42be87950ac6114c22a80e503f60f9c9b8851f15fa1d241c687851f7a1c5a089c58500b2049415d84b902260e3c2be87950ac6114c22a80e503f60f9c2b382c6822701ec02c87950afa161409287270972159c2c085310b164b8c45f8b0d0ff64d940a681130f090b2e3d5815a80b30b2c02c807b26ca14c42b3835f164a2d0c5978b19092e108a165c05900f6159c9b285310a6e16143ef835f164a2d0c58c82cb285e3314393834a86bf16042c588c710024b8c586927f162d016602c84b90af6330a167d2ed24060d2a02cc35b0a4201ec2b384b9059e0d7c02c80a528c501661c489b71646016457f4389964a2d0c38a8b0a86bf0aec2bd838102f2049c16b42cf859e4ef21adc17b1f310b3e06782ce86530aac1944357936e501c57841ed9d8a3bf48068e491fca43340f68424859f252c16b42b991b2163a13ac003059d078e95589b917d241720dbc38f02330e54a8840b3829607ec0db80b2814b033413a407b8b0a02944a583810af60aec010942f277a03340fd8025034a0464290853711a60b5c1f4835725021d2424f858f117e1fec0f1807b013e069ca1882ec83c7078c30e81a7298e0bb208cc4b9057252aa052c119014a4dc41c084b90af60aec1ad85210a6e000424f91790b1e115445e88bf118e43d43fd880106be0f4c1c4936501e60b5c0e59256871330b41c443d398be49346524389874e1c5c1b68c6a86bf15ec000917908a61614092872701ca0f9c42d928086b715ec25c8f9908ca0fa4000917908aa072c09540a582f60aec0a5814501490c2e0aa902c85f70b5c2608f4d0a310b2e1979044834b0e740d242b18f6e170202cc73100b104662b382bb023205140654119857615ec25c82b103020d5c1ad83890ac6115416383e9004a072c08c42c789723e6428f85210e9246c2158c2bb0af612e41c080ed01e60b5c0e5817902320d7c15885631e9a11ec7cc85370c0e0cbc4e54275819e07ea137c03d150907de1a38aae837308b41324199997e14620cbc0cd0ca5058e1588994826f01b4a794125a53e2abc34787e282273d34a3140f783860bea065c2d7029602960fd81b7101d01d6255871c80b70544794400780ea016c00385750fb212b42d08521014a026c7d981370196035c089816303721eb48ac8727069e0d4c07b80f50d8e07dc09240f7819618d42b480f703320e8c60b887710f621e44c98b6716da2e6c42a881b0ff6088411e894117921e240cb874b0ea219fa0dcc00700ea016c3ec809b1f6604dc06b80a5095a15d42d0811302c61994520868b019606649b880f50d8e12448af9193052206e419a809f1f163a4c24d8bd483ef03d4363849108560a4419a8e931cc203ec6e241998c6a15a407b83a3182e21dc5b388551f2d058e03a805b1016001a092d4b70515044e3ec8fb3019630145c09383106a206c4a084af191103de5ac8bf717de15bc49f40a5800e530402dc0a500ea001c04d8163126a016c65d838f026e066202dc09b000e01d405281630306099c2ba84a104de0e3ca7083ad022621ec43c937101ea206c42888990ffa465c3fd813503ee2e2c25487771df2148402d815d169603dc14680d71d75044e04d800700ea09bc1c794e10f6a12842ba83ad10ee21ec43c937101ea227c40d885111321ff48cb87fb0b3e167409a81f7171609d4163811316961b04092838316b1044e04d84a1051a035c0658b591d2619e40898908858f1d0c40a86650dce3ea43bf8781206a2d2c85e832b0ee509d6133809b02ba016c77a80f716963ac414680d684df09d48b0826e84eb1f54137c177173508262b7950a824b12840f580870596049419a8e0d20321d2421c917e83ef128431685331892022430c84690831058e05280750136058c622838d03060666a708b9682c7026c052800700ea15d42508137033207dc1c7829929c20e0c5b391590d4e19940b141f7814a001c03a857501360a644ec856929c22e6a0ccc7d50ad253845cd8b670d4e264c25085750f2a0eb443a887b21e621443fe87bb03ee208437186a50d621b943a5877f1696199433c862d0fe62d645c58893070612a41e987b30b3a420c81690a709061374484416391e60eb2052c0a5192a026c03a937103062e0406084a10332058c06b8c051d7619e4254820882c701d49b881990136001c49a81831702030425085750706058c8ac84a90cca08262528c888333026c0038075126a060c5c080c10942167c2ce816301ae3014758867927063ad441a87a70ffa448475b4163813601d41ce8183170203040b18c570bb620d440d8107010e1e620b1cc9901362e0406080070f2a445c39e8c6f0ee6254c3aa8eb8814b3254618800700ea029464c86a7072a026c2508137170203042b7833102c6315c1b885db105e20d441990f31036228c3fe8863020e048430c808721721eec2a5892d08da) (ReplayFast.packedGroup 6 0x1641e3816500550f1e9b892530daa03d4177891f028a052c28a850d0962114c22a80250b7a0a741e380930c7e11220b2c6c501ea11641774101805601640808165092a127424f858d0eee332c57380f50b020da4a27869f27cd16362c6816591fa040608088d90b763abc080857d0f2a01642c287e3253e05948c745bb8ace00ac3cd8851018616a465285bb0cce31d2428cb250b0221723cdc0590ace199c40741018202163624f85670056199c906879a8203214402c802b0ace203c2c68b250a62163c45f9197059614c42c788bf232e230440d80c3073a04048a5920d192116362b3805910a200ac40785810b1a230440d886b0d82159c2dd887185222efa435c5bb16192146333802a901f30342dd8bfe900b0da460b83430b6519be33787ea85a322fc3fd88c10ffa3ea4317866505a11f9ea688b2288b71f9c40242d185a22aba129c2531812116c5fa47b9918e2e22391c49d11851be62c088b50f711bc633c8ba08b674e0c06494a48a5f14bc2d98940850f0a1c87380ac8b53159c2d44147829a051c17a46cd8f2a469422a85790f060f9c1f480e511411a36563938315cd194e4d48acb01922baa31dc6b910e117b6025872280470e0401141bb8bda06ea095c55d0255040e91281028bbf1a3431d430f829a0c3a16fc3710bbd09d616f82748a9f0164003454d88424a4224bc3971369064e1c886cc82571564095411987061a3c3d9402fa89e194c30a84d28057046424f802f10a2064c015856700b20d947a3886b06ca203c5a1419390a2159c08c849f092e00bca60819300b22cbc570853106ca16041b491aa83272144a608119093e00bc0c98365871a0e3c57e41938a6201641ee87950ace046424f802f092a15342c0895925c6064c34f836506d20d9ca2790e715ba500456d454d805e0164a6085670232127c57e8aeb075a0da4110894f10ea064c565854d0a9e02743658b0b0542239c58c402f91be046437880590df2127c5918adf06ee1a0401746f191be2144015c5850de200ac9aa48718d7e21c2473c14d1355237e08c849511be125c24f856715e22c9458d83950a624b8c1ee895906ae2c3434f8749029a496246fd4c10232236624f849d1641231e9c18c0c9143072c4b2485d80b22172438c0e50dd62aba431cc7523162ffa407c86315d5046647e81188fff0bb4332938c82331ffc2b38119186e01645788beb104a16a6129918b0d02152c2d442c79646302c4508c8e82331ffc2b3858500b2203c08c814d26ca061437c839509720b1c2bd89ab11951be637c8b248233046458685bb1649203e02c87ff0b0a1bc4015811901b24d545918adf0d3e203c59047ff91fa21c43ff8c390ace16042c688bd106201645f5938316c62bc408c87f7829a1fdc9b247ff90e216143ff814d26ca06143fbc0ed01e61fda450c0c312811fde2be87950972072c3c189390fee25923ffc119161a2c941c887fe9133032456f48878fc622e2438ceaf022e0cf401548638d024bea42ecb2304a62b7a42dd4f7170d21061b48912860f0db4183480f86ee24822ddc5310b0216ea08cc0590056214447e885d0232161442d41198232159c420880e90bb0164015885111fa16149aa86f910b722e4197903902de0612428c059053121063aa935a904b030c5f5480f97fe31d49248c268fff1d542b3935a8df3329461c9249181918d69d58bfc8c3309bc945450b884e2a12022c1bf00920114542426f807609ba15cc8f50df1040e8fc85c68057016414c935d00b20a6438586f70206122c2ae802b21ce02b4549832f01b6186438382950b0a06140bd817f01e651d449c91e705720d241c284db06c605e4a20863485731d24a3a848b08aa157487380590b0a1f7c2de89ab0a42072c15c850b0e8e1c9c3c28bc912061ede56f94af1645142e7ee83c9012e087215cc49f1ece3c8c0a882b8820700ac242805905321bdc38586190b0a46940c2402b80b20a6438586f70b0a123c248845300560f9c0c283a102061f7a015c05905321bdc385849107ce123c2298d330e0216143db802b0a161f7a3dbc05905321bdc385848f08a6115411985850dee1c2c2488619030206140a2851527421f7c1a48385110d1e6e29893e88f3314dc923433d829a1dac19e478b91161e2c28c4791878a51ba38ec6110a2d025638e930901291e2e445917a8f071e6c949477f9a6613aa37cc4ff0c85194e1ee944f0df246743294777893a2d0225fc4bf0a391d4679f8f8102a238fa3a5c7950af245e239ec7970ac502ce0c081450a52115405943e387c6183c28e467d889611142f291c08c9b16c4326463582f618d433e44bf897e1dc233ec67d0a3d1cee25c93090e3a025a391d1a309c21eca38ec06900da3e6238ac49308aa14a237cc3dd22a9051e0a38bba8dcb124424692c508a618548eb405b80b63dba358c5ad1a091aae32c848e8d4b254c3034653a5e61b5a31ac55f29f60d8a30cc56111ce0002304c465114214622efc2a12979176e20a84091c3917065c48ca524464d4a2b4c38b071a2bba252c61b0c1e112a23ac3dd28e9116638589ae861f1dac187442b845231ea212cc5f0bb62e22211c3c5088510661b6836b17490ec625583dd00ea07ec1c4c0ed28d90d7e02091a286970e0c2bc84b90ec21d9c1a383b101ca1eca184c0d907425362126c401218d))) (q (ReplayFast.packedGroup 6 0x22ac011802b0b0a06943f2935901b21d2434f8615030a0e0431087750e321c7c0e881b118e907462b38525093e15fc2c488bf232e23043fe88bd113e22ec455833b18e606c609f94290a02046c2a88132834b159c2a78525093e15fc2c488bf232e22f487a88bb10ca0e842c28eaf051e07c44ae87490c4207442a78525034a49340778c74834b31443628293177104f609f8caf0eb20e4439393f705fd03be09f889a817b04fc3ac889a811f06c401185670056023c04d857f0a4a162c45d88bd117e22ac44f91970ff603bc1be80bd112e2c8424e822b00422c3205ec567013615fc05e40ef8ace15fc292858b117a20c437c40c7877e13aa047c1b10046159c01580ef013615fc292858b117622f446088bf1156215444f87fd232e031c44b8adf12922bfc590836f093a19e47d4808f15e204f454280b508e215449b8914524a504f608d812d024e056c09a81a4818f159c2bf8525017b162c3db88bc811f19e48d780b5017a031c6248a850236056c0af813d0272023a0d8c0230ace00ac0d8820506f63abc0038b0d0afe14942c588bb117a22fc455889f232e1fec0f88b21093a08ae09f8caf0eb250a4393850102361544259813281ef0e4407b42058362008c2b3802b013615fc292858b117621945868aff03660e44a0f8af083670a8473d41b1840a0084757407b834e1e5c1bd93a904560e6c1559363036606c410983bd278601ec9a041df8576069409a81de840b188407741df8292056c0cb854283a31bb460f40ef8ace00ac04d857f0a4a162c45e8831157e3ba457f408f88b6023a011c02304fa03ba099c57b02f21fe4275412590ca39ea077c02b0046026c2b38cc8816f198c9d440238ace00ac00392df0a4a02dc592849f0b1222f44608855113e206c0778ca30266077c15b8eaf0046303406186c10cf211bc120852f03a1008e2b380070a4a4b7c592849f0b1216143ca8ca3117e1fec003812505a21c9c5e98caf004631da0efc0b718be2c942b3802b000e149496f849f0b1222f4418842501de04cc65188bf0ff616143f182d1253e463c5e987270bd232bc63b83990c42303434b80c306de196c32b92bd040a036c15e41339946159c2928b25093e162445e90f5106222ec4328ca50b824e5ca6e83370672317c73d802118ed03be05b8b2501de077c2c281331171077e05b81df181a317c1b78b25093e159c01580070a4a4b7c2c488c110361b045e980ef0522081624f85670a4a1624460881b181a1b0406188bd10621ee445f87fb10aa298c61c82210a5e090c3328aaf0e4e1e143c487570e9a19fa0efc0ef0056001c05b8b2526f21a3c2b3852525be127c2c488bf0ff622f44188425155e1c9c657862118ed03be2b3802b000e149496f80b7164a127c2c488bd106217040038b2501de4b7c292849f194a230c60683810ace162445f87fb117621942c287df025e4ef4010828f18ee1dcc61c813f0eb20e4473d8caf1f12416c14f872702fa077c17640efa5be149424f85670b1222f487a83d2816f161405b8253110e094c05b80ef0056001c29292df040a1cd445d90f31d0622f487a886310623eac19b93470042216a15ec1d30515094e05b80ef0056001c29292df0b0a1f8c12983570e6a22fc3fd8eaf057a4a7a1abc5250ace2c8457f849d12c21d4c2c38abf117e4a7c3fd943084a71494102849f0e6a094c3bb88bb117a328460590f310aa030c33c8448840b2b7c5908723164502de077802b000e159c7578357093e1cd445d88c121e6206c74180b7040a008440786c110e1081675780b70056001c29285670f35048e24f8825186e16a45f540b78056001c1ab87351182206c24f8eaf01de081437b80b717ea1b041488bb8816f0e142be8735117e1fec8cb88bd113e22ec879849f0db214942b38753116e1e1428987270e661cac2fc8aaf0f5e1a2c37f8045010a061c15f94871046057c0ad8633010601fc09c88d722ae20f43f581231ad246d422880b708d91bde39a88bf0ff622f442a88bb21e614943a9942d1f5620945f58343066e1e14393947b155d081639a88bb21e6127c29292df0b0a1f7c10286f70ebe1dde5fa88c318b91d7e4a3829117a10d5e75780ef0056001c96f85670a4a162c45d90f31d062c341cc88bd21ea1f9c1c2857d117e1fec8cb8753116e0d5c34f87850e4e2abc3d786ff01ea25442488d13251a2a1237ccadf27062afa310c2bb0af61d7a077ceaf005616140778735117622f487990f50df21f8c3bb88b9000e3a0c2b38525004231cc3a98c750c4246c23bbc5850056001c0778735117e1fec7578851024a1c9c3bb48518df200ac00380ef0e6a22ec87986f71f560cdc2c287e3093e00ac003852525be08141468bcf22c62f4237cceaf0056001c29285670df20a3c3cdc0210ea606dc8d846f98056001c0778735117e1fec75785250b0a1be415e81248eef1494a71475f903e05ec07980ed05ae072c7e246f981de1cd445d90f3051e00ac00386f78dee50b460f46f78056001ca1686ed928e30da102c1eb010e0cd410240ef9d5e159c01580070a4a1d4c3768b21093a21ac37c86a701de2bc2376c7530a4a0a3c1ab46c5827e4e1a2ddc4671b9116363af90de8b03462c564444986de43ac7d543c78dda1bdc8c741658c5a40ba080c57925fa197202cc679100900ae01585850202) (q (ReplayFast.packedGroup 6 0x31fa4a7c023145d25360118b12928f008c57b494580462fc24a0c023189524fe0118a9e927b008c59c493980462c7a49bc023185524c60118c52925b008c63c4929804631c2490c0231905247e0118c849203008c65348fd8046324a47bc023196923d60118cb691e7008c64e48eb8046322a46fc023193523660118a16919b008c5fc48c780462c12461c02318b123060118c64917f008c63348bd804631a245dc02315c922d60118c009143008c60c489b8046301a439c023177921c60118baa90d7008c5e2486780462f32431c02317c921760118b5a90b7008c5c6485180462dba424c023158920ae0118be6904b008c56a480f80462f5a403c0231675200e0118c428ff3008c61947eb804632023f3c02319551f4e0118c9e8fa3008c66047b980462cf23dbc02318991ebe0118c1a8f37008c656478d80462ca23bfc02318c11df60118c0e8eef0dd45ed46598cb2291a3bac74309cd1d7e0608b868eb714ec27447359f7e061235ec6bd160d1b463b386d08b2315bc06085908e6701b41f54507890a141a2b3c31120ae4122188c727119a415c82542398ace08e43998311080e41ba399c413278919c60118c070ce231620a0c02302811c8e01187231675151e01186931856312c19fc56d067d0b0e15082c2848b0d9c12243e580460f9204ec38b06e60e94427854701391cae1c78faa8e47331458947038fca1bfa0fec02303f9022e011808a836b008c0da46ff8046028c58f46f780463ecc3518c9e8ddb538c480890321e621848b787bc8d9f4f3458b46c9a4a62a449b84309826a0c22360d1a5000d1af67328ac6848f1e542bc8e7e83a3163412340d181a2181a07bc1d101ed1a863a9875918ed17b609f81b08b1b1d4c3ac8b7c836f06dc61c839118ed139e2bc84e70bda138a2c2c7b50b1907c62c181f0847314842c24003800608e20a3c399028d1a4e0118c22810302048ac42cf8af60b3a345c455123d1a1e2588686848b0914a4c467f87921392331cd130206467232fcfdf0b69195e5659515157919567bf90ab09e6422a313c38d071e2da230ac7550f0d17ce06b91d08bb71c0c385918e85c30b8478945cf8f5e1bfc3d945c3a15a3e04279908c83eb0fec847405b80b638620d5c1ab03e917067bc84fb210516d631c863f00f112fe25f851885d7095417545b38d8612422c0d3830b01029e05380248b5355d4a13458f8b72499a2c6c7530be50ab63ac8c8683770bb484d832b0375050e0a182ac80a70e849b293df0c4e1dac0a683290656014a2c5c7df26310d361508391069a219a2c4c7310f0a240448188ab21ea293204ec2a106de21dc04e886129e902763c6887510ee027487a949a8acf16142b3458786a24a6a2c2c5850bb60c422c2c403081e1044710457f9c6e40241fe8e268acf542471a45519fba08722a7cd130efd1516332872704d5150e3f488fb0e6d08ee090815b047606c2099c7d3026514c65de82a11789134e4248736858b4ebc3de42c1a83a134a121c62f01d108fe29585308477090c413423786d2526443a887710f221944309197046d05a61c58369074605a443b423785be44c43be880682d3058409082a110c220c40b6816905820b142a2823b046e08fa022c3850afa46ec022454190e61322298c7531db650b2297c36b11b643b44894525845a51ca289c5c30fa11406418856a893f012c008410189720402228c3830cba1a24217422788a21a8433482270ca900de01b8faa893b064c43a43d389420f4a238c37f0b6911b60fc848e88b715cc273444986f21d6a212c1e722b1105e15582ec87a73d4429f8f00872f44bc9a041d9895214e4a3741d7905607640eb435788ee4a1219dc7950d26137218cc3830d22178c3d94311a0ce428c2058e3682c708a41cb816285e7408474f846320710b46896856a858f1e5c9ef876b05e5059624c8164857b0aec0e5827d9f8a0092103c319040d04ce8c7868b082e0e140994253a5ee0c420d8c1b11dd1090e2a08802840b0a84102422ba5ea44c2102c38b024b0eb4092887483e33a0c09f858c83a32f8c9c341b1824230ea0d2c68106ee16ca099c5cf0d7a10ba015c181073231da011c0230ace00ac664800682470e0ca7640c786f64ea2047c38d0e2d008e0638023011e127c2b3802b000e14c42bf858f117622f445f88ab113e1fec7578123112e045c0d280f50daa4dc492981350e92141428083cd0aa212cc249845508a61d241c281b10f4e1a5c09993e3025a187a0d8d431155d06960158023011e031c75780070a62048c44b829882470e842c2895d0e92048c3f293ba8247127c2c788bf0ff6465c460881b117a43d442a857f074207c43618777249a1e142898c0b0e5625443608bd1034a0a4409141a598160dbc24f86c10186296c2b38221058e14bc11e8243095619fc15f85f91e79031e0d28567011e153c292849f0afe162401183a103623abc0e886cf0d9222fc8cb88bd113e15f40728951155e2a143328347016a12ec063846e83a3507c24f854f0a4a159c2bf8589117e1fec8cb88bd113e0e843cb93c303a24ef412e881483a31d242a785250f0a1c9c55786650706254454280b5019a39dc237899502760efc32f80f30e8d033e31081848017002c00480cf0a1506c63108eae834b159c047854f0a4a127c2bf8589117e465c45e889f1176) (ReplayFast.packedGroup 6 0x22eca5889e28007064c029941f000653044b787490ec21d9c1a5808b0aa615a4403836d0bbe1e342998ad10c620a4c4124003801603cc0768193283e0dec02983a100060614167894b0116065c213850b0ad2201c0bc85650aa9002e04580c7030a064ca0f808b128e014c4a6839126820e8416780a50166002c0ee88068327064c04581851272199c4ac93710296094c17480a5117619641b494b1074d0ba6045837d02f22a142b281fd06da0e9c43b90f50f4a462c4b0828f1175094e0b891d1084d064e0c2812f0116064c2908939128e1ee41b285330f1a12e44d5921d026a05343a4865d129a22ec1bd83bb03fa0db43438253053e1a144124193832600840c241939012022c49c89470f7225344af82e9032621d48744193853e43cc432819311b602bc1b480c7104a0a4c45d468793c60db424e42e99272251c1b2894d12be0ba419986859272197445d81a707760bb440387270ada331232ecc17060e212432cc6cb100d0ba649d82e88a1b244c49c434b830a0b3e49c808b11860d2c46f868512de528c479874912521cc42b688811fb2245c08d87fb059e1e1429988ea8697032c44d86d901461e5c27787e50d820d2c15d845512c5089604588c281971b6449c895b019624e4045865d046a1b6419780c30cf20a649b892531426502c9f1865881970e843cb81851272022c36c86ff0fca0e1434381810d2e494c36a86d10d16145409d87610a1a0bbc112852926f613fc13780ca8d2f08d4346c6d905311a1e11a86d901ea0a6232ec6d90e0624e436c895b046a061449c808b0db20a64117c045070a1e541cc937113e203d436492530daa05243b48207063a04ec34384ff045e0a74a25861e8cb31a5c74c457f865629aa138c36904e221d4489455586f6213c44687270ffd13e632294790c95115e7c28e5102a23d12185cf670616383220bc34d07f239021a6c31b03ea103c1fb8e2a83eb104c20881f4863715fc804841507fe4212184c37b082d0b0e17682ab06650a0e3879028846f0d3ca2e41e3846e078c4dc8282854f407c81884631d31000e18d8002846f078c11b840707de38aa11bce2107f641820dcc3830d1206e2007c5750a6a12e432e81010e7a003c32c41699ace0d32064c13f0cd5031e49e80c7167e2c8411b845702d22d041c783a710ea43cc7d5809b01922c543aa830909f20a9c29f838f074e21dc43088750706191c3f680b5023643f439387430f4e0b0c29844f982d22d0449e80c7167e2c841c788b9030614c44168ac688af24f4590836b054d08de0b48b41127a2c8411b8183158e0324468809a86130e3ca9540c9927a031c59f80c90aea1e549b2814d12f108de58a8ae7127a2c840c18ac7270620c421a4169927a031c59f85750faa0e844ec84711642060c5738531158e08dc0b48b14846f24f40638b3f01920e84238853103062b1c3ea87cd0e921bd476f809b0a560c2433540c9927a031c59f85750f2a14d404d8b21046e04d409f8b150732060c0c08ac70b3a166c0b088d111722d0429887cf13b204842448ae701ae121c2b7868d01921cd4264883919d639a425984c51cd613e42aa84571ccd08de49e80c7167e14d4590809b0a4208dc58a839903062b1c4688b410faa1f3423887490a6219ae11d853f036108de49e82a7127a031c59f85351642026c2ba88d116821f544ec88b915ce08dc29842a783062b1a063cb21127a060c56386bd018e2c54153809b00a6238c5a0887710990a9e49e80c7162a060c5638b2111a22d043a787270d7a1e741538877106243d48889321023601ec4c842a7875a2c82063c93d1642060c56386bd003221dc471809b11a21d6409f8b410f2e0e842b68b2107160db4a4c8cc51286191c05088750e5e1ca457380c5017619ac432830105fe0a7c1539113113a2be203dc79700f63b2c063474fa74e2c822e4c5750e9d117622e880c8b0b16143508c988b13060c11542778b061d4c2958588845709dc4ba8b6116aa08ac9838b588457208c1158b5326ca053442e85c916be15d43ca897998fa143c7cc48238a6a2172115c2f110462d5413b897516c204d4a7587550455208e42e853512ea31f47cc864d0c36531c87e835907ba44622e4c85d04ee25d45b08b55071e1c5c43b90f510ea43cc29a88810a7e23148718b530e92172213bc27716aa25d45b08b5110ba25e42ce882316be1f649bb8b590463205425c87830461208e5aa885d157209dc2ce897516c20e3c5a8879d06da1f741d3887510ee21e487990f5232e1cac5ac856d291e1c9c87e811b0262208c1d88b5692f309dc2cb885c92ef14d42e4427796a209dc45c8b5e84ef25dc5ae8b5512ea09dc5b0497790ba12b45aa897516c229149bb8b5892eb21744ba8b5d16aa0eb443b90f512ee1f549e68b5e92ef25d45ae8b5515720eb443d87fd01b21a7ca248b57148221724baca9710b925ce3178a1d075925c629a934a920705ec02d48ed8a56538a3cfcde31ed2055c78246f18de22d72300c6010f3d0d0690c8903068223b24b5c731047d258649e8675100d17de33a85f683871fe40e18928918319148e093448cb71e541bf93a90cb62052298c8c10a62316c0bb8b068a63060c5b84023804614c23d1c0230f451c16011870492bf008c4cc495b804629f2051c0230145256601194cc92af008c9f649558046))))) (q (q (q (ReplayFast.packedGroup 6 0x19c44338ed9010e03c4a5c8df082d324a43e98755056e0cbc3c78003000e1dcc09f8168831b0a1c0c68287112e09e40458141123e2fec16e418d912e0b32002c1fd050e06340c286a3000a0b3604588c3117a09169bb8252800b061435182450236001413c891f260e0b7213cc003000e06d42d740058afa001406d82cd0ded09163478aaf0e4e1a8c0f7892904f21bda0f7c9590e2e091443c891f0ff623b416e418d83fa061414383c70bb6022c0228897031a0cbc00181b50ee63ebc82590370ba603ec70b826f24763ff402e81ef20a60c4c47883ed0c3240a2058c0b106c50bbe295904283fb248447981fd117e081400188f485d3000c04d42dfa29a0b7a16ec00312a90a1e46f8003050e0b743f5820511ed0a1e143853085bb061416e82e18c420a6216ec0c705ba507c16e80a30fca0614143822e85bb256c06342878116031a065c8df0196226ca0f818511be032c44d82bb11be24e404588c326e205ec065889b050e15f43e982cd8006207c47e91e512510a1e46f893901960a1c44d427d8122024c0e583bd04f907d618d834d03ea105c71442c98b621712158c58f25ad0a5e8c588cc850f507c3d14279a3ca094e0018006849b039403b4201809a14449b28229051a174414541ed80ee223a0ccc6050bf50136001804d035612440be819883d32dd43aa8b888333166c0cc41ab82fe0136001804d035603b416b81fb098214d428c41ab8e2a013600181cf00ee1c6429a8f99029a12e4026835302f61244256859f01b2531c87c828b05320dec1c1858e80ef0d6402590fc809b01dc026419782ca4c5a0b7c21d04f207a203bc1970006167c06c404d8006065c254816f029a01341b081ab03d6167c0bd85950b36124c65f8a6f08aa114c294930904022214023804b21fa093c30e860f03da093403b8e48849b093484a8415213109361ff824c83db07b412981571daa3cd47a489151e3d094e6ea8e331cb224547034201a61213941ac82dd0092531c30e9470838b15cc8bc41ab832e06ac00184ad053906ae0018197095a4e2402641978fc205be001805f02de29120c9cfa3042e0c7a0b7c003030201341b085951e2d0136001804d0abe1584a0684930b362dea026c0030a6a0d6c026405b9f4a3d3c0aa8df0809b000c02d836326ca124c2488cbf0302440c22a92c50b3e12b40a2814b004a1a0c39080d902de1e2c3b886b10c1e01340c9819705c213920cbc29b035643ea0c9c33305924abc16681eb042a0ac40c988ef1e823f9492790ce8327064c3c08f4502ae39420c9cf4b02ae396a026c047009a099414c416fa6ca43941454147a4d6324202dc05b0006051c248817b00be22e20a3c00300b6167c45c403183d600c2052cf2902a63dba02dc00300b60d8a02fc59d0b3e51d202dc535039e1a0c7cc400b80161fe41ca87d280170e3c1c687b6800b0e047854003830a12e42bd8005070a1d2c366845500b6017c001812d039607ec29484a3256a136c31d85cf0921000e0018005030a259439f87390af61e0c072805f00b61b3400586d106aa32f44ad4003800a06144b28a850e9611543fb83850f2a15ec3c18003028e05140be80a5107e0a5a0a3c005030a259402f805b0fee1b3425c851f030247b465e92b480bf061400180050fee0cbc3a584550d9a15ec3c184b901e605ec0e585191356147c54289650a42135c3a486070e4e03943078817179223aa02dc0050e9611540c286cd0fee0e143ca857b0f06002c00180a3253e1f6c21787390e7e1afc02d830301e603d4143817f03960d8c5429441107d016e0028185001605bc0514005830a15ec25c800b00060f940cb88d508aa017c1f4848508ee120c0e59365038a0bbc19781810fbe016c1a7800480bf061425c857b00160f940cb88d508aa1e0c0a3847b00be1f7c1d0895d0b7a4d042948b49025a19fa02fc185000612e42bd800b07ca065c46a814708f64d94197847909de4d5481590551de2180c02f83db112a49d4100858f298e145c82d84d7032640841f987092099080682a9059059e022470c809f03d617ec1008ffe828f061425c857b00160f940cb88d508aa1e0c00181c50a3e094c3ef82e926ca1d943b680f3090e01e40e58dd1028e0f248ad42e98fbe0cbc32690392056481482c82cf01120fe41f78e19209a4a6481042cf8efe1cc43f342538972071428c85210a3e06142bd800b07ca065c46a84550f060b3c2de934101b603cc0e583ad10f6206c12982d7248a0d440bc80b523d203fc14980870112203a129c749079224ec3a341c5830a12e42bd800b07ca065c46a84550f06000c0a6814b065e072c0fd8253074225742de8b49038a2f82129c7df207205ec77880fb01f238643038e9e832f0f744d584ab07120ed20c9c79b0eaa24b20b2c0c1018608aa047c5790631002e00588070ada002c4038003118e220448e88010e6224e41b9850d0e46199c4a3400b830a24e400587b9071e000c463808f026a05344a6895f05420bfc43488790e2d023e49c800b0f72000c463836726e2251c3fb894d282a21d4047400b80060e84a6087f70e960cbc22a800b076a26aa005c0c70f1a12c415c81648007064c0cb800b0696022c0638003117601643658848832f002c001819306964dac04588071176014e18389468017000c0c9805329820d2c045894d100e) (q (ReplayFast.packedGroup 6 0x5b60a38727025623ac2b98b1b03ee03641b8816d0a4214d464487310242160c3a9823b191e04d42ce8fef0f5a0e0c3328c03017e1ddc41a8859235e0ae20b6c12b04f2323c475857302da2f0c646416d825609e46478795056e051c39388eb0ae607dc0b684b900ee139c34e82fb069e06020b6c12b058a07dc06c83711912160c3a981ef0a5647946179149047608fca1686a7048604d41cc8923124a249c0c08831115e217c06d816d04e609a2162c1f70242036213cc731028f04ac1638c8f0f2a23ac2b987b505d214d425c8563060e09e40a382c518a90b7e3a1837f09cd0b16174812b11d614d41638c8f0f2a15cc25c8563060e08fc0fb80d906e20b7c29f839305890c1e0a69365090a3e62174c12b058e323c0fb80d919120ba445c8c5506e20484175c52b0ea6160c37642e98256322429587530b0607dc06c82e918aa0dc409086ec85d304ac1638c8f0e8623ac3ec8c8d05d22c6c2cf84a121510ba60958c8911d616740958521058e323c3a9858303ee036445c8c5506e204841a0878485bb04ac0fb8b1b24e60362163c12b03ee2c6c9a8936901b10ae69b88c2e840353bca7e41f7830604ac475419789724a52095c197057207dc620838d165e0b1c09541f785ba1b64174838d05d607dc06c9115075221dc418820085d704ac3ea857513b20b7415c868c85d304ac17582b915e60b741748c3f075a21dc87a88310db222cc9a9911127ea3f549908bed016a046c61087270cca1f2a174c3a1057204ac2ba87d50306276423880d917da2eb461042dd82560bac16e82e9165a0ae4579830715c20e343bc8b010ade065c597812b018e1f5c3239181111a213c05a887708d21c9c41882932222046c2aa807b110a0ccc81042e985720b74579838d0256031c7d98c1715c10b7616e823f057204ac17487bf120e30f2174c2b9032e1efc62042dd86d60e2ca3542b985ba0ae409542dd832e0b7215cd16126e203d436a92530b3e47220cbc12b05d6065c15c812b05d60e3c095884d10ea21dc87982e885cf0cac17341c197f6001a0cbc12b03060e3c06c81c1032e191a0e0c12b01b207047d98a5316550b3e88b823e83830e3c09581c103ba2cb41d6887521e63eac00382eb071e04ac416827916010b1ea7082ea85730e3ca708b2c83ef060c09541c18256294c175412b82561e6c1ad870482571c14095823f05420e2c1b3949910ea219473d8354825704aca51878d030a022c0958133059e0e6c1a6412b8f1a0f943c681850af6022c3828001070a07dc0e0811b067a14f499e812b0ac612ec15c8bc920821d2439f83868573046c5428727057e2abc92a8fa4838306140fb83ad10f2465c43b886107361c140e0876b0a7a4cf44a88f24838315ec1cd82c7053e070419e8727057214f42b342c787360c8c09a815b0a420b1c99e41f786961dfc0fb879b06b74c1c1aac003120107de1a5832f067a0d2c1aa878d075a21e43fd887710aa0cbc3bf836700024cf40fb8621112e494c14c41f7870a1d243b1876923fa1e1410f8727155e07dc33293850ef90d56197839b059e0cf41a6d33d0cc225721a5c08b0f190c6e6018c5507061dd2189c67921c10bae0c180d885d3238c7d5800685bb0b7406c8c9102ee2cba16ec1830f350b362ab85a085474f445424201a68e2cb40d5c1dd018d036606c8b9303562e2c9bb8b7e8357216c0d58b91040209e62ba853509721d0c2d18814840303645c9885b16fe0e3c5b5871710ea43cc13c8b8f040208fc333814d16ca1a9c49787ba84f3216c0d58b910aea1f644b8420181b22e4c5bf838f0e2e21d443283670eaa505489887ab16c903660d58b9110b62dfc3ea857526b2036456087490d3e0eb443d88790ffa1fec100823f1dbe2e2c29587850e4e220c3d68b8f0cca4382100c1ab1722216c5bf87d5074211c45b593590e9216bc0078b8a83572dfc13c885b03562e4c100838b047e0c3c2ce8ede840306ac5c9885b152e07745c741ab90b609e400081ab047e231429f8cc50e4e1cc42b985350972071439d90fd00ee2dac100878b08aa04a43e0802484030a8c0d5823f071e09e4560879d222a0e74a4c887521e61eec9b880f50d3e08049d5822a854706ac3aa823e835709e40d5866716c906ae13c936500020e3c42d918110ea43cc15187490f761a7c0d585730a1d0a8e42d897704f309e45c98983171509e613c8a9710b509e69cf8b8e847f31b4587892d075a21dc418945703062dda08fd53f0795043609c82a3023e12d40864225844a1fe43ce82b70a8d089611f833d044908fe11287310f3a200c295894707ca08fc48587850e9225ba11fd3a30ff108963db87f9260e000c40141fd8f7250b417441ef8a564dc409a823a831b1f642964119811624e41b6894d07160e8c43b90f50232462c45d4119811624e44a6838b285e06149de856d109e1c9c149833305d503c609a8396800b0a1c0fe8005030a24e44a6838b0afa225c3dc816912be03c48718727125604644009373117505a62c182e881e3438c90c892b0a56200404d86cb0e2e231a002c1fd050e00140c2857d01e21a8c08c872702d20eb443d887910361fec16681ef02362a1405a80ff010e055c149882b1bda21aa0b4c28f0dee15f408c87270ff208fc12940f1850e063411282b7008a225c44d83850afa0cbc0b487f90522) (ReplayFast.packedGroup 6 0x126686382cf2159125e24b9075215a0e5c7244497892e41b41c38e24892f090403c8e3e892715cc029447b857a0e043c3415d811205721edc39d07b503be3ac80ef10da32ba23cd2b110a11136095859f081e11341aa835b218d11c671f831b211911a63ac80f0889b38cc84690990b360b6484a40b78556125c0e980b72812024c93090fa87471c5c1d1836d117d112e46688a1114e2512224c0531261111e09a83ee884f19542e084f509e23dca20bc50703f110567588dc705b23aca209cea9069a3aca208ce51075e3892207ce491ca20d34719440d9d423acc1d78eb0881710248ea9276881349c424644078e421dba202c65103321814136886e8807060c00e44018306014a0fbc60b03ed05a602083cb0b5a05a21ffc2cd0a310ff629a800287f7000c29e43f98c4a1d5c3c343f790ee0fd6471858887e73934858834b212d0a0e3368283204a13ec821428389e60a0a1f8c1d50096054a1f7c52b270d0fb61208e0e858b0e7416287071c810fa633c83d287b70b143c3437586ea48da1e9c1b507a50f5e30b94ac87a70af437343b781320ee21bbc37906ee08aa032d0a3025618bc032920b20050196856908302561b641eb8065214617f41e9925d05e246a41db43d780ca428c2fe8267039a212c44983b687a745fc10a829a87a306d415e90a2879f1ec41d643c7a0f2090486143bb87da18ca1dbc3ed07ad01e62058078876b103403c43af881201e21d4c49b00f10e762998078872f101c03c4389880a01e21c3c41100f10e06293807886b7100403c435587fe01e21a6c3fd00f10d2e1fd807886830fe403c432387ee01e218dc3f500f10c5e1f9807885db0fc403c42e987de01e2171c3d100f10b761e7807885b3105403c42cf882601e2163c40f00f10b163188078857b18b403c42b98ebe2c8a0fac57903e9066602e8198836f30b40db427f9016014a13cc5c900a509a602e8199108e239413686050ca21ad2129c571089109461a78fee8487179488c4241880601e2051c0a3003908fea6580788113022403c423b9ed640ec0aa8e108473141c1f5422f8c1a15d42ce8aa10a76190c37487ad0d6e131c97941fd84fe04cc1288e6083ef019498741538f3e29a40a981551bad07d639c93b683cf13e40ea41e3a622078c0a981571bcd078e79b8f0702aa376a0eac239089a01e20dec4c71e9906d624c8078835b119c83e416d912224cc321416980da11dc0e283ea828f06d42c5413381f603e46e2408d811a01e2095c44b03ea01e2066c38f013902a61538e9108c23a4a00ac79d0db2001400a812b015204cc06682bc826704ac05480470f3a1b64002839923d20602054c0470f3a1b640028399070a014c3ca83bd015602a41b18317020a1a0c26e8aaf253e1bec37591a327de079a095ca8509c20d2200ac79d0db200141cc80150012052417a4119888e078c03c4053811600760c280530042007206cc6952799007606c880700a6007408c896081e314142a48502803b24e44a6838b01b2007440340d98f3a001406c86d9110e014a06cc053030a253406c93bd030a24e40b8818500a60df42be8179016a0e2c3ca86cb102a1d0c04d8665024a0614029837d053e0ce44dd82ed293222ec0ca887710aa090206cc185129a15f402983a112720e2c3ca837d075a21d443280d9023605e43658815013639dc9218e7a81b324e41d68879232e50a4129405380a6061449c88c70006188404d8205129902762c187530a564862029c939118e0d9c02987b900062fec04d40538006014c04d937100a6061406c88071272231c04e83ad10ea219409a94cf045e253206cc09d050e22ec49c856d075d027602988bb1272231c0ea83b7100e1d24398809d129a0b6404d852b1791014e45d8939118e251c02982870cee201c1438003013614ac0c28939108221d487980d90f720e8443c919712a22a1433c80b5141103660b490b880a71b6449c8185128e210443a90f300a60014403813303f9014e029893880f307dc06c812b01e2323c1bc8079192223ac0a39347107224741728a971919051e0958b1a81e307dc06c812b0ade23ac03c8c910faa22e462a80f10a4214d464485ed036208fc09a81bd11064d046018c8d1636036c40c40f1825601e464888eb0dea12543ea88b918aa15d49ac89d9001e1d246018c8903ee03640958b1b017e01e464881210a561ddc33580f1106901e60958b1b03ee036403c8c03017e05b462a827906fe20541348243191a08ec0a387270f6a23ac27381ad01ae128425c84bb0ede32243a9859f1d7101e6095816d18aa09e440a86650002090c646823b163607dc11a831b0d121a449a8855d097212f425d83d300f230bc369937101ea445ca1f849284f309a412187b50fb909a60958243191a05b462a88b904d1090e121812b11d600040b68c551016323c11d81470e4e15cc58d81f701b207844a1882f18060a3c8798c2f285a322425c90fd00ee071417181290d6608dc16b80b2848704ac475816d18aa202c6478b1b03ee0364332897a847704ac0b68c5511d608ec121880b191d090e0958243180607dc4a180d8848704ac47585351912160c0b68c550002090c09588eb03ee036411d8fb3191e0de458d8273924620c49a3423b8256323411d826985ba323a121cfab1caa0b3c8a4423b825623ac0b688e118a9))) (q (ReplayFast.packedGroup 6 0x2282056c01d01862822054c941044a1a4a029c0f301da072c2bd817906a23f0416b8353001625bc36180230732505c10983c9035e013c13e843d042a0c7a00dc01d075a21ec40d887710aa21d4455887d01b6006c0a0896f0e921b0c36c87970f6a02d407f807d0112020c03f86412822112c17e83051fc6046429083cd037a3d3424280f10bea12cc1ec8151027213f432794170a96087c3f8823d291a061c2ec81590fea23a444493251e5a3cac2fc86ac802b0b840c2400b803a256c00587d3019e1ebc00a8665018628240c287b70522008a00ac185004600744ad800b019e02a43e983ad015a19040f584ab10f21fec43b886110aa1ebc02988bd127e1b6400a8aaf0e4e030c3e2819b01aa01f40ea85210a6e2f243c4800705221d5c3a683bb0f6e235c3378a0881ab007400580cf0f5e030c43c919710f6206c1cc80ff01b64d940c093c1000d02b643c919710f6206c00e8089073a057c08d8185150a02d41d481068153002c00e80cf0f5e1f4c9d587d08037125425580891fad002e0c28245003a256c056800b073a006c1d480a907f6176c71a40a9873209bc9109469012d006e122800b073a008446187df11e61cc400180070a7a1d4c86882b1219d002e0568021118602a400587df11e61cc400d827d1cb6000c158890f000d006e00e895b015203b49b2800712d60a443fc400b815200744ad800b04de09f400d84ab05ae1154246848f07be0352005c01d12b600541c280a90c8212ac01088c30af6075429b80070522002c3fc862111360dbc0618fab013a248c393885523661eca056c57b004202a400e895b00fa02242558641015a1e5400a81d50232148429b83cd000e160c3a9829100160f842a08fab013a249439388af09d6038625984fc81ab0e1431d86b9085d02b646188f302c61cc4001800704ee054417540a980460612051c233015a4782031c7e30145008e20080e10306007400380f7010e0cd4011809f070214f47074023830603dc19a80d509560074043802303860eb443d881b00c606440ed93d92592504405441db83b638320c8c44103be38344b7819128223e2c709831d08ce4fca0efd3d92471018e0e1818301ee0cd406a84ab003a021c0ef87df1c3207cc21c80410882271403141f3a07240841798461242e097482841df830603dc19a80d5003a021c00a81df20720f3c380907c83bf060c07b833501aa005400e808700460e640f981db9c32382438084611c25070e0c180f7066a035400e8087000e008c1cc81df0fa61d4c0e1801503e6385c0ed92d7069107ce697826f04f5077e0c180f701aa007401188970385035600e828707ca256c25080d5010e3f5c1d683cf01b621e405a9341232e2a1409a811b28c1070e4798621113619c4908416386ce0dcc47941138c42226a07bc183000e03dc2958867075a0a1c43b90f5279a218c43c919700460a7414d816303bd03de0c1886701ee218c44b9377105503de0c18867004600749d5862110e1008e0c180230db2001407b886710e60cfc43540f78306000c0c18023000e007419680f7051e4dc407a81f322d6284c385885681ef007413481c3022612ac46189290ff20e0415080f684d31b640028135027e4dc4494893112ae22920f9c28f26e203d48b58a1303f9070e00e8087065a4b9408981c31ec637f2089c6d9000a1e744ab83a310f2465c1f740238306007414384a10306008c00e8087053a035414d83ad079e4dc4a0f8879016a04d43d19197054503860c180028047219c4358023075a21d443288670716000c73d800681ab032c14d40438c7e18f402180e1042e179481082190146386403c85268087141407085e10c7a42ec05185e501c2179c2828085042e18fc2e581eb1ab6406418d80390432080c2948e0d1fe6464c7b381511e46010c41d88c903e640dc28482c927c6132411140439ab606848da8e93046a010c06b939523d203542bb915d08aa4a8a070c1130b3a0384089c63f042e14142f2811304d2086429442698c7a12c2089c63d096214b43da863f0002085c28285e70bca178431e81eb010a40c480c831b0432080c8c98e0d1fe63d9c0a88f23022640cc1348eed09aa105a089c7c30daa40dc14c8235022514b631e92c70c7a1f8c070c2170a0a17942f1863f0b3e4064816852905da03848114529a03240b403c8e0c863740648118219063511c6238906c86370c6c70645278b36411228fc51f06aa01e4831451f9c660bb4712451786364252288c47d219912c631f84b08a1b14348328e1d06aa4172286c50d00f20c6c841450d9c4e0bb471a44c989061322070c35901c1141631f863d0a0a142e1d480c68a0f09041cb8e570b3a390a282c63f036909463ea82bd075a21e43fd87870f121d2439382510f9909e63a1827885870b0c19a450389e6386481c834b059e40ac95f904c89f3377c1a08dd889eb13e427a83970712384227cd0191c1a0ed481744f59c120b3c80e44f39c3240841cb903889df06d415e83d10b3a42ca273c4db17f51396721834b2121138627082e906963892270ce33072e418a153c2a720e20b6483b42a7876a01e486040b18162158a0d6c397070e41c2054c2a7035a02a220ec6f10cf208aa08fc41d09b2047c1f544db86d60da411544c7a14a421ca868f7c89473af486084672145126e71a85bb1c85) (q (ReplayFast.packedGroup 6 0x4172137c02901ee1c72136c4b90465058e0b183c7058e0e24839406f80de3e62134c52904d20e5c1f642699c120e1c80d419782b6065a0c6c18d20ca417c1a0906e831b06348418317214506361748389211d000e0c6800280a7014c001425184a2000a08fc11f000509362938002848b141c001423d87fe000a0b4c169000508ce7e5800284633d74001422f91f2000a112c45b0005088e1668002843f0934001405f80be000a03bc077000507b60f68002838b0714001400f801e000a103c75b000507660ec800283e74d2c001411d823a000a0f3c9350005077e482800283b71c4400141d391de000a0e7ca970005070e63e8002837f12bc00141bda4f2000a0d9ca45000506be5208002833f073c001419b86b2000a0c8c6f50005061e87e8002830b4d8400141838a76000a0b9c5390005056e2b9800282b31f6400141478fae000a096c7d50005049e2568002821b1684001410b8b3e000a083c597000503be2ca800281bf164c00140dd8aea000a065c3872181030e1a0835b1c7902f62c688d1055902a60c180028117000c1ee8430810712a4001407f995201fc6f08dee80ff055c0aa8f0880c7167400140458b36000a01cc0391f6d0076001859d000604ac24a844c8007000c00e40298c96010c321400da2ba0024919400b9cae42ec1a5909c800b22c444593d50255000e02286d9001600143ce808b065e000c0a3800d267a14f40448e0f27264f6496c804109d2163c8b8896e801b061402286d9001600143ce808b065e000c0a3802912de008c36c800b000a1e749f19205052205ec00680230c8212aca498293037e087436185b3091e4cfc26894888053011436c800b000a1e74045832f0006051c9a080ed008a022c005832f0db200143ce8003028e25bc022818500461b6400580050f3a022c1978003028e498ca0580290526022c02286d9001600143ce800327c64814a05832f028e008c2bd829100c6008c32084ab0af6524c361848b0aba522427584370aa100a601183a1024e04b40b9802905020d8c149823280c712141ec4045817a022c0018007008a032c461800b0ff224a41f2818501de1c9c5578853150901161f2804500fe002c1d6887510ca000c00380630152020ca0f88b48107020c1d68003000e21dc42a887b0ffa06142958063017a2a1405a80c327861d245e48727057e51f455740c3850e1a7c1894083875a21e48cb8003000e14ac1654045850e0eb443d881b10ee43d443a90f3017a000c0038045026a04fc9e68185030e2a1405a81911fda4d3a022c00b075a01fc43a88650006001c04180a90089020e1f28287075a21d41138877030a12840018007021a21e43fd887b0ffa206c05e8a85016a207408380dd01be020c061894f02b21fd429583f9104222a43f9874d0f09030e2d789ff0eba09b444e86730dc501fe143808b075a21e43fd919710f61ff443b90f510ea219405e8003000e11e446c800b089204fc1c580c30d2612849e68227117e2a1405a852b277e39eca148caf07f2208440e807f0106042c38987f301ba0562061c003000e002c0458287075a21d4879815b074211e443b90f5017a507c466819b0942030c894818083370a5c5098a85117d02f605e8063030a4d04093812d05ad06460058287123e44749b8804482b7112474188bc817b000c09a811b000e02f4295815a817b022c0058003000e209c8cb886510f20eb406588c3125202f43fc4187801624820bcc1d50bc2079a00dc01b0f7905d62c080c882df06d42854163a16241ac1d790a88293433c84f834d21b5050616c807920f504e62088e4882270e1c19182411c3503de3258043228503ae270847080a71f6402940d587261eea067c75315b103260648adf0146026c0678aeb003a1f54574801d03060cf41fa822b086a2b72067cadf0192028c04d801d019e2ba43ec838f003a15d429a823115b620b42c440cf95be0e3c00e80a301360db406a40c995be028c04d801d01922ba47a380cf15d60e3c06ac3f7074d033e00e8edf15ba0fdca4c40c98146026c2018adf11722b6c00e822b001e2bac1c7882c8147028c56f40ad921a010c32540a3803a03240518a97003a060c9d2822b15d2264499040a381462b6c00e837f015a2b7416980c995d600740c188d1045502b60518adb04f22bac395892b1002100c00c822a814700740c180a281530e2c0d940a38a5608ac0518add0eb20322051c22b003a14ac4688e6515d62ba43ea88830446031c051859b0a7608bc27740a39cca2ba44688aeb003a1f5429593750e9219ac09a85750901014e2ba8424808b002c49b4021a09a408418b902a803724943fd83da802b174c0cf400b830a008c00a829100160614011801503a60a3400e802107320f94022801b00a603d49a083bd04de0e149e1802303a60e649a0828b062a081c27f816e80a703aca02401b80161b5400ac185002a006c005845900164d044b783150c421b0c0a4801d0042008c3cb83990b6602642478f8d0146115409d827d02ea07f200dc00b030a008400a88970152007400d88f32492044a00dc00b030a0054010889700460cf4003857b015a1994067823501e603b40e5801b02f6014a067c00b030a005401088970c42112a056c00b030a0054010889701520e3405680cf221a188446640cf8016061400a88970c42) (ReplayFast.packedGroup 6 0x431a1a8cad7159e2b642b691ee85030a0484a432389ce194a158c3fd05610c6606e8319053907663068029238217940ec41579c1a055c81642e1828e06fa145c899157d03962df80e50e4a0d44217428185160a0213dc2e108260c8c1638eac8483103413d82c704823a921acc3f306b20d6c1a08e3a86b338bc167908886af4774204433f858616aa18fc95307d645742d692c303aa1cb401d840a85030a0483a42238956119423a94e70dde088a18ecb4515990c5e0d1917507750bb685090bf06963972174c7430236061a161c4bb0e3208920edc2c303b5047e71282cf20f5032e08f80ca85b7018c71f42d39f020e247c240cb80c6032a0edc1db1bc90b0e1618f75059e3dca153c2d31eed0a9615282a720460b3c81342a786b60d2c81741db9bd60d046f341ad867e06b4799834b1e7106b619f831f059e3cc2098c29d0d520a6a08fc063035a0ba41c490988197076c06590b2819f033c04d404f80c603aa00bc11f0666013c1fe8183002e464c0fc85a4802f018c0c18045002e027c075411f8306018c02282a6809f011400b8183013e13d40c180010306011404f8017023e0464199839901520ff48af82ed065205ec1eb83990556123c22a83bd0262153c16d804f2386035a176c3330732060c0ad92c10c3605b40c0419b9bd6393c70883150ee5005e0318016811b0234044819a85870d2c1ad8f7a802f011400b4295852a0c741ac834b1ca10a56859908d06b638fa00bc29507fa001c26c84d70306027c44282ed066a0ccc16188b906120df406b831706ae373c00b8b4486af001c18b80d7013e0d5c00bc0171ca238fc8af835986820c721abcacd1b9d0c5e046808915ae028c4a18ab685db060c153c09f0a050a967068e0b0682384214ac4d909ae060c04f85e50c9245cc3068613110a140c19a833305863fdc76583090b0e0a9414a41ad83b6418c1a0907a81970c5c846400b854e063c0d6834b06aa4294065800a854f032c0c781ad210e0e1c272800b80c6002a0d6c0cb031e38b471c832306ae13920c7c0cb035a0114085909d06aa432a065c18f019606b60858e568197032c085818e8197032c0c78079008a432a0c7c0cb031e018c0d64245842e169419941ad9cae032c0c7839700c642ea0c7c3bf048a0bb403c8e3881970a9c0658da71aee17942cc40cb854e032c0d6835f06c6221423f847d22be00340c7835906dd0d7e23b81c4835b032c085907e81970d7c0659069035a018c83f40cb86be0a9c06581c5001a056c8578563070e131486040cb910a0d7c15384850906032c8af800d215e063c1c390c109ae13641b7cfe71dfe434c80790d51e86066410fd1011f59032e2298483090a15641af82a707ce0ff410f80cb215d087e08685e524660c0c10f80770e320abc383914086bf0a9c7118e4b19be17941e5815b001245748bc83fd08ee0eac383810c854f0a9c7118cdf06ae390c1638e3906be394c1b1c47709b90d7e1ab87811c850d6623b84de86af018c72b42a7859e0a9c046835707fa457c44284d902b6135c26280451e76054416782d9079a36548028085216e131c7a68fad0c2e3bdc41d90b511921e4a1abc2cf05b2429408590ca854f0b3c31182a7008a41a205ec06d008202f21a4c09f04320d2479c854d00da3cac30384631cdd0d4e04f8219042a3c9a1a4c2191e650cfe27c8dda865b0cb41ce833f21260e741a082bf857e42aa19fc045065a018c19f8341217d0cfe03190a08187030c71882cf21150cb61ce90c500c6437218fc35b0682376a18ed099059e38ca170c2e11d610c6e19a832906650c4e3ee881506690c1618283131c660c8c71f4313870e0d548464305a15a39241a5909485fb056c25c88ca85e7056c08642eda0e2091485241418c1a00a209cc1390282431c1da907485d7147c83a85171c910b4e7b882e91f010b2e1c780e8847301f43a882cf08ad047e19a84f4817b2ecc08f40a18b1a1a8405080bc83372adc56c88d1159d05b60398238807f00fc16985e10596067c01f82d30bc20b2c37d810b00c605bc003816d02f6109a01fc03f0f4e066c175806d07d61c0435842eb807e1e9c17581070216018c0ea84cb0e024a520cdc03f0f4e018c3808196807f0bac0858063007e16b42f581d500da066c1f5427b9d460e2475e41638d561a6a01fc70105d6042c031803f03aa0f048d181ed291200248ea848f02de05ec0f1403f82de0d7c1758163064e018c28a806d26de182401f92d9020e042c000850f26ca06047fb832f04f5058e175810b00c615340b1839d21561dec85142eb8c221bec01442d38216018c0c6835f00390b360858063003e0b4c00e84a300820f2c2f782eb05c20d0416642eb908647da170ceab06823af2169d2990216018c24d82d30e0e192c10b902c85a713941a584671d550b36233909085971bec8a142b182b61cea13bca9303e5063613b818c82271434089850d0562387c1748e28857f042c86842b18a1a0d2c1cb905e849b042c12640ef81de0d5a13cc2790c950ab61c1826a854747cc36f86dd218109e628e860f028e12fa13bc279058e09da13cc27906460904830427984f2419a143c28705160ebc84c429782ca1be2145c31705da431a143d06303a60a061a6907a84f709ec80c427d851a17ca13dd02f075e40b213cc2ed210909de0c6834d075e)))) (q (q (ReplayFast.packedGroup 6 0x46c09a820703020f1416b4075824e056c0868071029a01d4162409587ba01d411e4031802e00c40758023024e000c04a8abf164a2bc459183950ae21e3c0b08023024e056c03880070a56160c7d587c7124619ec75890f504a64c84259845c812b049c01180eb000600c404a8acb15920db45fd8071000d02560758365024e008c001803100fa0dac1d3887710f220c48cb815b00e2001c29588d1277e21fc5a18135027e046c0908f0f26a6094c58c8b0b0e4e194c25d8399061227ac061407182b612e404a4031806203ac011801700e2049c0018abf164a2bc45918395024e056c04680070a56160c0748fab0ea6188c49189250256094c45783cd01c10236093808d037d01c6093802301d600c400b800300e22b2c564836d17f602c40df40718062049c00b81bf00e202c6003808d8f220ec2038c0eb06ca0dac1d388771062049c0118017000614ac4688b430a4615c49a99111161602d4329811b0aaa19ec81681e3061a27aa018c0eb000202f40318031013e008c08c8071000e013c1c0808d016238a2038c09f024e01c49b2833301de09a2038c09f024e01c408f813704f24afc1344137864a1db49548268823f027c0938333066a0e6424983290eda4aa42878112823300c404f812702563d7c067811926ca0e6408382fb0a1e0c6c1f84119813e049c199823b06160e741678e0e819f049c04f812b0046001c1c0808d0163049c01f831f093500c604f8023024e018c0188007009e0e040468e291ebe52b47e186111c8e075405880ce8063027c031814d0666049c134817b01de0a947e1800502b22214018831106a103be09386ef0be102f604f8127017903ae09382e1028e027c05ec0170179037e0b99484801352b400440b1910a0e047c940a7808e029a052c15b22ee067a04bc36106ba056c25c80b103f502460498091004901e60c1826d0786056c1a287830b7901ae29590aa80433c841c48f228027174c18b400d835e0026004884300d6004c006800900f200f409b802080f3004c02280a5208901ae00980450012027c10d839d2089004e00492970012027c00982152071004e0068009013e004c1c482152041004e004809f042a4132006c009013e085400981b300f20024020809700d648842a68885002613b400680e301be135c0039039027e03ac79a834106a503ae8159059043e3ffa06fc009008248842a68013046101e600480410a9a004c158923309b240ac003838106be170a009c04500124c6c020800d013e153404b81eb002601ac1589233110a0f2c0038381027e17bc8659095201a3f948828149108a20f40d08fad1d8a13347a0400980f2011403c800101d6188c14a811901de38fc1c48e2501be06cc26283eb0ac6002424191a30e1a05ba077c62301dd0466075862300f20464077c3b5059e03bc83641198c460a5430d8e3f1cba0e2471284d70ef6396a075c079001a03ac72881190c2618443078e071c660bb427d82f9002e07ac0fb411981d6394403c800100521b6408c8e330366005c0fc915f03d63754703811f0906396420286fd0015047e00b804302b611b409c8562823306cc02740eb80f2046485980eb09b21d42075c07901d6184400084f301be05b4122411980f2003408c811f01d618441b183970002054479780df02da132424786fd0016119c3598ea6823f0d2c03c800d09b2047a09cc4bb05ed047e9198009036605448ae8f3482330e5c03c811f01df136411c407980f202f61828497035a02f407790b3070e3942077c2d9058e38fa05ec305092e06b424c8e4880f301e409c8001001a01fc02580bd07020554003840f01de491a05ec139024e3924863835b01124254063841b031e1b6c2884079824e01e41e68f99000e0e0408c80f721a101e600680bd00f20554719407980f200248c284770002071205ed095024e0d8a03cc12724660d8c175400d817a3e0404180bd1f02066c0068f85017a3e0469483af069a0b647b88f7702d237ba006c0bd1f02003421f9296801b02f47c08045017a3e040418def1a523e0c03c83551ee23ddc006815b1cfd02f605e849505e502f624a81af017a37bc167839706963e147b88f77035b06cc00640bd835e12540d680bd1ee24a5c16941ad892a3ddc153834125323e120cdc0451f05046627d84f11f05032e020939281870e642d485a680d301a4022806902160a040858286814312f4119406981960632027c00702b6013c05486a5023201a494b8127079a032a034c0a9079a013c94c8127008248842d983cb05920cb427d809700d2056c04f89530232018c10a8f6e809f02841e68127009e044a050c0c301421794961815b000e04661e6838103e600fc16640c38142090c1e68127002e1c1c379821712061242050c3cd024e04ac08c84d9035a135c1ac801703d602840cd835b110a02147d6883b11921dec0618e0d1c7e07fc0a395351bfd066e05083cd024e04ac03190b281430f3409382a5079a049c095811909b206b400b81eb09ae0d641a0834b000e22146fb8fad1076232416e82e3052607fc7019105039a0bc409f8391065e076c13f8ff71426077c0548dcb0336119c05041f783ee441210fc21f22090e8e816806320710e16357833286fb17ac2e34373830606420aec39d02b9044e222811286df056c00b810c86c71844014435f8682) (q (ReplayFast.packedGroup 6 0x6fc0004003808e4772000c021003a073c05480af01ae00040ac80090016001c45c80030d7e02c4075866500a602246e7405380ba02bc0518657270620d442c8375100a08845784003824e000c0ac879501ba073ca56816d030216941a7877301ca014a005c12702b206ca004c00102b2073c054812700da06cc0034001803a073c05480af00120f9c005808d0ca60e7426d83ad071e000443b8879106243d48cb817502ba022409a83fd0972071443f851b026e046c16187708017002405480af01ae008409383fd097206cc08481770e0e10541ce849b059e128a004c0a9015e035c010801d039e001c1c0806d00e6022404a800b007e45a400440739b92018c6e7406d815e013a010c01d039e02a40578005024e08644d9854d0562001c399802100e6018c120804f86460232010c005042a049c0ac903902b20ac445c804f000a08640758665000e00742a6806d25b208541e681cf015202bc01083a90146195c090880515fd013e00e806d0562475200ec0d100c6007442182b1009d007600e80d100c600143798217009a013e027902a81a3049c068812b0e0e1bcc09c40d1839e02a40578005024e0864068827b011a194c15884db03810086093802106910076093801d052902de19580b682f30014189417782b63a220b8c15b231100be041802e82d31b941184165800a19f20b1c00502f1029605281c282ab00140ec406f87fa01ba0a8c3fd032d052634f82a2813b020c04e414787fa091a0a1c173076104e60938276826f0ff4183411f825a1142080c3fd020104660418474822f110c0c640e58b720392045c1730115039e00280e68213056c3c1410382b64c2207fc17307c5037e04180de81df001432240eb824e1c32074c005179d0386002829c81b70ff413640cf825a045a05ec0050c9502e6002829a816318dc00240af8526001204fc15b09c5027603a88c080e701cc00281270b5a18dc30b829302c61c32039c005024e01cc0fc848907d61c341499168812b001414980c90d022c8c9bb8b42811b0594145407f82163ad2035c75300d501d6320800480e301fc08581e280c3042c117405d8522001201ac0f5010601d2019c0631c6900c68688e47021642ac08980fd078a0d5c761402ba146009e08590c68047020ca73401589c6081c25e93348027018c66d801305320a747e6826703d6085c1058e011c8237d42e985ff065e0adc00a81cd108a20f40d18027006a00cc6ee8dc902e2233c95982d5073d0056030805d1bd205ec6e9401380c6005412b8df504ba3724019824b04b608d40858e35065e0ccc15b81eb042e07fc146819d025607547208e01107617fc464802313f20df472286df002605ba011c063074205fc0818dd30332391200ac23500c6042c71a8e43065e0ccc15b81a703d6085c0ff8df51c8238042ec80150dc217fc41e88d7077605ba00bc2151ce9001600b80310e0e01c400286c7024e03d4248828f0046035c9b8802b241a199c28a839d066602548bf402b824e0014363807101ea12441e69371026a0a3c01180d7005606f413386d9000e14ac0468813258202743298ebd1d823afc7618e8d0b9a17e4328874d0312042204ec52b01ae139c0f28753115a3b0c4188296811b008c002828f000e14ac06b802b037a023496b8e9520861d4c32940959d2a119c81e408d800a001c295828f0046035c8e89371037a159c74b8fd10ee60c74261861e80e31c04018c12706dd00ae2d685b9024e001436381bd01ea0614248934506061844067401b86660e6418d4005806203ac002802b013e543c04e8031002e03ac002802b00e2027c04a807d00360784046882f29aa001a04fcbd30f7e2eda04ed4e1175d0256015950f00e2001400b8031024e006c1bc94e103c216445d7882f01b643cca168075000d006e038802b000a049c00b800317a22ed442690ed003501c600b80310112027c093839d075238d2015c0170062021c015809f058a02f2015c005006205dc018800501d6005c0118095124624944938831232e21a440d802b03c2021c0938003004630dc15c80ff268e036c19c807118ea1d54057407180e216942238006812b00c4043800501d6049c00b8003004600ac00d8c3701820784a2288331072036c8cb891d1faa1c9c04a80071d060fbc2538c268057021c0938003194a488c0f09445106620e406d9197123a3f543938095000e14ac1f786c5026a00aa04ac1bf00ee0ec200dc127072a3eac003801b02f601d6160944e8037049c04a400581d6049c00b80030062008c00283ad10ee21ec43c90f51036465c00d839900e2001c9bb8ba508322d3c04383ef026a060406d80b91fad01c625c814d26ca14644d582fc8037008c00b80eb000a0ccc00d812700620eb443c87fb232e056c086807100ea1d24326809d010e0f6c7078707094a3844a6387811c2902761d6887521e6008c3138127002e000c5a68b4f21c61eec29f869f109e013439383dd03d901d625c9247026a48740ae401b800e1dcc0e882ee800b03ac00b80310046049c5a38b63010e006c199800503d22dd47fd8a7900e21dca00dc01700360e74295800700e20534111401b80462d1c0188087002e006c6978143066a383a00dc39900462d8c0758b89072a2d1c0188087002e01d4003809d1f56160c3a98727124a006c8cb9487270e) (ReplayFast.packedGroup 6 0x4400c80e7042e000400c85e10022039c33280090136188c014852b02b6002c822810b205a006c81283ab2036117c2318e95004e1c9c3d38601252a0a2434c8b17099e15fa013c09f040e12ec2e392411a25006e0f5800b173e23747fa40198c46006400080c70012026c295903d0cf2032433486730cea0eb443c80350ff60fe200cc001018e002404d852b0c460b2c00580190036367c0238053273e009c58b803715f5014e10b80e0808f099c10b80b88037000406380090136188c33a86790ce619a400d83ad019200d6295887710f220c43fd87890f0e1c9c3a682ad12ce1fa405488fb1592175439b4027902a064419a828d15f9006e00080c7013614ac5e383f8803300440858001035e00a2008c0090136004400c801b042e020c05e401b8a56042c822401980020044309860d0c22183c2d68009013614ac0ad810d00321ac401f87a70c72027424584552912549c24f801b050500660ad810d0c1a16dc2d68027006a40b410b8018806b000430685b70b5a031c0da86dd0c72006481f40278002056c086860d0b6e16b4063903d214a06d431c8019870a05e2008c0010012026c29580c70022009c1e883df025600d400c86e11b3e005c81e4019803247ca01ac0012076367400b40278002031c04182bd0012026c295802680230004004809b0a56031c0088083057a00fc863401180021ac43ca85b90012026c295815b018e0f44086819107be1e9c211812b022e004490480170acd004603e8009013614ac245849108aa522403380110236156c0e5815f0cae140441440198c2e0192004c001001212e400580c700322c5c33a8053035e0d141ee87dd0f86013200cc009003200d201bc28d0bad00660008019035d00d600084b9018e0af41ce826f218e006618787dc8013000425c80c70f2a003c0b782bd073a002413782df21460cbc0a383150149003e473800f0095002e01a8019008e001c25c82f1006e002c1fe805300971e5406e84b90ac60ff422a83451336015416181fb009607d2029c001018e0af41ce826f00a6431a02ac34507ba44f402640538002031c15e839d007e09bc8604037870612e41fe80dd025a047c08085b901021f2201ac0c90002031c1c5937310f61ff41f4887521e60164023800707fa0064054800f159609c401a8aba801f04b400740198002031c05480d90002011c00384b902b6002c1c580c7159215bc5088019161221dc0298055113e2d0c06d873d077e113c23580790369002e00080c70cea199401b800b102a014e00087550f6a011c00380c70fba01540ad83fd021a061c05487271592006443c87fb010608fa005c001018e19d41c5800b000200dc0638679019219941c1826b05e20cbc023800700a61cfc39c83fd08560ad488d8111014201bc0a940538152014c00080c7157a14bc576405387160d9c41682a1075a127455d40378002031c33c80c90cca0e2c01b8053024604b4585882d0039014e00080c70cea0e2c005cb09105a002a01bc665102a000401b80c70cf2032433a8665008e001c5a1805300ab046c0978ac905a20062029c767030e036c292824e806f000406386750cca011c003838b102a2d0c1578053159200643238877016a20c42b5811b030e1d1401b8321232900de00080c70cf2032433280370a25014e0008047000e031c25c83fd0cf2032415d812f00f205c2023c05300020e2c063805500ba1d6409f87a10a5639ec180833903160aa40e3891310ea21e411387fb195e011c3c3405d800206aa02ac001027e1d641c580c70f420774000813f0eb214ac1c580c700ba0e9443a887910ca22ac3fd8e7b060203c46578feb0f0e0aa402a862909a501761c583390249014e434887921d1013e1d0811c808f18a42a14037846e069c05c401d81522b2a005c0a91591002600082bd073a09bc81d4005873a000458680c7057a1852000c053006e0024023800700c6000403a82e1000a02bc054806d01ae002c3938e970656013a005c05d015e0074005800105c215b442783430c4e0e340d28bf2809f0004170805d036e011c3b980af003a002c003856d00da035c42794e503a2013a029c053001500de005801d06da011c0038bfb0152025401b8072812b00742b6800b06da0e341d3887721ea2204005800105c22dcc3df8b0a80e7007400082e116d239946124037806e0074005800105c20014585828d0c6900de00e800105c2002c0028e6515964eac146822a803b0074005803700a7011c9bb8006806f00240ac800105c202a45d2401d801600240ac800105c200141b5801d006e20c443b891300a6313c2b7828d0d763072029c00b008e070200ec00b0012011c003815900020b8400e403780160dac0b38009008e001c0ac800105c22fec608402181220752005c0af00a60024023800702b200041708021181a302ca168923106202a4115800b26a50086054803700a600240ac802100e649245c34073806e014c004815900020b840399249194901ce01b8053008e001c139942c806f014c0048047000e056400082e1164a2c8c1ca803680a7014c02e80af17d5014e02e800902b230dc054894316c5013e0048063000201d476387811d85011e023800100ea00240318022808f002400080050126050a010c00902b24f5c1bb84db170d00764688b4280170004170804e8013))) (q (ReplayFast.packedGroup 6 0x22402c801b004a02c475886a51c69009600d8059001e02241ce816702163b143528e48803701640078045016202240b382db0d4a0332007c1af001e001c012801b025a014c2c18753005a009c2ea882f21e650b40f78028805b009400d812d00a6003c003852b00a220543a1837f0066046c039882f106643cc8cb8e83285a021c016802901d202dc9b840338a56060c2748225078a12cc0f8802d07320aac0dd4025801e001c29580590306059c3ce8075128639949a68011105e20cc41c8025004e19944559197123a3f543938033023601ec274802d078a04fc3ac80a1021603c407483cd06ae4f82019c0751066465c7328027128600942958167010e50a407482e7018d003e028815b0972158c0198839123a003c008801b01820e848c58e651faa0094013872706f6061c03b81290766025c0fd827501560992025c8e7009500ce03a85d500e6006c174802680630f740188798805701840194019836a0af401580630031031606280ee819f08bc71f40cd873a02c4064c0c91d8a042c75840c980c6011475d407f9816006c33c805500fd031e016807916e901fe03f8ecc80bf1f0c24840518f2e1e5400840318f86017a009c0df02320a14028400580620012000c0010025005e0008016818b000418c40c380020d8a060c00102a102fe0008130817b000412f40bb80020502058c00102dd02b600080ac815f04cc002408981120012052c00101ed028e000841c81431b14002402f800200ba04fc00102d102760fe8004813751dc002409580024e2a043d48700090206a2b800480fb000494a4079a4e6001203ac1e1000901ce0b5800480df4d1c002406da71e0012033c0010511019600083aa80bb02fc00240598182001202bc0f900090156250800480a70004651405180021b5a023c0010d3100fe0438004807703ec002403781fa001201ac00111fd00b60008c728053000461a4027800214c2012c0011811007e0008b84803b00045d1401b80023282008c0010fb9003601c8fe4801300ec1ab40058002001404d800d0216018c00880c70a5600240b783d101ee01aa004c001003a006c00880050136160c0068063020e1e3c00480c701522afc0b0856f003e248c492883121ea465c77482e515fe2c8c3ca8563089e14ac40684f70e86443ca44401f800200741e680050136003408580110012031c88e8af101ea52cc248401d8002001404d80110012031c00e8923115a44745789371026a14ac0f2401d800200240548abf0ade058400d8011000a026c2c1800d00c6041c4a4878f018e20c444f90f51dd20b9457f8b230f2a158c22784550a56203425a88150e86199404f9489077e0f14094847305ae009406280bb00a20f843f792131de5006e00d83cd003a12cc0008011000a026c2c18009018e4dc4578911d0ea614ac408401d8002006c2af8011000a003408587b50012031c08a817b287e02a455f856f003a20c487a8ee90df20b9457f8b23102a445c331401d800a05ec006810b0022026c689869f124622da00dc55d001a042c3a0800d0216018c25e801b0846003408584b6803712ec00d84b3000210e4002809b001a042c031810700221ed400487dd0a5602a40f88b0d07321694932872d003e1e9c00a84e90186086c89b401b801a042c0318113097a0f1425b4005897200040068063018e00140b7801a800b0074002801100120f744b4804d0e920534586869f01a90076000800d0216018c08380c71336146c28c816f007e235407b8483073a47ca002c001124a1fec434892321ea20c4006806300221ed400480c7026a02a40a6817b157e1be458682e507262c8c002875505fe00bc14f842a8037000400d400d800200340d9849507fa12e406381af00370af4137839d00550036004800d01522afa006c0090136006c57f856f001a06bc09a83810361006e000801100121d4c06388b916460b9448b87fb035e11ea008c009164a004400481e715e20004004812d018e033c55f833112da2b7a008c00100122c8c06380a9157e0b9448d883712321ff448b87fb1222219433a8e650bee1be4a0f8aff02360dec57883d300f2026c05c82e7034e04f4586400b80020a62004c0010016031c004818307fa0af404d82cb002200745a18b17073602b400d401d800200240c180c70cea4f3487b83d28037018c000816f003301148594011800200241fe809b018e060c15e8521075a094443d887900361ff43fd80c907a61e241c185448013000400580c70012026c2958019002241148638da5002e0af4312862f26ee392400e88b9066a07fc105900d1fca015c013925e803b000406383ad10ee43d49e6800b003a2d0a008c00901360064295800b002204b400ec029003a1c9c000800b018e0eb443b883121ea4f3436780a9159215bc2b58ee9023601ec584402980022644070829904ce1a6400081eb018e40f486081ff042a082c15e900b1c863f8402b81c9004f00b47ad401d8152000400e80c7159219d42b6805d0c020e343178abb051a2ada00ec0010016031c2b783ad12e6542c43b883121ea15ac9e686cf02362b5c2bf8b0880230004004809b0fba006c0648011070620541358727019a2c2c054820915950046000800901361f7400d80c90022002c3d4834704964ddc58c83990209006e00080c706d201645fd801c8033) (q (ReplayFast.packedGroup 6 0x4d04085800f01320cf40c1815b077a3d8422a81eb0e7a123c25d86d50772002c0d4823501c600e410a901a801f0f14210946d0779000e0028001067a001c295800d025a00240c1815b010603d40bd800b046a000c03e80bd097a0b5c1e2800f077208b45398067002a13a40ea8163009207ac10b805b0072406a007c5e90bc213a401e81d480070014000800901ea002c07980830306149400783c30022000c05c4011822e044c02185e325a213a2007c15b0d5e084c1dc84870e36397a001c0ed0106060c3cb815b09123d3431586af097a16d41e18020800300340048005010600044d5834507ba05ec02f40018012020c002800d0306000c003852b00020cbc8168055003e009c1028034800304b40c1800f0002028c02380d700163afc07a80571df500060078183074208d41bd941f000202e40f581a71f4a00e480d83c511a605ec6b5810f1dde034c9e580ae8003020c0c183331212020c0c18000801f020c0c183a107460ccc0168001878a085400088d302f635ac0698030801b06bc004c005001a02241ce8009074202b406593d900d2475419393c2801b02241ce815b07fa1cec004c0b1005100160ad8005073a02240588009000e0ff439d80611c69002600180a90012007c002800c801302a40088005815200cc001804b000e14ac00287950306020c007800926ee08d432980d70089003e001800f000d0026001852b075a4ddc43a887b10f222ac3fe87fb00aa20841fc8009002e00a401f8b4f042e07fc105812b200602141e68261027e11a2002c0070f2a060c00f8b8900aa1d4c2c181af01060afc002839900260e0c00c86651ea22d8c07a9117045204ea00cc26b24c23b748f9401381ae0234758401180060034007d377003900360da8089073a006401492d5001309341d140038082000c0158013000e14ac007816700b2003421f842d00110036008802b0306016411a80030026001c295800f02ce0034085801b0a9a002600480448037003c0088013000e14ac015800300b2060c0b38235001a042c1c181f50036045c0128023032a00e40f587c7012900960b3800f0022004c003852b0056000c11a818300b2003408b8023029201540648085214e1f1c10885dc8047060c0fa83df068d006e83781d320ca045c37083df068e41c2006c0dd021a3b148638433004618bc00681d2800700ec012802b0306004c0038167003600bc9118003005600443ca80dd001e020c05a852b025607541e6804d006e015c20f8dd30dbe1224722404d8a56026c03584a50ede1c7c7a6402f802201041c1803b000600ac00980070a56003c0b3805500de00a40648835007e228c017804f02160132027c383046a53b401186651fca00e4237404d825607541ef833b04ba09aa020c02b0026001c295800f02ce0164020404580aa0322020c0d7030601540418eb080770dac00d802b0026001c295800f02ce020c02c8055000a00ec06b80c88077004c003852b001e0154014803f06d60dc400d8003002200ec62f8bd306560aac0d3865b03ae087201dc013000e14ac00780550056020c19b87531f56248c41880730236060c0388157062a0afa00dc011002600ac09680070a56013c02c816701ae060c76240038056004c003852b0022000c1b9812d02ce10ec02780d700b23b12002c7730b0a42ac03190be8007006c00980070a56003c00180550051000e01580830022003c00184290c220194002817b00aa0c2c48480c4800b004401f802b0026001c295800f018a083c002823500aa419401c80848063026c01d80371cc500160b380d700b2398c01d8eb08007001401580830026001c295800f02ce016402a802f022605947588003092100be0c1802a800b004c003802f0ea600ac31c80830026001c29580110f2a059c0c1800502260cfc3b98407078a137c1cc8455077a064c0c0402f8056020c00980070a56003c0b381830226488c1e2805506ae3ac2015c013000e14ac00781b5011200a4009800f000e14ac94b80188027003c009839d0032004c06180bb0099008e06b82630245004e0b9801102ce00ac01180ff018a086410b820f02a600bc00993710015004e0b9804f0372004a011c0230056266c9b880df01da130404880b8804705cc011402f81ae097440a8200805705cc0b3802b005e008c0bd817d028a00c40488093016609f400540319ec20104045402f8022020c0b980dd02f605f40a5810d005600c41c1808f253a00bc1068219012a0f5405f402f802203740b98083021a00ac0bd8031011e4a740be802f02aa02fa017c1730056020c008817b00620644146802e8063038410c8217013900ae008816701ae097412c826b29de1e540a6817d23861d0c41f40298056033a008c01b005200cc0084029802200a40228173283e020c1ee809f02f600c411e4045808a0044014800f000e14ac0288167057201540c1808304923ac2028c0070a5601141d08011005208d400781670306507c04182b900aa3ac44a994ef04b2095405c808503d600e483283c50786029c17a814f020a0eda016c9092059004600781b5073a022400c80bb014a00b49e18010808b01e40074033802206ba016d297019d00a60078079001e00a4605804702ce035c02e806d00fd00a69eb8025875a21dc418806e801f003c00dd3fd0101003e0b3800f073a) (ReplayFast.packedGroup 2 0x54800502b600240c1800d00020cf4003852b00064d04085800b001e07541e183c5076e0ef422a82b30e361d8c392400f8012000c0028001001a042c04c800f042e080c32f400f81c2507c05c400b8216060c00581030126344c36a80b88017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41188 : (runProg 6 (evenMask 217) (s41188,get4 s41188 0) p41188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h38 h60 h64 h72 h76 h79 h80 h88 h96 h102 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,Z7597,(R u1 Z3 1)⟩,⟨(R u88 Z1021 88),Z4407,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1828,Z5449,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6811,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z149 12),Z3620,(R Z7767 u64 64),(R u12 Z149 12)⟩,⟨(R u88 Z1180 88),Z4675,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2013 103),Z5698,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u38 Z2754 38),Z6953,(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R Z375 u16 16),Z3858,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1384 u28 28),(R Z4828 u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2212,Z6084,Z2212,Z2212⟩,⟨(R u88 Z2881 88),Z7165,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4139,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1534 93),(R Z5142 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6572,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u60 Z3066 60),(R Z7376 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3403,(R (R Z7696 u28 28) u64 64),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),Z4462,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z5511,Z1848,Z1848⟩,⟨Z2626,Z6842,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3674,(R Z7796 u64 64),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z4706,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u38 Z2046 38),(R Z5748 u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2791,Z6993,Z2791,Z2791⟩⟩,⟨⟨(R u12 Z471 12),Z3881,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1408,(R (R Z4855 u72 72) u96 96),Z1408,Z1408⟩,⟨Z2242,Z6216,Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R Z7238 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z906,Z4174,Z906,Z906⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5188,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R Z2482 u111 111),Z6644,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R Z3180 u64 64),(R Z7513 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R Z7715 u28 28),(R u65 Z65 65)⟩,⟨(R Z1118 u24 24),(R Z4514 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1864,Z5550,Z1864,Z1864⟩,⟨Z2673,Z6863,Z2673,Z2673⟩⟩,⟨⟨(R u38 Z262 38),Z3761,Z7818,(R u38 Z262 38)⟩,⟨(R Z1328 u28 28),(R Z4758 u72 72),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2122 109),Z5868,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,Z7018,Z2820,Z2820⟩⟩,⟨⟨(R Z538 u15 15),(R Z3999 u72 72),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1473 29),(R Z4900 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),(R Z6408 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,(R Z7277 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z936,Z4306,Z936,Z936⟩,⟨(R Z1736 u42 42),Z5353,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2516 113),(R Z6708 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3237,(R Z7530 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,Z7735,(R u1 Z102 1)⟩,⟨Z1139,(R Z4548 u96 96),Z1139,Z1139⟩,⟨(R u38 Z1936 38),Z5612,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2726 113),(R Z6890 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3818,Z7846,(R Z321 u15 15)⟩,⟨Z1352,(R Z4803 u72 72),Z1352,Z1352⟩,⟨(R u106 Z2182 106),Z6016,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2852,Z7088,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4032 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5101,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),(R Z6516 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3037,(R Z7319 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z983,Z4355,Z983,Z983⟩,⟨(R u103 Z1798 103),Z5407,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),(R Z6763 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3314 u96 96),Z7547,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7612,(R u65 Z19 65)⟩,⟨Z1025,Z4422,Z1025,Z1025⟩,⟨Z1832,(R Z5460 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R Z6829 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3641,Z7773,(R u12 Z159 12)⟩,⟨Z1193,Z4687,Z1193,Z1193⟩,⟨(R u103 Z2022 103),(R Z5711 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2769,(R Z6958 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z408 1),Z3863,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,(R Z4836 u72 72),Z1390,Z1390⟩,⟨Z2223,(R Z6128 u28 28),Z2223,Z2223⟩,⟨(R u88 Z2885 88),(R Z7187 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4147 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,(R Z5147 u96 96),Z1553,Z1553⟩,⟨(R Z2457 u16 16),Z6588,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7397 u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3433,(R Z7703 u28 28),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R Z4470 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,Z5526,Z1852,Z1852⟩,⟨(R u60 Z2639 60),Z6849,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3703,Z7800,(R u65 Z226 65)⟩,⟨(R u29 Z1267 29),Z4715,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2061 103),Z5779,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2802,Z7001,Z2802,Z2802⟩⟩,⟨⟨(R u106 Z495 106),Z3885,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1412,(R Z4863 u72 72),Z1412,Z1412⟩,⟨(R u12 Z2251 12),(R Z6292 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z2947 60),(R (R Z7247 u28 28) u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z922,Z4184,Z922,Z922⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5317,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2494 49),Z6660,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3199,(R Z7517 u28 28),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3503,(R Z7720 u28 28),(R u65 Z69 65)⟩,⟨(R u88 Z1124 88),(R Z4531 u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1868,Z5577,Z1868,Z1868⟩,⟨(R Z2678 u124 124),(R Z6868 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u38 Z267 38),Z3765,Z7825,(R u38 Z267 38)⟩,⟨Z1335,(R Z4766 u72 72),Z1335,Z1335⟩,⟨(R u106 Z2166 106),Z5960,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2827 103),(R Z7026 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4005 u72 72) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1477 29),Z5078,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),Z6424,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,(R Z7289 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z957,Z4319,Z957,Z957⟩,⟨(R u106 Z1758 106),(R Z5363 u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2521 113),Z6724,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3258 u111 111),Z7534,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,Z7743,(R u65 Z116 65)⟩,⟨Z1161,(R Z4552 u96 96),Z1161,Z1161⟩,⟨(R u38 Z1943 38),Z5646,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2737 38),Z6908,(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3824,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1356,(R Z4811 u72 72),Z1356,Z1356⟩,⟨(R u106 Z2186 106),(R Z6028 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2867,Z7093,Z2867,Z2867⟩⟩,⟨⟨(R Z692 u16 16),(R Z4042 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1502 29),Z5114,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),(R Z6528 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3043,(R Z7346 u28 28),Z3043,Z3043⟩⟩,⟨⟨Z988,Z4367,Z988,Z988⟩,⟨(R u103 Z1809 103),Z5417,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z6772,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3318,(R Z7556 u64 64),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R Z7622 u64 64),(R u65 Z23 65)⟩,⟨Z1029,(R Z4428 u96 96),Z1029,Z1029⟩,⟨Z1836,Z5472,Z1836,Z1836⟩,⟨(R u113 Z2604 113),(R Z6833 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z177,Z3647,Z7777,Z177⟩,⟨(R u88 Z1234 88),Z4693,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5716 u96 96),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2778,(R Z6982 u28 28),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z4843 u72 72),Z1394,Z1394⟩,⟨Z2230,(R Z6168 u64 64),Z2230,Z2230⟩,⟨(R u49 Z2895 49),Z7206,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4152,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z5155,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6604,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7493,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R Z7707 u28 28),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z4494,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,(R Z5536 u96 96),Z1856,Z1856⟩,⟨(R u60 Z2648 60),Z6854,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,Z7805,(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),Z4730,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5785,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R Z2810 u39 39),Z7009,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u106 Z505 106),(R Z3980 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z4889 u72 72),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6368,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z2959 60),Z7257,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z926,(R Z4270 u96 96),Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5330,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z6676,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3208,(R (R Z7521 u28 28) u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3512,(R (R Z7726 u28 28) u64 64),Z88⟩,⟨Z1131,(R Z4535 u96 96),Z1131,Z1131⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z5587 u96 96),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u49 Z2682 49),(R Z6873 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3773,(R Z7832 u64 64),(R Z294 u72 72)⟩,⟨Z1343,(R Z4789 u72 72),Z1343,Z1343⟩,⟨(R u106 Z2173 106),Z5980,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2831,(R Z7033 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z567 12),(R Z4011 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1485 93),Z5089,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6440,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3004 60),Z7310,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z962,(R Z4327 u96 96),Z962,Z962⟩,⟨Z1774,(R Z5371 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2525 49),(R Z6737 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3263 u111 111),Z7539,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,Z7749,(R u65 Z126 65)⟩,⟨(R Z1170 u24 24),Z4575,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u38 Z1948 38),(R Z5658 u96 96),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2745,Z6918,Z2745,Z2745⟩⟩,⟨⟨(R u79 Z343 79),Z3828,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1360,(R (R Z4815 u72 72) u96 96),Z1360,Z1360⟩,⟨Z2197,Z6052,Z2197,Z2197⟩,⟨Z2872,(R (R Z7127 u28 28) u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z708 80),(R Z4047 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),Z5123,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z6540,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3047 u124 124),(R Z7361 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z999,(R Z4380 u96 96),Z999,Z999⟩,⟨Z1820,Z5426,Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R Z6795 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3323,(R Z7565 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,(R Z7689 u28 28),(R u65 Z27 65)⟩,⟨(R u88 Z1034 88),Z4450,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1844,Z5501,Z1844,Z1844⟩,⟨(R u113 Z2614 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3656,(R Z7786 u64 64),(R Z190 u72 72)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),Z4702,(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u38 Z2042 38),(R Z5742 u96 96),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2784 u102 102),(R Z6987 u28 28),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R Z455 u77 77),Z3877,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1402,(R Z4848 u72 72),Z1402,Z1402⟩,⟨(R Z2237 u111 111),Z6196,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u113 Z2921 113),Z7211,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z900,Z4168,Z900,Z900⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5181,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2478,Z6624,Z2478,Z2478⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7498,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R (R Z7711 u28 28) u64 64),(R u1 Z45 1)⟩,⟨Z1102,Z4506,Z1102,Z1102⟩,⟨Z1860,(R Z5541 u96 96),Z1860,Z1860⟩,⟨Z2664,Z6858,Z2664,Z2664⟩⟩,⟨⟨(R u38 Z251 38),Z3756,Z7810,(R u38 Z251 38)⟩,⟨Z1315,(R Z4753 u72 72),Z1315,Z1315⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5856,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2816 103),Z7014,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z516 12),(R Z3994 u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1469 29),(R Z4894 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2273,Z6388,Z2273,Z2273⟩,⟨(R u106 Z2978 106),Z7266,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z931,Z4292,Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5341 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z6692,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3232 u64 64),Z7525,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,(R (R Z7731 u28 28) u64 64),(R u1 Z92 1)⟩,⟨(R u88 Z1135 88),(R Z4540 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u38 Z1927 38),(R Z5603 u96 96),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2713 113),(R Z6880 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3799,(R Z7836 u64 64),(R (R Z299 u72 72) u102 102)⟩,⟨Z1347,(R Z4798 u72 72),Z1347,Z1347⟩,⟨(R u106 Z2177 106),Z6000,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2840,(R Z7084 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4027 u72 72),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),Z5096,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R Z6500 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3009 60),Z7315,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z971,Z4350,Z971,Z971⟩,⟨Z1789,Z5378,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6755,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3304,Z7543,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,Z7756,(R u65 Z130 65)⟩,⟨(R u88 Z1175 88),Z4584,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2006 103),Z5667,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u38 Z2750 38),Z6949,(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z357,Z3833,Z357,Z357⟩,⟨Z1380,(R Z4822 u72 72),Z1380,Z1380⟩,⟨Z2207,Z6064,Z2207,Z2207⟩,⟨(R u88 Z2876 88),(R Z7151 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z722 u77 77),Z4132,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1510 29),Z5132,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6556,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3051,Z7370,Z3051,Z3051⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4401,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1824,Z5438,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6801,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3331,(R Z7583 u28 28),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3341,Z7605,(R u1 Z4 1)⟩,⟨(R u88 Z1022 88),Z4414,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1829,(R Z5454 u96 96),Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6812,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z152 12),Z3632,Z7769,(R u12 Z152 12)⟩,⟨(R u88 Z1181 88),Z4679,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2015 103),Z5700,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2756,Z6955,Z2756,Z2756⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3859,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1385 u28 28),(R Z4832 u72 72),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2213,(R Z6100 u64 64),Z2213,Z2213⟩,⟨(R u88 Z2882 88),(R Z7169 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4142,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u93 Z1535 93),(R Z5143 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z6576,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7382 u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R Z7697 u28 28),(R u65 Z32 65)⟩,⟨(R u29 Z1050 29),Z4463,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1849,Z5516,Z1849,Z1849⟩,⟨Z2628,Z6843,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z3675,Z7797,(R u1 Z206 1)⟩,⟨(R u29 Z1260 29),Z4707,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2048,(R Z5749 u96 96),Z2048,Z2048⟩,⟨Z2792,Z6994,Z2792,Z2792⟩⟩,⟨⟨(R Z484 u42 42),Z3882,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1409,(R (R Z4857 u72 72) u96 96),Z1409,Z1409⟩,⟨(R u60 Z2248 60),(R Z6232 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u113 Z2939 113),(R Z7240 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z907,Z4175,Z907,Z907⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5189,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2490 49),Z6648,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3181 u64 64),(R Z7514 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R Z7716 u28 28),(R u65 Z66 65)⟩,⟨(R Z1119 u24 24),(R Z4515 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1865,Z5572,Z1865,Z1865⟩,⟨(R Z2675 u124 124),Z6864,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u38 Z263 38),Z3762,Z7820,(R u38 Z263 38)⟩,⟨(R Z1329 u28 28),(R Z4762 u72 72),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2128 109),Z5874,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2821 103),Z7020,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4000 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1474 29),(R Z4903 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z6412,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u106 Z2991 106),Z7278,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z941,Z4310,Z941,Z941⟩,⟨(R u106 Z1752 106),Z5357,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2517 113),(R Z6712 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3242,Z7531,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R Z7740 u64 64),(R u1 Z103 1)⟩,⟨Z1140,(R Z4549 u96 96),Z1140,Z1140⟩,⟨(R u38 Z1937 38),Z5638,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2731,Z6894,Z2731,Z2731⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3820,(R Z7848 u64 64),(R (R Z322 u15 15) u39 39)⟩,⟨Z1353,(R Z4807 u72 72),Z1353,Z1353⟩,⟨(R u106 Z2183 106),Z6020,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7089,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4035 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5104 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z6520 u28 28),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3038,(R Z7321 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z984,Z4356,Z984,Z984⟩,⟨Z1799,Z5408,Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R Z6768 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7548,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z7613,(R u65 Z20 65)⟩,⟨(R u88 Z1026 88),Z4423,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1833,(R Z5462 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R Z6830 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z160,Z3642,Z7774,Z160⟩,⟨Z1200,Z4690,Z1200,Z1200⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z5712 u96 96),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2771,(R Z6960 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z414 1),Z3864,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1391,(R Z4837 u72 72),Z1391,Z1391⟩,⟨Z2224,Z6132,Z2224,Z2224⟩,⟨(R u88 Z2886 88),Z7202,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4148 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),Z5151,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6592,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3105,(R Z7490 u28 28),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R (R Z7704 u28 28) u64 64),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R Z4471 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z5527,Z1853,Z1853⟩,⟨(R u60 Z2643 60),Z6850,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,Z7801,(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z4718,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2062 103),Z5781,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2805,Z7002,Z2805,Z2805⟩⟩,⟨⟨Z502,Z3886,Z502,Z502⟩,⟨Z1441,(R Z4864 u72 72),Z1441,Z1441⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6352,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z2950 60),Z7251,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z923,Z4186,Z923,Z923⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5322,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),Z6664,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3202,(R Z7518 u28 28),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R Z7721 u28 28),(R u65 Z70 65)⟩,⟨(R u88 Z1125 88),(R Z4532 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1869,Z5579,Z1869,Z1869⟩,⟨(R Z2679 u124 124),Z6869,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z268,Z3767,(R Z7826 u64 64),Z268⟩,⟨Z1336,(R Z4767 u72 72),Z1336,Z1336⟩,⟨(R u106 Z2170 106),Z5964,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2828,Z7029,Z2828,Z2828⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4006 u72 72) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1478 29),Z5082,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2303 45),Z6428,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3000 60),(R Z7291 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z958,Z4322,Z958,Z958⟩,⟨(R Z1761 u102 102),(R Z5367 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2522,Z6725,Z2522,Z2522⟩,⟨Z3259,Z7536,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,Z7745,(R u65 Z117 65)⟩,⟨Z1165,Z4568,Z1165,Z1165⟩,⟨(R u38 Z1945 38),Z5652,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u38 Z2742 38),Z6909,(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3825,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1357,(R Z4812 u72 72),Z1357,Z1357⟩,⟨(R u106 Z2187 106),Z6035,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2868,(R Z7094 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z693 u16 16),(R Z4043 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1503 29),Z5117,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),(R (R Z6529 u28 28) u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3044,(R Z7347 u28 28),Z3044,Z3044⟩⟩,⟨⟨Z989,Z4370,Z989,Z989⟩,⟨Z1815,(R Z5420 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2554 113),Z6773,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3319,Z7559,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,Z7625,(R u65 Z24 65)⟩,⟨Z1030,Z4446,Z1030,Z1030⟩,⟨Z1837,Z5494,Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z6834 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z183,Z3649,Z7780,Z183⟩,⟨(R u88 Z1240 88),Z4694,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5738 u96 96),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2781 u102 102),(R Z6984 u28 28),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z4844 u72 72),Z1395,Z1395⟩,⟨Z2231,Z6180,Z2231,Z2231⟩,⟨(R u49 Z2902 49),Z7207,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4165,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5156,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2474 80),Z6608,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7494,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R Z7708 u28 28),(R u1 Z41 1)⟩,⟨Z1091,Z4495,Z1091,Z1091⟩,⟨Z1857,(R Z5537 u96 96),Z1857,Z1857⟩,⟨Z2651,(R Z6855 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R Z244 u77 77),Z3733,(R Z7807 u64 64),(R Z244 u77 77)⟩,⟨(R u93 Z1293 93),Z4731,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨(R Z2812 u39 39),Z7010,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z506 u76 76),(R Z3986 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z4890 u72 72),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6372,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z2961 60),Z7259,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z927,(R Z4272 u96 96),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5335,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z6680,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3209,Z7522,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3527,(R Z7728 u28 28),(R u1 Z89 1)⟩,⟨(R u88 Z1132 88),(R Z4536 u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5593,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2694 49),Z6875,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3774,Z7833,(R (R Z295 u72 72) u102 102)⟩,⟨Z1344,(R Z4793 u72 72),Z1344,Z1344⟩,⟨(R u106 Z2174 106),(R Z5988 u28 28),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u103 Z2832 103),Z7039,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4012 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1486 93),Z5090,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2308 45),Z6444,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u60 Z3005 60),Z7311,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z967,(R Z4328 u96 96),Z967,Z967⟩,⟨(R Z1786 u39 39),(R Z5372 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2526 49),Z6741,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3292,Z7540,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7751,(R u65 Z127 65)⟩,⟨(R Z1171 u24 24),Z4576,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u38 Z1949 38),(R Z5659 u96 96),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u38 Z2746 38),(R Z6921 u28 28),(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3829,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1374,(R Z4816 u72 72),Z1374,Z1374⟩,⟨Z2198,(R Z6057 u28 28),Z2198,Z2198⟩,⟨(R u88 Z2873 88),Z7138,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4048 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1507 29),Z5126,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6544,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3048 u124 124),Z7362,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z1005,Z4384,Z1005,Z1005⟩,⟨Z1821,Z5430,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6798,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,(R Z7580 u28 28),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,(R Z7690 u28 28),(R u65 Z28 65)⟩,⟨Z1035,Z4451,Z1035,Z1035⟩,⟨Z1845,Z5502,Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z6839,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3658,Z7789,(R Z191 u76 76)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u96 96),Z4703,(R (R u88 (R Z1252 u72 72) 88) u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96)⟩,⟨(R u38 Z2043 38),(R Z5743 u96 96),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z2785 u102 102),(R Z6989 u28 28),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨Z1403,(R (R Z4849 u72 72) u96 96),Z1403,Z1403⟩,⟨(R Z2238 u111 111),Z6200,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u113 Z2927 113),Z7213,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z901,Z4170,Z901,Z901⟩,⟨(R u93 Z1592 93),Z5182,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2479 80),(R Z6628 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7499,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R Z7712 u28 28),(R u65 Z62 65)⟩,⟨Z1114,Z4507,Z1114,Z1114⟩,⟨Z1861,Z5546,Z1861,Z1861⟩,⟨Z2666,Z6860,Z2666,Z2666⟩⟩,⟨⟨(R u38 Z256 38),Z3758,(R Z7811 u64 64),(R u38 Z256 38)⟩,⟨Z1316,(R Z4754 u72 72),Z1316,Z1316⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5859,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2817,(R Z7015 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z520 12),(R Z3995 u72 72),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1470 29),(R Z4896 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2279 106),Z6392,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2979,Z7267,Z2979,Z2979⟩⟩,⟨⟨Z932,Z4294,Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5342,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z6696,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3233 u64 64),Z7527,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3533,(R (R Z7732 u28 28) u64 64),(R u1 Z99 1)⟩,⟨(R u88 Z1136 88),(R Z4545 u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u38 Z1928 38),(R Z5604 u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2714 113),(R Z6882 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3800,(R Z7841 u64 64),Z300⟩,⟨Z1348,(R Z4800 u72 72),Z1348,Z1348⟩,⟨(R u106 Z2178 106),Z6004,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2841,Z7085,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4028 u72 72),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1492 93),Z5097,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R Z6504 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,Z7316,Z3012,Z3012⟩⟩,⟨⟨Z979,Z4351,Z979,Z979⟩,⟨(R Z1791 u39 39),Z5380,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),Z6756,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3311 u124 124),Z7544,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3617,(R Z7758 u64 64),Z139⟩,⟨(R u88 Z1177 88),Z4587,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2007 103),Z5670,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u38 Z2751 38),Z6950,(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨Z360,Z3842,Z360,Z360⟩,⟨(R Z1381 u28 28),(R Z4824 u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨Z2877,Z7153,Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4134,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1531 93),Z5134,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6560,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u60 Z3054 60),Z7371,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u88 Z1016 88),Z4402,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1825,Z5441,Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R Z6805 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3333,(R Z7584 u28 28),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3351,Z7607,(R u1 Z11 1)⟩,⟨Z1023,Z4418,Z1023,Z1023⟩,⟨Z1830,(R Z5458 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6813,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z155 12),Z3633,Z7770,(R u12 Z155 12)⟩,⟨(R u88 Z1184 88),Z4680,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 Z2016 103),Z5701,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2762,Z6956,Z2762,Z2762⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3860,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1388,(R Z4833 u72 72),Z1388,Z1388⟩,⟨Z2214,Z6116,Z2214,Z2214⟩,⟨Z2883,(R Z7177 u28 28),Z2883,Z2883⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4143,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1536 93),(R Z5144 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z6580,Z2435,Z2435⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7387 u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3427,(R Z7698 u28 28),(R u65 Z34 65)⟩,⟨(R u29 Z1051 29),Z4466,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1850,Z5520,Z1850,Z1850⟩,⟨(R u60 Z2633 60),(R Z6847 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z218,Z3677,Z7798,Z218⟩,⟨(R u29 Z1261 29),Z4708,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2049,(R Z5752 u96 96),Z2049,Z2049⟩,⟨Z2794,Z6995,Z2794,Z2794⟩⟩,⟨⟨Z491,Z3883,Z491,Z491⟩,⟨Z1410,(R (R Z4858 u72 72) u96 96),Z1410,Z1410⟩,⟨(R u12 Z2249 12),(R Z6252 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2942,(R Z7241 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z908,Z4182,Z908,Z908⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5192,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2491 49),(R Z6652 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3182 u64 64),(R Z7515 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R (R Z7717 u28 28) u64 64),(R u65 Z67 65)⟩,⟨(R Z1121 u24 24),(R Z4516 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1866,Z5573,Z1866,Z1866⟩,⟨(R Z2676 u124 124),Z6865,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u38 Z265 38),Z3763,Z7821,(R u38 Z265 38)⟩,⟨(R Z1330 u28 28),(R Z4763 u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2164 106),Z5938,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2822,(R Z7021 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u79 Z551 79),(R Z4002 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1475 29),Z5073,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2300 45),Z6416,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2992 106),(R Z7282 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z953,Z4312,Z953,Z953⟩,⟨(R u106 Z1753 106),Z5358,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2518 113),(R Z6720 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3244,Z7532,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7741,(R u1 Z104 1)⟩,⟨Z1146,(R Z4550 u96 96),Z1146,Z1146⟩,⟨(R u38 Z1938 38),Z5643,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2734,Z6903,Z2734,Z2734⟩⟩,⟨⟨(R Z323 u39 39),Z3821,(R Z7851 u64 64),(R Z323 u39 39)⟩,⟨Z1354,(R Z4808 u72 72),Z1354,Z1354⟩,⟨(R u106 Z2184 106),Z6024,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7090,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4036 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1500,Z5105,Z1500,Z1500⟩,⟨Z2329,(R Z6524 u28 28),Z2329,Z2329⟩,⟨Z3041,(R Z7344 u28 28),Z3041,Z3041⟩⟩,⟨⟨Z985,Z4362,Z985,Z985⟩,⟨Z1800,Z5410,Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z6770,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7551 u64 64),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3361,(R Z7617 u64 64),(R u65 Z21 65)⟩,⟨(R u88 Z1027 88),(R Z4426 u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1834,(R Z5463 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R Z6831 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3644,(R Z7775 u64 64),(R u12 Z161 12)⟩,⟨(R u88 Z1228 88),Z4691,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5713 u96 96),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2773,Z6964,Z2773,Z2773⟩⟩,⟨⟨Z429,Z3866,Z429,Z429⟩,⟨Z1392,(R (R Z4838 u72 72) u96 96),Z1392,Z1392⟩,⟨Z2225,Z6148,Z2225,Z2225⟩,⟨Z2887,(R Z7204 u28 28),Z2887,Z2887⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4150,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5152,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6596,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7491,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,(R Z7705 u28 28),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z4472 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z5531,Z1854,Z1854⟩,⟨(R u60 Z2645 60),Z6851,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,(R Z7802 u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z4719,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2064 103),Z5782,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2808 u39 39),Z7003,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u106 Z503 106),(R Z3978 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z4866 u72 72),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u60 Z2259 60),(R Z6360 u28 28),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2953,Z7253,Z2953,Z2953⟩⟩,⟨⟨Z924,Z4187,Z924,Z924⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5328,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3205,(R Z7519 u28 28),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R (R Z7722 u28 28) u64 64),(R u65 Z71 65)⟩,⟨Z1127,(R Z4533 u96 96),Z1127,Z1127⟩,⟨Z1870,Z5580,Z1870,Z1870⟩,⟨(R Z2680 u124 124),Z6871,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z281,Z3769,(R Z7829 u64 64),Z281⟩,⟨Z1337,(R Z4784 u72 72),Z1337,Z1337⟩,⟨(R u106 Z2171 106),Z5968,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u103 Z2829 103),(R Z7030 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4007 u72 72) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1483 29),Z5086,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2304 45),Z6432,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3002 60),Z7307,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z959,Z4323,Z959,Z959⟩,⟨Z1765,(R Z5368 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z6729,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3260 u111 111),Z7537,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R Z7747 u64 64),(R u65 Z118 65)⟩,⟨Z1167,Z4571,Z1167,Z1167⟩,⟨(R u38 Z1946 38),(R Z5653 u96 96),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2743,Z6910,Z2743,Z2743⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3826,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1358,(R Z4813 u72 72),Z1358,Z1358⟩,⟨(R u106 Z2188 106),Z6036,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u88 Z2870 88),(R Z7120 u28 28),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4044 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1504 29),Z5121,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z6532 u28 28) u64 64),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3045,(R Z7351 u28 28),Z3045,Z3045⟩⟩,⟨⟨Z992,Z4374,Z992,Z992⟩,⟨Z1818,Z5421,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z6777,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3320,(R Z7560 u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R Z7626 u64 64),(R u65 Z25 65)⟩,⟨(R u88 Z1032 88),Z4447,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1838,Z5498,Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R Z6836 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3651,(R Z7781 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),Z4695,(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨Z2030,(R Z5739 u96 96),Z2030,Z2030⟩,⟨Z2782,(R Z6985 u28 28),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R Z4845 u72 72),Z1396,Z1396⟩,⟨Z2235,Z6184,Z2235,Z2235⟩,⟨(R u49 Z2908 49),Z7209,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z883,Z4166,Z883,Z883⟩,⟨(R u29 Z1568 29),Z5178,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2476 80),Z6612,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7495,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,(R Z7709 u28 28),(R u1 Z43 1)⟩,⟨Z1095,Z4498,Z1095,Z1095⟩,⟨Z1858,(R Z5538 u96 96),Z1858,Z1858⟩,⟨Z2660,Z6856,Z2660,Z2660⟩⟩,⟨⟨Z247,Z3735,Z7808,Z247⟩,⟨Z1304,Z4732,Z1304,Z1304⟩,⟨(R u45 Z2096 45),Z5853,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2813 u39 39),Z7011,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z512,(R Z3990 u72 72),Z512,Z512⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R Z4892 u72 72),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u106 Z2269 106),Z6380,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2964,(R Z7264 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z929,Z4274,Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5338,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z6684,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3211,Z7523,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,(R (R Z7729 u28 28) u64 64),(R u1 Z90 1)⟩,⟨(R u88 Z1133 88),(R Z4538 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5598 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2705,Z6876,Z2705,Z2705⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3793,Z7834,(R (R Z296 u72 72) u102 102)⟩,⟨Z1345,(R Z4794 u72 72),Z1345,Z1345⟩,⟨(R u106 Z2175 106),Z5992,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u103 Z2833 103),(R Z7052 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4025 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1488 93),(R Z5091 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2312 45),(R Z6448 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3006 60),Z7312,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z969,Z4346,Z969,Z969⟩,⟨(R Z1787 u39 39),Z5376,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),(R Z6747 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3293,Z7541,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R Z7753 u64 64),(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),Z4582,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u38 Z1950 38),(R Z5661 u96 96),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u38 Z2748 38),Z6946,(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3830,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1375,(R Z4820 u72 72),Z1375,Z1375⟩,⟨Z2199,(R Z6059 u28 28),Z2199,Z2199⟩,⟨Z2874,Z7145,Z2874,Z2874⟩⟩,⟨⟨(R u80 Z711 80),Z4130,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1508 29),(R Z5127 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z6548,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3049 u124 124),Z7364,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4398,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1822,(R Z5432 u96 96),Z1822,Z1822⟩,⟨Z2574,Z6799,Z2574,Z2574⟩,⟨Z3327,(R Z7581 u28 28),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3397,(R Z7691 u28 28),(R u65 Z29 65)⟩,⟨Z1039,Z4452,Z1039,Z1039⟩,⟨Z1846,Z5508,Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z6840,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3671,(R Z7790 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),Z4704,(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨(R u38 Z2044 38),(R Z5745 u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2786 u102 102),(R Z6990 u28 28),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u12 Z460 12),Z3879,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1406,(R (R Z4853 u72 72) u96 96),Z1406,Z1406⟩,⟨(R Z2240 u111 111),Z6204,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u113 Z2928 113),(R Z7214 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z904,Z4171,Z904,Z904⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5183,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u80 Z2480 80),Z6632,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3158,(R Z7500 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R Z7713 u28 28),(R u65 Z63 65)⟩,⟨(R Z1116 u24 24),Z4510,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1862,Z5547,Z1862,Z1862⟩,⟨Z2667,Z6861,Z2667,Z2667⟩⟩,⟨⟨(R u38 Z257 38),Z3759,Z7815,(R u38 Z257 38)⟩,⟨Z1317,(R Z4755 u72 72),Z1317,Z1317⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5864,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2818,Z7016,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z521 12),(R Z3996 u72 72),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1471 29),(R Z4897 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6396,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u106 Z2982 106),Z7268,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z933,Z4296,Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5347,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6700 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3234 u64 64),Z7528,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,Z7733,(R u1 Z100 1)⟩,⟨(R u88 Z1137 88),(R Z4546 u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u38 Z1934 38),(R Z5606 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2719 113),(R Z6883 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z303,Z3801,(R Z7842 u64 64),Z303⟩,⟨Z1349,(R Z4801 u72 72),Z1349,Z1349⟩,⟨(R u106 Z2179 106),Z6008,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2843,Z7086,Z2843,Z2843⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4030 u72 72),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1493 93),Z5098,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6508 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3015,Z7317,Z3015,Z3015⟩⟩,⟨⟨Z980,Z4352,Z980,Z980⟩,⟨(R u103 Z1796 103),Z5381,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),Z6757,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7545 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3618,Z7761,Z141⟩,⟨(R u88 Z1178 88),Z4588,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u103 Z2009 103),Z5671,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2752,Z6951,Z2752,Z2752⟩⟩,⟨⟨Z366,Z3847,Z366,Z366⟩,⟨(R Z1382 u28 28),(R Z4825 u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2210,Z6072,Z2210,Z2210⟩,⟨(R u88 Z2879 88),(R Z7157 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4135,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1532 93),Z5137,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z6564,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u60 Z3055 60),Z7372,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z1017,Z4403,Z1017,Z1017⟩,⟨Z1826,Z5442,Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R Z6807 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3335,(R Z7586 u28 28),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R Z7611 u64 64),(R u1 Z18 1)⟩,⟨Z1024,Z4419,Z1024,Z1024⟩,⟨Z1831,(R Z5459 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R Z6817 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z158 12),Z3639,Z7771,(R u12 Z158 12)⟩,⟨Z1190,Z4686,Z1190,Z1190⟩,⟨(R u103 Z2019 103),Z5707,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2764,Z6957,Z2764,Z2764⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3861,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1389,(R Z4834 u72 72),Z1389,Z1389⟩,⟨Z2217,Z6120,Z2217,Z2217⟩,⟨(R u88 Z2884 88),Z7180,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4146 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1552 u96 96),(R Z5146 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R Z2456 u64 64),Z6584,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7390,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3432,(R Z7699 u28 28),Z35⟩,⟨(R u29 Z1057 29),Z4467,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,(R Z5521 u96 96),Z1851,Z1851⟩,⟨(R u60 Z2637 60),Z6848,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3679,Z7799,(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),Z4714,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2050,Z5774,Z2050,Z2050⟩,⟨Z2796,(R Z7000 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u106 Z492 106),Z3884,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1411,(R Z4862 u72 72),Z1411,Z1411⟩,⟨(R u60 Z2250 60),Z6272,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2946,(R Z7242 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z920,Z4183,Z920,Z920⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5316 u96 96),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2493 49),Z6656,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3195,(R Z7516 u28 28),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,(R Z7718 u28 28),(R u65 Z68 65)⟩,⟨(R u88 Z1122 88),(R Z4530 u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1867,Z5576,Z1867,Z1867⟩,⟨Z2677,Z6867,Z2677,Z2677⟩⟩,⟨⟨(R u38 Z266 38),Z3764,(R Z7822 u64 64),(R u38 Z266 38)⟩,⟨(R Z1333 u28 28),(R Z4764 u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2165 106),Z5956,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2823 103),Z7025,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z554,(R Z4003 u72 72),Z554,Z554⟩,⟨(R u29 Z1476 29),(R Z5077 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2301 45),Z6420,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2994 u124 124),Z7285,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z954,Z4318,Z954,Z954⟩,⟨Z1754,Z5362,Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z6723,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3255,Z7533,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,Z7742,(R u65 Z115 65)⟩,⟨Z1148,(R Z4551 u96 96),Z1148,Z1148⟩,⟨(R u38 Z1940 38),Z5645,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2736,Z6907,Z2736,Z2736⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3823,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1355,(R Z4809 u72 72),Z1355,Z1355⟩,⟨(R u106 Z2185 106),(R Z6025 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7092,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z671,(R Z4041 u72 72),Z671,Z671⟩,⟨(R u29 Z1501 29),Z5109,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R Z6525 u28 28),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3042,(R Z7345 u28 28),Z3042,Z3042⟩⟩,⟨⟨Z986,Z4366,Z986,Z986⟩,⟨(R u103 Z1808 103),Z5411,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),Z6771,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3317,Z7552,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3368,Z7618,(R u65 Z22 65)⟩,⟨(R u88 Z1028 88),(R Z4427 u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1835,Z5468,Z1835,Z1835⟩,⟨(R u113 Z2603 113),(R Z6832 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z164,Z3645,Z7776,Z164⟩,⟨(R u88 Z1231 88),Z4692,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z5715 u96 96),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2775,(R Z6970 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R Z4839 u72 72),Z1393,Z1393⟩,⟨Z2229,Z6152,Z2229,Z2229⟩,⟨Z2893,Z7205,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4151,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5153,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6600 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7492,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R Z7706 u28 28),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z4493,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1855,(R Z5532 u96 96),Z1855,Z1855⟩,⟨(R u60 Z2646 60),Z6853,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,Z7803,(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z4720,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2073,Z5784,Z2073,Z2073⟩,⟨Z2809,(R Z7008 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u106 Z504 106),(R Z3979 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z4867 u72 72),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u12 Z2260 12),Z6364,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z2957 60),(R Z7256 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z925,Z4188,Z925,Z925⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5329 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6672 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3207,(R Z7520 u28 28),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z87,Z3510,(R Z7725 u28 28),Z87⟩,⟨Z1128,(R Z4534 u96 96),Z1128,Z1128⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨Z2681,Z6872,Z2681,Z2681⟩⟩,⟨⟨Z290,Z3771,(R Z7831 u64 64),Z290⟩,⟨Z1341,(R (R Z4788 u72 72) u96 96),Z1341,Z1341⟩,⟨(R u106 Z2172 106),Z5976,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u103 Z2830 103),Z7032,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4008 u72 72) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1484 93),Z5087,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),Z6436,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3003 60),(R Z7309 u28 28),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z960,(R Z4326 u96 96),Z960,Z960⟩,⟨Z1773,(R Z5369 u96 96),Z1773,Z1773⟩,⟨(R u49 Z2524 49),(R Z6730 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3261 u111 111),(R Z7538 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,Z7748,(R u65 Z125 65)⟩,⟨(R Z1169 u24 24),Z4572,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u38 Z1947 38),(R Z5657 u96 96),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u38 Z2744 38),Z6911,(R u38 Z2744 38),(R u38 Z2744 38)⟩⟩,⟨⟨(R u103 Z342 103),Z3827,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1359,(R Z4814 u72 72),Z1359,Z1359⟩,⟨Z2189,Z6048,Z2189,Z2189⟩,⟨Z2871,(R Z7121 u28 28),Z2871,Z2871⟩⟩,⟨⟨(R Z695 u16 16),(R Z4046 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),Z5122,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6536,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R Z3046 u124 124),(R (R Z7352 u28 28) u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z993,(R Z4378 u96 96),Z993,Z993⟩,⟨Z1819,Z5425,Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R Z6778 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3321,Z7561,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R Z7688 u28 28),(R u65 Z26 65)⟩,⟨(R u88 Z1033 88),Z4449,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1840,Z5499,Z1840,Z1840⟩,⟨(R u113 Z2613 113),(R Z6837 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3654,Z7784,(R (R Z189 u72 72) u76 76)⟩,⟨(R (R u88 Z1249 88) u96 96),Z4696,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u38 Z2041 38),(R Z5741 u96 96),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2783 u102 102),(R Z6986 u28 28),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3876,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R Z4847 u72 72),Z1400,Z1400⟩,⟨(R Z2236 u111 111),(R Z6192 u28 28),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2916,Z7210,Z2916,Z2916⟩⟩,⟨⟨Z894,Z4167,Z894,Z894⟩,⟨(R u93 Z1590 93),Z5179,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2477 80),Z6620,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7496,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R Z7710 u28 28),(R u1 Z44 1)⟩,⟨Z1101,Z4499,Z1101,Z1101⟩,⟨Z1859,(R Z5540 u96 96),Z1859,Z1859⟩,⟨Z2661,Z6857,Z2661,Z2661⟩⟩,⟨⟨Z250,Z3741,Z7809,Z250⟩,⟨Z1307,(R Z4752 u72 72),Z1307,Z1307⟩,⟨(R Z2107 u42 42),Z5855,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2815,Z7013,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z515 12),(R Z3991 u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1468 29),(R Z4893 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2270 106),Z6384,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z2971 u42 42),Z7265,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z930,Z4276,Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5339,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6688 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3229,Z7524,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3530,(R Z7730 u28 28),(R u1 Z91 1)⟩,⟨(R u88 Z1134 88),(R Z4539 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u38 Z1925 38),(R Z5602 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2708 113),(R Z6877 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3794,Z7835,(R (R Z297 u72 72) u102 102)⟩,⟨Z1346,(R Z4797 u72 72),Z1346,Z1346⟩,⟨(R u106 Z2176 106),Z5996,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2835,Z7054,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z580 12),(R Z4026 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1489 93),Z5092,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R Z6496 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3007 60),Z7314,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z970,Z4347,Z970,Z970⟩,⟨(R Z1788 u39 39),Z5377,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6753 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3298,Z7542,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,Z7754,(R u65 Z129 65)⟩,⟨(R Z1173 u24 24),Z4583,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2004 103),(R Z5662 u96 96),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2749,(R Z6948 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z354,Z3832,Z354,Z354⟩,⟨Z1378,(R Z4821 u72 72),Z1378,Z1378⟩,⟨Z2204,(R Z6060 u28 28),Z2204,Z2204⟩,⟨(R u88 Z2875 88),Z7147,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u80 Z712 80),Z4131,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1509 29),Z5128,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z6552,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3050 u124 124),(R Z7369 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4399,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1823,Z5437,Z1823,Z1823⟩,⟨Z2575,Z6800,Z2575,Z2575⟩,⟨Z3328,(R Z7582 u28 28),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3399,(R Z7692 u28 28),(R u65 Z30 65)⟩,⟨Z1042,Z4454,Z1042,Z1042⟩,⟨Z1847,(R Z5510 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6841,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3672,(R Z7795 u64 64),(R (R Z193 u72 72) u76 76)⟩,⟨Z1254,Z4705,Z1254,Z1254⟩,⟨(R u38 Z2045 38),(R Z5746 u96 96),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2787,(R (R Z6991 u28 28) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z462 12),Z3880,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1407,(R (R Z4854 u72 72) u96 96),Z1407,Z1407⟩,⟨(R Z2241 u111 111),Z6208,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u113 Z2933 113),(R Z7226 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z905,Z4172,Z905,Z905⟩,⟨(R u93 Z1594 93),Z5186,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2481 80),Z6636,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3179 u64 64),(R Z7512 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R Z7714 u28 28),(R u65 Z64 65)⟩,⟨(R Z1117 u24 24),Z4511,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1863,Z5549,Z1863,Z1863⟩,⟨Z2670,(R Z6862 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z261,Z3760,(R Z7817 u64 64),Z261⟩,⟨Z1327,(R (R Z4757 u72 72) u96 96),Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z5865,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2819 103),Z7017,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z522 12),(R Z3998 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1472 29),(R Z4899 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),(R Z6400 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2989 106),(R Z7271 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z934,Z4298,Z934,Z934⟩,⟨Z1712,(R Z5352 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z6704,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3235 u64 64),Z7529,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,Z7734,(R u1 Z101 1)⟩,⟨Z1138,(R Z4547 u96 96),Z1138,Z1138⟩,⟨(R u38 Z1935 38),(R Z5607 u96 96),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2720 113),Z6887,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z306,Z3810,Z7844,Z306⟩,⟨Z1350,(R (R Z4802 u72 72) u96 96),Z1350,Z1350⟩,⟨(R u106 Z2180 106),Z6012,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2846,Z7087,Z2846,Z2846⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4031 u72 72),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1495 93),Z5100,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R Z6512 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,Z7318,Z3018,Z3018⟩⟩,⟨⟨Z982,Z4354,Z982,Z982⟩,⟨(R u103 Z1797 103),Z5403,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),Z6758,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7546,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3619,(R Z7762 u64 64),(R u12 Z146 12)⟩,⟨(R u88 Z1179 88),Z4673,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2010 103),Z5693,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u38 Z2753 38),Z6952,(R u38 Z2753 38),(R u38 Z2753 38)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3854,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1383 u28 28),(R (R Z4827 u72 72) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2211,Z6080,Z2211,Z2211⟩,⟨Z2880,Z7158,Z2880,Z2880⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4138,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1533 93),(R Z5138 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),(R Z6568 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u60 Z3060 60),Z7375,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u88 Z1020 88),Z4406,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1827,(R Z5443 u96 96),Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6810,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3337,(R (R Z7587 u28 28) u64 64),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41188 ok41188)
