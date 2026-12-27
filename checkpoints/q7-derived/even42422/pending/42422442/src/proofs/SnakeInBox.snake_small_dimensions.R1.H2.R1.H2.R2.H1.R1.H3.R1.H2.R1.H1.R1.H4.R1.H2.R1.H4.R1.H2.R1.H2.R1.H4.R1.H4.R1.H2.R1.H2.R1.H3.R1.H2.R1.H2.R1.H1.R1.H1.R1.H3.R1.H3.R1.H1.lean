import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 1062939679261130788) (lf 57349)) (node (lf 127554691580068) (lf 2031632) (lf 127554691580068) (lf 127554691580068)) (node (lf 1513271053890756684) (lf 117659824472116) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1080995317913796782) (lf 1152999579059339272) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7305658333200028598407) (lf 117660831105040) (lf 134153572876356) (lf 7305658333200028598407)) (node (lf 1482805) (lf 13690830878) (lf 1482805) (lf 1482805)) (node (lf 1549291054346977364) (lf 16644669516) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 13798732086116386258998) (lf 140746884055052) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1225023080250851336) (lf 963877534855512118) (lf 1044949469739286608) (lf 1225023080250851336)) (node (lf 1466539) (lf 117659019165736) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 1130534357481406472) (lf 1990891) (lf 1990891)) (node (lf 1157564758855909600) (lf 1044913185855569934) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 319523) (lf 131948911771664) (lf 319523) (lf 319523)) (node (lf 1468220762288046086) (lf 9371909854331165917228) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 16175145189) (lf 2056248) (lf 16175145189) (lf 16175145189)) (node (lf 3309867) (lf 90170020102166) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3244399) (lf 9003056033251550101540) (lf 1204363)) (node (lf 59926403964941) (lf 11274616862) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929188018558074372242) (lf 1116998272918487094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074449) (lf 9127264264) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5033271307) (lf 123156241842206) (lf 17181573200) (lf 5033271307)) (node (lf 846776247694688404) (lf 1144030862041055262) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056403) (lf 123159530176596) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 8707529813608332689422) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3556941829) (lf 1080976073842098252) (lf 3556941829) (lf 3556941829)) (node (lf 4228309039) (lf 1144050656069271592) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 140754333827084) (lf 6778560549) (lf 6778560549)) (node (lf 3416479) (lf 6125057704176870785044) (lf 3416479) (lf 3416479))) (node (node (lf 125905692598437) (lf 819749693805658128) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027366537) (lf 9371765740242601426990) (lf 14027366537) (lf 14027366537)) (node (lf 15906726059) (lf 16846323828) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 10067050518) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 91265371144230) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 819750793317302302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269653364932) (lf 8855446061760190873654) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896691) (lf 140746615619592) (lf 16577896691) (lf 16577896691))) (node (node (lf 3020005381) (lf 810742501865848876) (lf 17181818990) (lf 3020005381)) (node (lf 93696104730988573316399126) (lf 7084333443002902364200) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101321431) (lf 9371909876321398472788) (lf 15101321431) (lf 15101321431)) (node (lf 140754200477928) (lf 91268994875406) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 47832447049751) (lf 2031683) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028280) (lf 100067101294636) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274535) (lf 140754333892628) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 9932570644) (lf 3522833) (lf 3522833))) (node (node (lf 88859811120685952352403462) (lf 819754091852234768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 123156980039726) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 936856485035114564) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162439) (lf 9002902903167637831702) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 107213658325008) (lf 9003056034351061729318) (lf 1543626759)) (node (lf 855780147877691534) (lf 864791188308672542) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151126) (lf 16644571200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641205973) (lf 9002749775282748817420) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 25840603750411) (lf 1008901984982138926) (lf 1062977062656868408) (lf 25840603750411)) (node (lf 35737953558569) (lf 8264961092519480180776) (lf 35737953558569) (lf 35737953558569)) (node (lf 942181) (lf 1144050660901109872) (lf 942181) (lf 942181)) (node (lf 141304358953151) (lf 129751902421006) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10067542152) (lf 136354475827296) (lf 10067542152) (lf 10067542152)) (node (lf 11953940565911115702338) (lf 8265060173910305767468) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15503777959) (lf 1130512369127571492) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 8560181044298291658772) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 918839882200645648) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 9372026949020989390894) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574823) (lf 17181139032) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539287) (lf 9002758795676143108132) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 548871) (lf 3260771) (lf 8707745998485074772004) (lf 548871)) (node (lf 127554691563656) (lf 1144030862041055248) (lf 127554691563656) (lf 127554691563656)) (node (lf 16174948557) (lf 139650057355316) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 7305586267904576503816) (lf 1974385) (lf 1974385))) (node (node (lf 9740061023700435124228) (lf 16644333584) (lf 13288276038) (lf 9740061023700435124228)) (node (lf 64325255864341) (lf 1080976068271767582) (lf 64325255864341) (lf 64325255864341)) (node (lf 778315) (lf 1117009269511323724) (lf 778315) (lf 778315)) (node (lf 136905775538391) (lf 8707800028486463782924) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3422724115) (lf 136352529563702) (lf 1153052360450097232) (lf 3422724115)) (node (lf 2056363) (lf 139649252048936) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 140754333794312) (lf 1990819) (lf 1990819)) (node (lf 1157561459784024256) (lf 9003056021156922195982) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1368227) (lf 783718697226534928) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 1117024660526858284) (lf 15503909063) (lf 15503909063)) (node (lf 15638241449) (lf 16845946950) (lf 15638241449) (lf 15638241449)) (node (lf 3457327) (lf 8707601875600417259542) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 107763280150566) (lf 7158066364012550996100)) (node (lf 1351139264859291660) (lf 136350716461086) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 64327135158293) (lf 1117004869988352054) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419347153) (lf 9127526408) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624254603) (lf 16644333598) (lf 16375513176) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 1144031961552699422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 123159664394326) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968363702) (lf 82472901722126) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12147925139) (lf 14228414548) (lf 12147925139) (lf 12147925139)) (node (lf 8523341871) (lf 7822203208151649861676) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 747682760227078164) (lf 15638241445) (lf 15638241445)) (node (lf 3383707) (lf 7305649324896429572116) (lf 3383707) (lf 3383707))) (node (node (lf 125906229502117) (lf 1080958476085461008) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362498449544) (lf 7896071250339426730030) (lf 114362498449544) (lf 114362498449544)) (node (lf 9224444023324234301610) (lf 2097403) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 134150485868566) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 7674728331454972461094) (lf 10000375941)) (node (lf 61026049810447) (lf 963865983540641822) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002017000365523092) (lf 1144050657008795702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 140746615881736) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552835723) (lf 918828887084392492) (lf 936856480001851448) (lf 112711552835723)) (node (lf 105015642742935) (lf 8855220874082240544808) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457315920) (lf 1117024663211212884) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056427) (lf 7674593210272011567118) (lf 2056427) (lf 2056427))) (node (node (lf 12282159251) (lf 17047249022) (lf 12282159251) (lf 12282159251)) (node (lf 17248559293) (lf 1116992774689177644) (lf 17248559293) (lf 17248559293)) (node (lf 7986798663) (lf 16845553686) (lf 7986798663) (lf 7986798663)) (node (lf 3211543) (lf 9932832788) (lf 3211543) (lf 3211543))) (node (node (lf 100616656707719) (lf 954862082686615568) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 8265096203806836424750) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 1130531062973005892) (lf 132507057823949) (lf 132507057823949)) (node (lf 3293511) (lf 1062931982679998486) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764917767) (lf 98966985670672) (lf 720952) (lf 4764917767)) (node (lf 1071961176664227982) (lf 1008906378532012062) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804653068487) (lf 8855401031261475225664) (lf 135804653068487) (lf 135804653068487)) (node (lf 1117027414004498644) (lf 9395699724) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9597698182) (lf 819754099167117364) (lf 9002947964452679057476) (lf 9597698182)) (node (lf 1405158271937314856) (lf 105564391079976) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 843811) (lf 747682759421771784) (lf 843811) (lf 843811)) (node (lf 9445881521099734106302) (lf 936826793187803150) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 19059081228) (lf 139654621061246) (lf 19059081228) (lf 19059081228)) (node (lf 97926681115943859833552900) (lf 116559775957036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040680) (lf 137999849816102) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195173) (lf 8707800032884510294036) (lf 3195173) (lf 3195173))) (node (node (lf 57727112241161) (lf 136352327270416) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 7527136372163099492404) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291503) (lf 1130538761970434152) (lf 69826438291503) (lf 69826438291503)) (node (lf 3293529) (lf 114360215797796) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1153029267752779812) (lf 1138821)) (node (lf 11745468587) (lf 136355548889104) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 1117015864970575924) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 738665111585325064) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11342520455) (lf 139648916504592) (lf 135253218738246) (lf 11342520455)) (node (lf 11363716797751741530132) (lf 14362001438) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810635) (lf 1117010369022967884) (lf 1810635) (lf 1810635)) (node (lf 140204444672183) (lf 1098955282677694476) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161191059) (lf 12885450816) (lf 140753058463832) (lf 14161191059)) (node (lf 12953559213) (lf 8265105207707556298792) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 16845471756) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 1153056754067488782) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 918826688060915728) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 8264952088618760306734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016041) (lf 2056280) (lf 16712016041) (lf 16712016041)) (node (lf 3424567) (lf 7674593214670058078230) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3228021) (lf 127554489745446) (lf 2483101701)) (node (lf 103915460010125) (lf 864785690750451742) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 16644489270) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 134149546344456) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7453250302387237781643) (lf 810740302842593320) (lf 130857453863016) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 136355548889118) (lf 31339772698647) (lf 31339772698647)) (node (lf 123160135106764) (lf 131956428636256) (lf 123160135106764) (lf 123160135106764)) (node (lf 9372058511608756486326) (lf 90169483231246) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14295408773) (lf 14362001475) (lf 14295408773) (lf 14295408773)) (node (lf 17114341567) (lf 9371729710346070769708) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 85222083723284) (lf 16443547845) (lf 16443547845)) (node (lf 3260681) (lf 9076536755975767752724) (lf 3260681) (lf 3260681))) (node (node (lf 8412490009117514285188) (lf 864786790262095888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127557309071496) (lf 112161863598126) (lf 127557309071496) (lf 127557309071496)) (node (lf 7315742765) (lf 138001997414456) (lf 7315742765) (lf 7315742765)) (node (lf 3522881) (lf 1044917583901818902) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 8560181054193896308774) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 864790088797028382) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 52232775720983) (lf 8265060184905422045248) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852679253) (lf 78074720927756) (lf 7852679253) (lf 7852679253))) (node (node (lf 112161729912970) (lf 954857684640038947) (lf 1098987168514752568) (lf 112161729912970)) (node (lf 855784546461073558) (lf 7527082322370501181480) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 141302345490641) (lf 1117015867252277334) (lf 141302345490641) (lf 141302345490641)) (node (lf 25502318700) (lf 9076545759876487626766) (lf 25502318700) (lf 25502318700))) (node (node (lf 14429905047) (lf 1080980471888609364) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 7822284272944942678060) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1130512368188047382) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 134150351650836) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 864791188308672528) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 8265105211006091182126) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218402152652) (lf 140750642962500) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3342667) (lf 8707908120375079010326) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 112155286593552) (lf 16509747256) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 918839882200645662) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 1117015865775882304) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1103514964915290292) (lf 127552744914956) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 95667109314694) (lf 1008905283517022260) (lf 9003074065242245660740) (lf 95667109314694)) (node (lf 1548467) (lf 1116998271978962984) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 85221278416904) (lf 1925349) (lf 1925349)) (node (lf 141304358969585) (lf 140747018272782) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1288063580368977934) (lf 95660598870032) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 15369674949) (lf 16644407340) (lf 15369674949) (lf 15369674949)) (node (lf 1621357445551783976) (lf 1130512369261789222) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3162407) (lf 1071938082557329428) (lf 3162407) (lf 3162407))) (node (node (lf 57728185999369) (lf 1008918473160097808) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 8855301945472603127860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 76974940848136) (lf 132507192090799) (lf 132507192090799)) (node (lf 3490139) (lf 130852890460196) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1044925280483475492) (lf 1138823)) (node (lf 15772016811) (lf 810740295393411102) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 1144050656874577972) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 7231871349203642138632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1384585) (lf 1335326) (lf 129756331606096) (lf 1384585)) (node (lf 134702322573461) (lf 17046683678) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 9371954907919625748556) (lf 1827019) (lf 1827019)) (node (lf 140204310421719) (lf 6124985643284297842702) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7748434236364146507923) (lf 954875276826345507) (lf 140753863868504) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 1117015864165269544) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 1130517865075179532) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 7674521155976508391444) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414891845003001860) (lf 136350716461072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638077639) (lf 7896026214343152943150) (lf 15638077639) (lf 15638077639)) (node (lf 7315742795) (lf 16846258284) (lf 7315742795) (lf 7315742795)) (node (lf 3309881) (lf 10066788374) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630618117) (lf 3309943) (lf 135251071254566) (lf 4630618117)) (node (lf 846771849111306380) (lf 1008900880973791262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117112149942421) (lf 1117009268034928694) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 936823494652919816) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140957189) (lf 1080956280485314600) (lf 134156257230956) (lf 1140957189)) (node (lf 65424633258007) (lf 7527046293573482151976) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338079) (lf 139654083887216) (lf 6510338079) (lf 6510338079)) (node (lf 141303956283625) (lf 738668410120208398) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 16107044899) (lf 1237015) (lf 1237015)) (node (lf 1144019871287656622) (lf 8264952087519248678956) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892455) (lf 1130531059751780372) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 747678907909849108) (lf 3244303) (lf 3244303))) (node (node (lf 30239724216359) (lf 963865983540641808) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772246155) (lf 1117004869451481134) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 138004547862584) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227973) (lf 7674737329858134196246) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1062940778773020710) (lf 1006706695)) (node (lf 105015105872015) (lf 1008905279020367902) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426781003799) (lf 116561118134336) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724904574675183108148) (lf 666609716570521612) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 17043571204107) (lf 1144008874291871788) (lf 127550328864824) (lf 17043571204107)) (node (lf 1107989974220062870) (lf 1116991674909098024) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17248821469) (lf 1144050659156279382) (lf 17248821469) (lf 17248821469)) (node (lf 1720444884563509310) (lf 108861181181966) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237141) (lf 1080981571400237142) (lf 1237141) (lf 1237141)) (node (lf 1630403) (lf 9371810775139363586092) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1107970730551590934) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 81369766494228) (lf 3522845) (lf 3522845))) (node (node (lf 8486322021408760414342) (lf 1008906378532012048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301381) (lf 8855446057362144362542) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 1130538759688732742) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3375445) (lf 91270471270436) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355835527) (lf 548880) (lf 13154058308) (lf 13355835527)) (node (lf 12282388627) (lf 1008911876090232862) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553853078) (lf 116561923440716) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975260727) (lf 17181016076) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 44531361882121) (lf 136351521988660) (lf 1071965570348023878) (lf 44531361882121)) (node (lf 1564851) (lf 8855355982071061905448) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 137997836812296) (lf 1925351) (lf 1925351)) (node (lf 141304358904001) (lf 8781541969884674048014) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1843393) (lf 112155286552592) (lf 1843393) (lf 1843393)) (node (lf 117111747289221) (lf 9371900847131911159852) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016103) (lf 1130534359494672422) (lf 16712016103) (lf 16712016103)) (node (lf 3326247) (lf 1153049057888632852) (lf 3326247) (lf 3326247))) (node (node (lf 128104447402149) (lf 14227767312) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192781) (lf 7896125296833490157620) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 78074452492296) (lf 140203773485231) (lf 140203773485231)) (node (lf 3408225) (lf 882795691481956388) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 1098968476816965668) (lf 155653)) (node (lf 1044928033423917192) (lf 17046683664) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1513262256791060496) (lf 123157382692916) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1144046262788374702) (lf 81372987424776) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1122313) (lf 123156241842192) (lf 135253084520516) (lf 1122313)) (node (lf 64324987412501) (lf 954875276826345502) (lf 64324987412501) (lf 64324987412501)) (node (lf 189121973370964) (lf 139651667968076) (lf 189121973370964) (lf 189121973370964)) (node (lf 13798700558169410289718) (lf 882782498684698636) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1225023080250834952) (lf 1008906383028650038) (lf 1062963868517204048) (lf 1225023080250834952)) (node (lf 1466523) (lf 123156577386536) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 1130537656016338952) (lf 1925315) (lf 1925315)) (node (lf 1157564758855909568) (lf 1062927584633487374) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 352291) (lf 16643244048) (lf 352291) (lf 352291)) (node (lf 1468229558381068294) (lf 8855446056262632734764) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132506789388457) (lf 13154607172) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375405) (lf 7231862349700968775702) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3285391) (lf 9076843009546522525732) (lf 1335435)) (node (lf 59926403915789) (lf 963862685005709342) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 112162400469046) (lf 1744981) (lf 1744981)) (node (lf 141303419363537) (lf 107761266884616) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5033287691) (lf 123151745310750) (lf 15570108504) (lf 5033287691)) (node (lf 1098981675319574692) (lf 1008923970718318622) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728667) (lf 131955623329876) (lf 1728667) (lf 1728667)) (node (lf 140204310192311) (lf 9002677718788222386190) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5704425477) (lf 136353132675139) (lf 5704425477) (lf 5704425477)) (node (lf 4228309023) (lf 6715398563727063498796) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 10403037198) (lf 15906709733) (lf 15906709733)) (node (lf 3482023) (lf 90169885884436) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 864785690750451728) (lf 99517145063557) (lf 99517145063557)) (node (lf 15637979273) (lf 7527136368864564609070) (lf 15637979273) (lf 15637979273)) (node (lf 16040943819) (lf 16510050422) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 127553416003606) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 1044926379994841126) (lf 10000343173)) (node (lf 1062952877763625100) (lf 918829986595848222) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990909030104334484) (lf 1117015865104793654) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662547) (lf 7674737322161552801800) (lf 16443662547) (lf 16443662547))) (node (node (lf 5167489029) (lf 864785697394393132) (lf 135256305746036) (lf 5167489029)) (node (lf 100617327796375) (lf 7527055300772736909352) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114603743) (lf 8855446078252865290324) (lf 17114603743) (lf 17114603743)) (node (lf 140754200461544) (lf 747675607227482126) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10256632915856606773254) (lf 2031811) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 21475369022) (lf 7822239236948668891180) (lf 21475369022) (lf 21475369022)) (node (lf 7986864231) (lf 1130493676490096662) (lf 7986864231) (lf 7986864231)) (node (lf 3195157) (lf 107762072190996) (lf 3195157) (lf 3195157))) (node (node (lf 100617059377319) (lf 864790088797028368) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710733) (lf 131953073193006) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873101) (lf 1130517868833275972) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211591) (lf 936831191771381782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 94568939094032) (lf 13153894456) (lf 2617368583)) (node (lf 1071961176664260774) (lf 918834384642424862) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 139650862661696) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205941) (lf 1153011673955860492) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 25840603750407) (lf 1008913530592428078) (lf 891820484265033796) (lf 25840603750407)) (node (lf 35737953542185) (lf 8855256902879259574312) (lf 35737953542185) (lf 35737953542185)) (node (lf 876647) (lf 698134917183275016) (lf 876647) (lf 876647)) (node (lf 141304358887647) (lf 134149948997646) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269907) (lf 1144037461594194016) (lf 1269907) (lf 1269907)) (node (lf 11953868503918561476612) (lf 8855355984270085161004) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266164902) (lf 1130538757407031332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 9002902902068126203924) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241189) (lf 12885426192) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323533) (lf 1144050656471924782) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856897071) (lf 17181925464) (lf 62129856897071) (lf 62129856897071)) (node (lf 3178841) (lf 11006312484) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3309923) (lf 8781532974780047196196) (lf 286739)) (node (lf 1400875) (lf 136353803845648) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 8855392017465150701620) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 7674521149379438624776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1188972292462395396) (lf 16643547152) (lf 127556637229126) (lf 1188972292462395396)) (node (lf 64324987297813) (lf 136353132675102) (lf 64324987297813) (lf 64324987297813)) (node (lf 190221820510282) (lf 9371900864724097204300) (lf 190221820510282) (lf 190221820510282)) (node (lf 136905775538359) (lf 9076734909961325903884) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3422740499) (lf 1144014371850010678) (lf 1153055658985029712) (lf 3422740499)) (node (lf 2056347) (lf 7896161319033439420456) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 698136016963354636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 1153049057485979662) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 810740295393411088) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 9372026947921477763116) (lf 14430036103) (lf 14430036103)) (node (lf 16712081641) (lf 13959913552) (lf 16712081641) (lf 16712081641)) (node (lf 3277107) (lf 9002749780780306956310) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3482023) (lf 108862791794726) (lf 1089541)) (node (lf 1351139264859242508) (lf 1144006672784883742) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 64327403610181) (lf 117659958689846) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419314385) (lf 127552476479496) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11476787339) (lf 139648916504606) (lf 16509747288) (lf 11476787339)) (node (lf 1098981675319459988) (lf 1080987063388209182) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101305045) (lf 131955757547606) (lf 15101305045) (lf 15101305045)) (node (lf 9372063017957968232630) (lf 675618013189423118) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14295408787) (lf 14227767363) (lf 14295408787) (lf 14295408787)) (node (lf 8523341855) (lf 7895990184446622285868) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 1130494775867523092) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 738671708655091732) (lf 3178761) (lf 3178761))) (node (node (lf 125906229436549) (lf 136350984929296) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476048404616) (lf 8265006131814288850990) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1941613) (lf 107762541953080) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 135249997512726) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 882796792335859750) (lf 11074117765)) (node (lf 61026049777679) (lf 1008901980485435422) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653250196) (lf 112163071557696) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16309182643) (lf 8707908112678497615880) (lf 16309182643) (lf 16309182643))) (node (node (lf 112711552835717) (lf 918841537910636588) (lf 1062957271447273528) (lf 112711552835717)) (node (lf 135802505322663) (lf 1116988376374165544) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556818520) (lf 9372026969911710318676) (lf 193520556818520) (lf 193520556818520)) (node (lf 25502318700) (lf 747675609374965774) (lf 25502318700) (lf 25502318700))) (node (node (lf 14429642899) (lf 963886879429279828) (lf 14429642899) (lf 14429642899)) (node (lf 140750441922748) (lf 9371765739143089799212) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798631) (lf 85222217941014) (lf 7986798631) (lf 7986798631)) (node (lf 3277079) (lf 127553281785876) (lf 3277079) (lf 3277079))) (node (node (lf 127005875314855) (lf 1080962874132037648) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551661581) (lf 8855392014166615818286) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 1130534361507938372) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342663) (lf 1071939182068957206) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 107214463729680) (lf 15570108472) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 1080963973643681822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609976533143) (lf 1117010368217661504) (lf 122609976533143) (lf 122609976533143)) (node (lf 1117027414004498612) (lf 108861046964236) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 95667109314694) (lf 864790095440904244) (lf 1153035866970128452) (lf 95667109314694)) (node (lf 516139) (lf 7822284270745919422504) (lf 516139) (lf 516139)) (node (lf 942147) (lf 1130494775062216712) (lf 942147) (lf 942147)) (node (lf 9445881521099733975230) (lf 78071231610894) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2326548) (lf 139654621323390) (lf 2326548) (lf 2326548)) (node (lf 14295867589) (lf 117659287601196) (lf 14295867589) (lf 14295867589)) (node (lf 13282160193960349040680) (lf 882796796832153638) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260709) (lf 9002947938064399990804) (lf 3260709) (lf 3260709))) (node (node (lf 31338833158153) (lf 1144019866924613648) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 105565196386356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332567834670) (lf 1130537662727225452) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3342681) (lf 11006574628) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 891802892078989348) (lf 1204357)) (node (lf 11611234443) (lf 1144046255204073488) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 9371954894725486215220) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171728) (lf 8707601867903835865096) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1122439) (lf 98966985670686) (lf 17181491270) (lf 1122439)) (node (lf 11363716796102272647188) (lf 15033171998) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2056413) (lf 9371909871923351961676) (lf 2056413) (lf 2056413)) (node (lf 136905775440087) (lf 140746884317196) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12013723795) (lf 136352328081472) (lf 1071986461069115480) (lf 12013723795)) (node (lf 12685058221) (lf 1117010366607048744) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 882790748511567884) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 6051207677487115059220) (lf 3227907) (lf 3227907))) (node (node (lf 55528894308389) (lf 11274616848) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027382981) (lf 7527091332868290822190) (lf 14027382981) (lf 14027382981)) (node (lf 9150666052579048063144) (lf 15570526312) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178809) (lf 747680007421476886) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 129753513033766) (lf 4630585349)) (node (lf 130304812884133) (lf 918828887084204062) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308436063486623812) (lf 139650191573046) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153054011731837136) (lf 135249057988616) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1155085) (lf 11275624488) (lf 134155988795496) (lf 1155085)) (node (lf 65424767508519) (lf 1144046255204073502) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826911) (lf 16644833376) (lf 1826911) (lf 1826911)) (node (lf 141303956300021) (lf 738668407972724750) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14295670933) (lf 14362894422) (lf 14295670933) (lf 14295670933)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 137998641856532) (lf 16443547813) (lf 16443547813)) (node (lf 3293449) (lf 91269397528596) (lf 3293449) (lf 3293449))) (node (node (lf 8412526037914533249156) (lf 918829986595848208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12175328511995280900106) (lf 7896125293534955274286) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7584194661) (lf 10402594872) (lf 7584194661) (lf 7584194661)) (node (lf 3547567) (lf 7674728322658879438870) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 936839987864404006) (lf 13221798021)) (node (lf 96218744414351) (lf 918833285130780702) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254343) (lf 8855355995265201438784) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679221) (lf 639588116658765836) (lf 7852679221) (lf 7852679221))) (node (node (lf 918828891447050372) (lf 1008900885470511148) (lf 114355115524152) (lf 918828891447050372)) (node (lf 1107989974220161190) (lf 98967321215016) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321425) (lf 9371954913417183887446) (lf 15101321425) (lf 15101321425)) (node (lf 2089087) (lf 1153012773601722382) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145171) (lf 136353670258772) (lf 118209782145171) (lf 118209782145171)) (node (lf 614467) (lf 7896071249239915102252) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 137998776336406) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 135249863294996) (lf 3440925) (lf 3440925))) (node (node (lf 6715398561535624495238) (lf 918834384642424848) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130305886871749) (lf 8855401021365870575662) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152620) (lf 140754334285892) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3391821) (lf 9003056025554968707094) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355786375) (lf 112155286855696) (lf 2097208) (lf 13355786375)) (node (lf 12282405043) (lf 12885426206) (lf 12282405043) (lf 12282405043)) (node (lf 999917328870719638) (lf 1117024661869035584) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1117027413064843444) (lf 129751768203276) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 9346855575561) (lf 1008913530995081268) (lf 1153055658179723332) (lf 9346855575561)) (node (lf 1548459) (lf 112161460944936) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 137997836550152) (lf 1990885) (lf 1990885)) (node (lf 141304358969569) (lf 9002893891570336563214) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1288081172555022350) (lf 98959536406544) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 14295801989) (lf 139649520484396) (lf 14295801989) (lf 14295801989)) (node (lf 136905372803303) (lf 91269867700262) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 1098959680724205588) (lf 3211559) (lf 3211559))) (node (node (lf 10920724715757726105608) (lf 1080976068271767568) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8707854107422429315212) (lf 1116998272784269364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 630578718380752904) (lf 140203907735783) (lf 140203907735783)) (node (lf 3539291) (lf 134151425392676) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1062939679261392932) (lf 1204359)) (node (lf 15771984011) (lf 819747494782369822) (lf 15771984011) (lf 15771984011)) (node (lf 16309215443) (lf 105565330604086) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 7305658325498614562824) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1138699) (lf 548894) (lf 130855843250256) (lf 1138699)) (node (lf 103915996881045) (lf 1008922871206674462) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056415) (lf 1117024662674341964) (lf 2056415) (lf 2056415)) (node (lf 140204310421687) (lf 81373390077966) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220629) (lf 954875284275494988) (lf 1220629) (lf 1220629)) (node (lf 4362592303) (lf 9371954888128416448552) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 85221547114508) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 675621313871790100) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414894044026257412) (lf 1144006672784883728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027382921) (lf 8264961095818015064110) (lf 14027382921) (lf 14027382921)) (node (lf 7449960523) (lf 15973179502) (lf 7449960523) (lf 7449960523)) (node (lf 3326265) (lf 107762206408726) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2483200005) (lf 3342711) (lf 17181229094) (lf 2483200005)) (node (lf 1062952877763674276) (lf 1080958476085461022) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134705007206597) (lf 8265105215404137693238) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896947) (lf 74772696727560) (lf 7986896947) (lf 7986896947))) (node (node (lf 3020038157) (lf 1144006675268616232) (lf 135255768875116) (lf 3020038157)) (node (lf 65424633159703) (lf 8264916056523206393896) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 17047683198) (lf 8523604055) (lf 8523604055)) (node (lf 1153058410315284712) (lf 8560027918612425900046) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 30238650327059) (lf 16107044931) (lf 30238650327059) (lf 30238650327059)) (node (lf 1581121) (lf 8855247897879028072492) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 1130533258775068692) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 8560036929110215540756) (lf 3375377) (lf 3375377))) (node (node (lf 56628003266567) (lf 1080959575597105168) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053954476615417994) (lf 9371864819434403758126) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315693645) (lf 138005219033144) (lf 7315693645) (lf 7315693645)) (node (lf 3260741) (lf 891795195497594902) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543577607) (lf 1597475) (lf 1071947978161979430) (lf 1543577607)) (node (lf 131404458746023) (lf 1080962874132037662) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426780905495) (lf 117660629778496) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320661) (lf 8707529812508821061644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 17043571204103) (lf 810743601377476654) (lf 129749620555832) (lf 17043571204103)) (node (lf 9076653868811560468630) (lf 9371756729744811786280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821457) (lf 1117024664016519264) (lf 17248821457) (lf 17248821457)) (node (lf 1720444884026638398) (lf 114358739402766) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10134659209) (lf 136353804476502) (lf 10134659209) (lf 10134659209)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1130538756467507222) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 1044916484390191124) (lf 3359007) (lf 3359007))) (node (node (lf 8486322024707295297670) (lf 1080963973643681808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 1117015864567922734) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994217999302828) (lf 138004279394392) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3424597) (lf 7231871364596804927524) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208417415) (lf 1597456) (lf 127556503011396) (lf 11208417415)) (node (lf 16308953267) (lf 1080969471201902622) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 117661435084876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 882782497342423052) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1224988445433233416) (lf 1144013272338382900) (lf 1098987168514900038) (lf 1224988445433233416)) (node (lf 1564843) (lf 1117004869048827944) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 1044920334828765192) (lf 1990887) (lf 1990887)) (node (lf 141303956250849) (lf 936826793724870670) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1835200) (lf 245776) (lf 1835200) (lf 1835200)) (node (lf 8412670172895966150788) (lf 8265105209906579554348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915945) (lf 1130538757541249062) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408169) (lf 9003074038853966594068) (lf 3408169) (lf 3408169))) (node (node (lf 128104447402121) (lf 14362001424) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750395921) (lf 8265060178308352278580) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452463) (lf 639585917635510280) (lf 140203773452463) (lf 140203773452463)) (node (lf 3473761) (lf 891802890870915108) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155655) (lf 3195235) (lf 140748494667812) (lf 155655)) (node (lf 1044928033423917192) (lf 1080980466318344208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12396716473473078755344) (lf 131953475846196) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1144046262788341934) (lf 6124994647185017716744) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 22541129293831) (lf 123158389325840) (lf 17181474884) (lf 22541129293831)) (node (lf 31339638464533) (lf 963882476215304222) (lf 31339638464533) (lf 31339638464533)) (node (lf 189122443157590) (lf 8265096220299510841420) (lf 189122443157590) (lf 189122443157590)) (node (lf 13798732086115580952630) (lf 1153029266142167052) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1204243) (lf 136351656992822) (lf 1071971067906162768) (lf 1204243)) (node (lf 2056371) (lf 131952670539816) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 1130538755527983112) (lf 1925283) (lf 1925283)) (node (lf 1157564758855778496) (lf 1071934784022446094) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 417827) (lf 139646432690192) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 1117015864433705004) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 16845930564) (lf 16712016101) (lf 16712016101)) (node (lf 3457325) (lf 738672808166719510) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3309935) (lf 1153055656032239652) (lf 1597579)) (node (lf 1351104630041640972) (lf 1008898681950502942) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 64327403610195) (lf 8265060179407863906358) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303419347177) (lf 108860778528776) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9597722763) (lf 123158389325854) (lf 15838576728) (lf 9597722763)) (node (lf 1098981675319574676) (lf 1080981565829988382) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056395) (lf 16644735060) (lf 2056395) (lf 2056395)) (node (lf 135805189939383) (lf 6051207674188580175886) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5704687637) (lf 136353133649996) (lf 5704687637) (lf 5704687637)) (node (lf 8523341879) (lf 7527055302971760164908) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 16845488142) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 738671706507608084) (lf 3514795) (lf 3514795))) (node (node (lf 125906229469349) (lf 918828887084204048) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638077577) (lf 105564793733166) (lf 15638077577) (lf 15638077577)) (node (lf 16040943787) (lf 16846340214) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 129752439291926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 1098969576328593446) (lf 11074084997)) (node (lf 1433647) (lf 11677319198) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 9371954895824997842998) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 936823495189987336) (lf 16443662515) (lf 16443662515))) (node (node (lf 5167751181) (lf 918828887084204067) (lf 17181884534) (lf 5167751181)) (node (lf 135801968418983) (lf 95668786282536) (lf 135801968418983) (lf 135801968418983)) (node (lf 17114587351) (lf 1117015867118059604) (lf 17114587351) (lf 17114587351)) (node (lf 2089211) (lf 7231871352502177021966) (lf 2089211) (lf 2089211))) (node (node (lf 10256777044238822162438) (lf 17046986878) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 21475369016) (lf 8264961094718503436332) (lf 21475369016) (lf 21475369016)) (node (lf 7449927751) (lf 1130494776001740822) (lf 7449927751) (lf 7449927751)) (node (lf 3277077) (lf 108861583835156) (lf 3277077) (lf 3277077))) (node (node (lf 96218610196615) (lf 918833285130780688) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162629) (lf 16644423726) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 107762542116932) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227975) (lf 1153035863883120662) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764852231) (lf 107213926793232) (lf 13288128568) (lf 4764852231)) (node (lf 1071952929991475342) (lf 12214255646) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 1117009268706017344) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641074869) (lf 91268860657676) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9961448974183116652550) (lf 136351119335470) (lf 1153030369411907652) (lf 9961448974183116652550)) (node (lf 1405154423445291048) (lf 1116992774420742184) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 942183) (lf 698136016694919176) (lf 942183) (lf 942183)) (node (lf 141304358887615) (lf 135249460641806) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1269899) (lf 1144037463741677664) (lf 1269899) (lf 1269899)) (node (lf 11953940561512599404548) (lf 1117004869317263404) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 11141341222) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 1153030366190682132) (lf 3522847) (lf 3522847))) (node (node (lf 31338833174537) (lf 954868679756480528) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629957) (lf 7896026217641687826484) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 1130534363923857512) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211609) (lf 107763145932836) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 9002893903664964468772) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 136354475016208) (lf 3154485291) (lf 3154485291)) (node (lf 16175079633) (lf 1117009267900710964) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 90169080578056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1188972292932182022) (lf 16644595728) (lf 129755660517446) (lf 1188972292932182022)) (node (lf 11363446580124630417428) (lf 1144026463994478622) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1827037) (lf 8265105227498765598796) (lf 1827037) (lf 1827037)) (node (lf 140204444672231) (lf 1153035863212032012) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10134659219) (lf 918839882200670272) (lf 1153056758496673872) (lf 10134659219)) (node (lf 9224227824150015983770) (lf 8855392010868080934952) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 1130484879725854732) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 9076870019049658892302) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 819747494782369808) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 1144050656337707052) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803241) (lf 16846028880) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391797) (lf 91269531746326) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3359091) (lf 114360350015526) (lf 872488965)) (node (lf 95119232770189) (lf 783720896249823262) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 123157516910646) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818464107210014928) (lf 129751499767816) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13624270987) (lf 774711505823563816) (lf 2097240) (lf 13624270987)) (node (lf 1499191) (lf 136354475016222) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 16644751446) (lf 15101305037) (lf 15101305037)) (node (lf 9150697582724241866934) (lf 7674521152677973508110) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575607) (lf 8264925065921484406828) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 10403086356) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 8560027921910960783380) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 1144008871808172048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127556637982856) (lf 8855301942174068244526) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584194667) (lf 138001863180344) (lf 7584194667) (lf 7584194667)) (node (lf 3473729) (lf 17181098006) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 8707745999584586399782) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 1080959575597105182) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 7822338327135587500096) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 9003056017858387312648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 94567463469188) (lf 11544059948) (lf 108857557303352) (lf 94567463469188)) (node (lf 135802505322647) (lf 9371729708147047514152) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556818512) (lf 1144050659022061652) (lf 193520556818512) (lf 193520556818512)) (node (lf 3113076) (lf 8560036925811680657422) (lf 3113076) (lf 3113076))) (node (node (lf 12282159239) (lf 963886881576763476) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 7527136367765052981292) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 137998776074262) (lf 6912794663) (lf 6912794663)) (node (lf 3326231) (lf 129752305074196) (lf 3326231) (lf 3326231))) (node (node (lf 127004935774343) (lf 136351521865744) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124497688531386380) (lf 1117009267498057774) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507057627309) (lf 1130537660042870852) (lf 132507057627309) (lf 132507057627309)) (node (lf 3244363) (lf 1098960780235833366) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 100066497314832) (lf 15972810808) (lf 9597689991)) (node (lf 1466419) (lf 136351656099870) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 9371909865326282195008) (lf 135804653068439) (lf 135804653068439)) (node (lf 1117027414004367540) (lf 114358605185036) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 11678113930) (lf 12080930868) (lf 1062957271447437380) (lf 11678113930)) (node (lf 172627486720042) (lf 8265006128515753967656) (lf 172627486720042) (lf 172627486720042)) (node (lf 106994141370981130044981282) (lf 10402988040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099197104318) (lf 1071934784022183950) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2326540) (lf 92361661333520) (lf 2326540) (lf 2326540)) (node (lf 15369609413) (lf 123156845821996) (lf 15369609413) (lf 15369609413)) (node (lf 1621353597059760168) (lf 1130511269750145062) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3309861) (lf 1044916484390453268) (lf 3309861) (lf 3309861))) (node (node (lf 57728185999397) (lf 13690830864) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 7822284277342989189172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666995246) (lf 140754334613612) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3359067) (lf 127554355527716) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 8560181053094384680996) (lf 1335429)) (node (lf 15772000427) (lf 139654620758032) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 1117024661063729204) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662138960) (lf 9002749773083725561864) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11342520453) (lf 100066497314846) (lf 13959364688) (lf 11342520453)) (node (lf 99517816152213) (lf 16107044894) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810587) (lf 8855446073854818779212) (lf 1810587) (lf 1810587)) (node (lf 136905775440055) (lf 1153055654421626892) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14161207443) (lf 13690830915) (lf 140753326932056) (lf 14161207443)) (node (lf 105565801316524) (lf 9371909852132142661672) (lf 105565801316524) (lf 105565801316524)) (node (lf 7047258149) (lf 1130511268005314572) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 6124994653782087483412) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044227608610) (lf 954855485616750608) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15637995717) (lf 100067235512366) (lf 15637995717) (lf 15637995717)) (node (lf 1925227) (lf 16846225512) (lf 1925227) (lf 1925227)) (node (lf 3211577) (lf 8560036930209727168534) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1409392645) (lf 3162487) (lf 130853024677926) (lf 1409392645)) (node (lf 130303739076749) (lf 11543085086) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623764) (lf 8265096208204882935862) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153054011731804368) (lf 17180983304) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1140957195) (lf 954870334661230632) (lf 17181769832) (lf 1140957195)) (node (lf 65424767508503) (lf 139654620758046) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510338135) (lf 139653010145376) (lf 6510338135) (lf 6510338135)) (node (lf 136905775554793) (lf 7231862345302922264590) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114325175) (lf 98967589650476) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 1130511268542185492) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 7305658332095684329492) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 11677319184) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 8265060175009817395246) (lf 15772262603) (lf 15772262603)) (node (lf 7584194637) (lf 16845045816) (lf 7584194637) (lf 7584194637)) (node (lf 3178821) (lf 8707745990788493377558) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 1153035864956862502) (lf 7231862348606289805445)) (node (lf 131403384971431) (lf 12080021534) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106488855) (lf 1117004870659440704) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 9076437672385918910476) (lf 7852564533) (lf 7852564533))) (node (node (lf 112161729912964) (lf 136350984929315) (lf 1062963868517138488) (lf 112161729912964)) (node (lf 1107989974220161174) (lf 7822230227550390878248) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17248821471) (lf 1117024663345430614) (lf 17248821471) (lf 17248821471)) (node (lf 1720444884563640414) (lf 9529917454) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118209782145159) (lf 136353669611587) (lf 118209782145159) (lf 118209782145159)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1130531059885998102) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 17181081620) (lf 3473693) (lf 3473693))) (node (node (lf 8486322024707362447522) (lf 12214255632) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 112713566560397) (lf 1117010367009701934) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 138001997561926) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3244369) (lf 9076897045045469675542) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134610055) (lf 112163272884240) (lf 108864805060676) (lf 10134610055)) (node (lf 12148170899) (lf 954868679756480542) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 9372026958916594040896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 130851279847436) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 1080962877555081268) (lf 1153035867104346182) (lf 44531361898509)) (node (lf 1548443) (lf 7822338313941447966760) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 1130512367248523272) (lf 1876163) (lf 1876163)) (node (lf 141304358969537) (lf 891790797451083790) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1288081174635470870) (lf 100059182252048) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 15369543813) (lf 8265096202707324796972) (lf 15369543813) (lf 15369543813)) (node (lf 16175145191) (lf 137999850078246) (lf 16175145191) (lf 16175145191)) (node (lf 3260711) (lf 140747421188116) (lf 3260711) (lf 3260711))) (node (node (lf 10920940888539839889416) (lf 136353132675088) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8707854109071898083468) (lf 9371810779537410097204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 9076428662987640897544) (lf 132507192058031) (lf 132507192058031)) (node (lf 3318163) (lf 135250937036836) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 140748494929956) (lf 1335431)) (node (lf 1417261) (lf 864783491727163422) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 8265006136212335362102) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 747672310840082440) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1006739467) (lf 1597470) (lf 134154378182736) (lf 1006739467)) (node (lf 134702859460773) (lf 1080980466318344222) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826971) (lf 9372026965513663807564) (lf 1826971) (lf 1826971)) (node (lf 135805995245751) (lf 7305577264003856629774) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3556941843) (lf 963882476215304227) (lf 3556941843) (lf 3556941843)) (node (lf 4362592287) (lf 1117024660258422824) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 137998105247756) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 8707538824106122330132) (lf 3326211) (lf 3326211))) (node (node (lf 99517413531813) (lf 783720896249823248) (lf 99517413531813) (lf 99517413531813)) (node (lf 15637995657) (lf 8855256906177794457646) (lf 15637995657) (lf 15637995657)) (node (lf 16040960235) (lf 16846274670) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 108861718052886) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 882796790993584166) (lf 4630683653)) (node (lf 1062944631225090188) (lf 136350984929310) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 8855401025763917086774) (lf 121510330671253) (lf 121510330671253)) (node (lf 7718199347) (lf 1062924286098341896) (lf 7718199347) (lf 7718199347))) (node (node (lf 5167521805) (lf 783720896249823267) (lf 17181802604) (lf 5167521805)) (node (lf 93694038668630720082395158) (lf 8855211866882985787432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6376054815) (lf 8855401042256591503444) (lf 6376054815) (lf 6376054815)) (node (lf 140754200477940) (lf 8781388847497343172622) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 47830836371475) (lf 16107724912) (lf 47830836371475) (lf 47830836371475)) (node (lf 175926223028280) (lf 7084369473998944649260) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986815079) (lf 1130537656821645332) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 8707610881700160389140) (lf 3408145) (lf 3408145))) (node (node (lf 88859811084653856798556166) (lf 136351119163408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 116559910174766) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 17181925432) (lf 7315693613) (lf 7315693613)) (node (lf 3293509) (lf 8560181045397803286550) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 16644333635) (lf 140748629147686) (lf 2617319431)) (node (lf 131403384938639) (lf 136351521865758) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 123158187999296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641320629) (lf 7674521151578461880332) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 25839664226311) (lf 918829986596020270) (lf 130849266401336) (lf 25839664226311)) (node (lf 35737953558581) (lf 7527091329569755938856) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564942032) (lf 9372026976508780085344) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 14093884494345342271550) (lf 9530179598) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1237129) (lf 136353804738646) (lf 1237129) (lf 1237129)) (node (lf 1728707) (lf 7822338316140471222316) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 11007123492) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 7674728321559367811092) (lf 3408159) (lf 3408159))) (node (node (lf 1384489) (lf 136351656099856) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 9371954891426951331886) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 138004547862616) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 7305658340891777351716) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355901063) (lf 116553869975568) (lf 129755526299716) (lf 13355901063)) (node (lf 16308920467) (lf 136352327270430) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348821) (lf 123158993305676) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 936825693676175372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10035389073414974177288) (lf 864791194952532022) (lf 9003056051943247773766) (lf 10035389073414974177288)) (node (lf 1564827) (lf 9371864816135868874792) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 1130531058946473992) (lf 1892547) (lf 1892547)) (node (lf 141303956250817) (lf 9076734911060837531662) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1335331) (lf 116553869934608) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8855401020266358947884) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 140754334040102) (lf 15638257833) (lf 15638257833)) (node (lf 3457321) (lf 1153055654958497812) (lf 3457321) (lf 3457321))) (node (node (lf 128104447385737) (lf 15033171984) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843418129) (lf 8855355988668131672116) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788374758) (lf 8781289765007005958152) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3490145) (lf 90165859516452) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286727) (lf 3228003) (lf 8560172045895129923620) (lf 286727)) (node (lf 127554691580040) (lf 136353669611536) (lf 127554691580040) (lf 127554691580040)) (node (lf 15101206733) (lf 16644472884) (lf 15101206733) (lf 15101206733)) (node (lf 1144045712696983726) (lf 82472499068936) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1188959098322862084) (lf 131954482479120) (lf 114362497499206) (lf 1188959098322862084)) (node (lf 64325255864357) (lf 1008918473160097822) (lf 64325255864357) (lf 64325255864357)) (node (lf 189122443157588) (lf 8855392030659290234956) (lf 189122443157588) (lf 189122443157588)) (node (lf 140204444672243) (lf 936825694213242892) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1543675923) (lf 136351656206390) (lf 140751447720016) (lf 1543675923)) (node (lf 1400987) (lf 16644374568) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 140747891343368) (lf 1990851) (lf 1990851)) (node (lf 1157564758318907584) (lf 1098956382189322254) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1351843) (lf 774711497837576208) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 9371954890327439704108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 13288824902) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359023) (lf 8560027923010472411158) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3408241) (lf 11140530214) (lf 1335443)) (node (lf 1351139264859291684) (lf 1080956277062172702) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 46734814781461) (lf 8855355989767643299894) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856721) (lf 114358336749576) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476770955) (lf 16643285022) (lf 15972810840) (lf 11476770955)) (node (lf 1098977826827436180) (lf 136353803845662) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1663131) (lf 139652204838996) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363734) (lf 6124994650483552600078) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10182981059645083369476) (lf 1144026466477916236) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228243487) (lf 95669054717996) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 936833944174329870) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 7231862348601457147924) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 11543085072) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557309087940) (lf 7822284274044454305838) (lf 127557309087940) (lf 127557309087940)) (node (lf 15772246187) (lf 2097307) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 130851950936086) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 140748628885542) (lf 13221568645)) (node (lf 61026049810471) (lf 954858784151683102) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098995421161226388) (lf 1117024661197946934) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880275) (lf 9076734907762302648328) (lf 16577880275) (lf 16577880275))) (node (node (lf 81000834017446539126980612) (lf 918828892922937388) (lf 891820483057057848) (lf 81000834017446539126980612)) (node (lf 135801968418967) (lf 8264925063722461151272) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843297) (lf 9371954912317672259668) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 7305658328797149446158) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546408279781031942) (lf 17046683715) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17248559295) (lf 8855256905078282829868) (lf 17248559295) (lf 17248559295)) (node (lf 7449927719) (lf 10403102742) (lf 7449927719) (lf 7449927719)) (node (lf 3162391) (lf 114359142055956) (lf 3162391) (lf 3162391))) (node (node (lf 127005338443943) (lf 12080021520) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 139649654702126) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 138001863344196) (lf 130307900154029) (lf 130307900154029)) (node (lf 3260743) (lf 1044917583902081046) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617434119) (lf 95668450738192) (lf 13959299128) (lf 2617434119)) (node (lf 1071961176664260750) (lf 963870381587218462) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164759) (lf 9371900858127027437632) (lf 135804116164759) (lf 135804116164759)) (node (lf 134705544077493) (lf 747674509863337996) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 95667109314694) (lf 1144009973803499566) (lf 936856480538820676) (lf 95667109314694)) (node (lf 1405158271937331240) (lf 9371765736944066543656) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 843843) (lf 1130484879457419272) (lf 843843) (lf 843843)) (node (lf 9445881521099734106334) (lf 17181032462) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 19059081228) (lf 1144046257687216240) (lf 19059081228) (lf 19059081228)) (node (lf 11953940565910645915652) (lf 9371864818334892130348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621357445551800420) (lf 16845684774) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178789) (lf 936830092259754004) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999399) (lf 1080969471201902608) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793800333) (lf 8264961099116549947444) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324271) (lf 1130537662458789992) (lf 69826438324271) (lf 69826438324271)) (node (lf 3277145) (lf 108862657576996) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 9076680879959936892964) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1144037459110920208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429430988) (lf 8855446060660679245876) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856913489) (lf 7231862342004387381256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1188972292932182020) (lf 139646432731152) (lf 130855172161606) (lf 1188972292932182020)) (node (lf 11363716797751741530148) (lf 14227767326) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810643) (lf 8855401037858544992332) (lf 1810643) (lf 1810643)) (node (lf 140204444672215) (lf 1062926485121859596) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12013707411) (lf 12886237248) (lf 1062977062656868440) (lf 12013707411)) (node (lf 12953559221) (lf 1117009267095404584) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 10403020812) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 1153055654555844622) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 864783491727163408) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 98967723868206) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175145129) (lf 1269848) (lf 16175145129) (lf 16175145129)) (node (lf 3424565) (lf 7305658333195195957270) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3195253) (lf 11140792358) (lf 1409359877)) (node (lf 130303739125925) (lf 819749693805658142) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327403610133) (lf 131953610063926) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837160) (lf 130851011411976) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624500363) (lf 810740295393411107) (lf 129757942218856) (lf 13624500363)) (node (lf 31339772796967) (lf 1144037459110920222) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804045) (lf 139652339056726) (lf 14832804045) (lf 14832804045)) (node (lf 9372063017957162926262) (lf 9076473702282449567758) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12147925125) (lf 14362001443) (lf 12147925125) (lf 12147925125)) (node (lf 12953575599) (lf 8855220876281263800364) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 16845537300) (lf 15906676901) (lf 15906676901)) (node (lf 3227913) (lf 8707601874500905631764) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113757855906) (lf 819750793317302288) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127557309087880) (lf 9371810776238875213870) (lf 127557309087880) (lf 127557309087880)) (node (lf 7315742797) (lf 108862053597240) (lf 7315742797) (lf 7315742797)) (node (lf 3506497) (lf 82469278122006) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 891803991590617126) (lf 11074183301)) (node (lf 11142328842320922066958) (lf 1144009971319816222) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 65426915254355) (lf 7896125303430559924288) (lf 65426915254355) (lf 65426915254355)) (node (lf 2007157) (lf 1153055654153191432) (lf 2007157) (lf 2007157))) (node (node (lf 112159649513604) (lf 13087637548) (lf 1044943972181000248) (lf 112159649513604)) (node (lf 135801968320663) (lf 7084360464600666636328) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556769360) (lf 8855446079352376918102) (lf 193520556769360) (lf 193520556769360)) (node (lf 3113068) (lf 8781397854696597929998) (lf 3113068) (lf 3113068))) (node (node (lf 14429642887) (lf 1008922877850550356) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 105564659515436) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1130511268676403222) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 130851816718356) (lf 3375389) (lf 3375389))) (node (node (lf 100617059360903) (lf 1144013269854748688) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306155323595) (lf 9371900848231422787630) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 1130538759554515012) (lf 130307497500845) (lf 130307497500845)) (node (lf 3293515) (lf 140747555405846) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 105564055535632) (lf 16375513144) (lf 10134560903)) (node (lf 3691421747) (lf 1144014369366392862) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 8855446067257749012544) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150688575524852891828) (lf 9395961868) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11678113926) (lf 13087703092) (lf 1153049061109858372) (lf 11678113926)) (node (lf 1564861) (lf 8855301938875533361192) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 16845438984) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 1107963581578018830) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 19059081228) (lf 94560953024528) (lf 19059081228) (lf 19059081228)) (node (lf 13758931077) (lf 131952938975276) (lf 13758931077) (lf 13758931077)) (node (lf 1621357445551800360) (lf 891803996086911014) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3326245) (lf 1062930883168370708) (lf 3326245) (lf 3326245))) (node (node (lf 57727112224777) (lf 954875276826345488) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 8265006135112823734324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735787) (lf 140753864188020) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391835) (lf 129753378816036) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 9002902910864219226148) (lf 1597573)) (node (lf 11745452171) (lf 783718697226534942) (lf 11745452171) (lf 11745452171)) (node (lf 16309199059) (lf 9372026952319524274228) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792527921232) (lf 91268592222216) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1122437) (lf 112163272884254) (lf 127557308317776) (lf 1122437)) (node (lf 134702322573477) (lf 2031646) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827027) (lf 1117015866581188684) (lf 1827027) (lf 1827027)) (node (lf 136905775308983) (lf 6051198666989325418510) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14161436819) (lf 13691805772) (lf 1108019656671527000) (lf 14161436819)) (node (lf 1564735) (lf 8855446054063609479208) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 936833944040112140) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 82473304375316) (lf 3285391) (lf 3285391))) (node (node (lf 88255274378863047984037892) (lf 1080956277062172688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277897) (lf 7822239238048180518958) (lf 13356277897) (lf 13356277897)) (node (lf 7449976939) (lf 15838961772) (lf 7449976939) (lf 7449976939)) (node (lf 3277113) (lf 8707610882799672016918) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 134151559610406) (lf 2483134469)) (node (lf 130304812884109) (lf 963864884028997662) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704470319301) (lf 8855392018564662329398) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153054011597586640) (lf 882780298319167496) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5167489035) (lf 963877533915988008) (lf 130857722298476) (lf 5167489035)) (node (lf 30239992635415) (lf 6715389554328785485864) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523620447) (lf 16644964464) (lf 8523620447) (lf 8523620447)) (node (lf 141303956300009) (lf 7305649321597894688782) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 954862087049461892) (lf 15033983072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325167) (lf 7822230229749414133804) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041038983332) (lf 137998642118676) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178765) (lf 7674593213570546450452) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 954858784151683088) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 8855355985369596788782) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 138004279394360) (lf 7584194605) (lf 7584194605)) (node (lf 3195205) (lf 1153029266813255702) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1044926379995103270) (lf 1105927)) (node (lf 131403384971407) (lf 963869282075574302) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254295) (lf 9371864829330008408128) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 81373255860236) (lf 7852433461) (lf 7852433461))) (node (node (lf 1171471) (lf 136350985904172) (lf 140751447654456) (lf 1171471)) (node (lf 1107986125593821334) (lf 8264952085320225423400) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305041) (lf 9372026971011221946454) (lf 15101305041) (lf 15101305041)) (node (lf 1720444884563640382) (lf 107761669537806) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963870385950048390) (lf 136353670520916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1614019) (lf 1116998272247398444) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 1130537656955863062) (lf 16577847527) (lf 16577847527)) (node (lf 3490077) (lf 891794094777892884) (lf 3490077) (lf 3490077))) (node (node (lf 8486285992611741450374) (lf 954863182198259728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130305886871693) (lf 9371909855430677545006) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218401956012) (lf 1130531063107223622) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3342673) (lf 1153055655092715542) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208351879) (lf 286736) (lf 114362363281476) (lf 11208351879)) (node (lf 16308936883) (lf 963875879145439262) (lf 16308936883) (lf 16308936883)) (node (lf 1108003719927611542) (lf 1144050657679884352) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975260759) (lf 134149814779916) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 44531361898505) (lf 136351522775092) (lf 1044943972181147718) (lf 44531361898505)) (node (lf 2056381) (lf 8265060171711282511912) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 936833943771676680) (lf 1876131) (lf 1876131)) (node (lf 141304358904033) (lf 8560181040999756775438) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1288081174635470862) (lf 105557411479568) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 125908377247941) (lf 1117009267363840044) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789404841) (lf 1130531060959739942) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 9003056024455457079316) (lf 3309863) (lf 3309863))) (node (node (lf 92919941079177) (lf 1144026463994478608) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 112162266251316) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 6051171642093026263048) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375457) (lf 17181212708) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 8707908128071660404772) (lf 1597575)) (node (lf 59926403964965) (lf 918826688060915742) (lf 59926403964965) (lf 59926403964965)) (node (lf 16309182611) (lf 8855301946572114755638) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363561) (lf 9002758780282980319240) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2885787659) (lf 123151745048606) (lf 135253889826896) (lf 2885787659)) (node (lf 134702322458773) (lf 136353669611550) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 1144050658485190732) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 666610816082149390) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5704425491) (lf 1080976068271767587) (lf 5704425491) (lf 5704425491)) (node (lf 8523358271) (lf 9372026945722454507560) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 1130537656284774412) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 9002686729286012026900) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 810742494416699408) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638077637) (lf 1116992774823395374) (lf 15638077637) (lf 15638077637)) (node (lf 15906726091) (lf 16375832692) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 114359276273686) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 891803990382542886) (lf 4630814725)) (node (lf 1062952877763674252) (lf 1144008871808172062) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470204565) (lf 9371909859828724056118) (lf 134704470204565) (lf 134704470204565)) (node (lf 13651122103080490516530) (lf 1098953083654176776) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 42334217707533) (lf 783720904101576748) (lf 135255903092846) (lf 42334217707533)) (node (lf 93696104730989123407855654) (lf 1116987276862521384) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523603999) (lf 1117010369559838804) (lf 8523603999) (lf 8523603999)) (node (lf 136905708437736) (lf 9076536752677232869390) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 47830836371463) (lf 2031779) (lf 47830836371463) (lf 47830836371463)) (node (lf 175926223028280) (lf 7527091331768779194412) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274567) (lf 1130538756333289492) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 9002758786880050085908) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120682653817520134) (lf 1144009971319816208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 117659421818926) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 1130512371275055172) (lf 7315497005) (lf 7315497005)) (node (lf 3342661) (lf 8707754997987748134934) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 92369915805712) (lf 8781695105466144456742) (lf 4764803079)) (node (lf 131404458745999) (lf 1144013269854748702) (lf 131404458745999) (lf 131404458745999)) (node (lf 103366625961301253300994070) (lf 131954281152576) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 90169349013516) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 25840603766799) (lf 11677491246) (lf 17180590136) (lf 25840603766799)) (node (lf 31339772813353) (lf 100066832859176) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 1144050659827368032) (lf 843877) (lf 843877)) (node (lf 141304358953199) (lf 127552879132686) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1220745) (lf 1144031964036055126) (lf 1220745) (lf 1220745)) (node (lf 1613893) (lf 7896125292435443646508) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 16845668388) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 891794095985967124) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174565) (lf 1144014369366392848) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960662733) (lf 1117024660661076014) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826572574827) (lf 138005219033176) (lf 69826572574827) (lf 69826572574827)) (node (lf 3490135) (lf 747687704002871332) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13356032135) (lf 116561319460880) (lf 130855037943876) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 1144019866924613662) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549291054346977364) (lf 131955086458956) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 13798732086116386390102) (lf 1062926485121597452) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1225023080250851340) (lf 963870386754863158) (lf 9076897071433748742214) (lf 1225023080250851340)) (node (lf 2056383) (lf 116559507521576) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 1130533257969762312) (lf 1892515) (lf 1892515)) (node (lf 141303956119745) (lf 1153035863346249742) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 303139) (lf 123151745007632) (lf 303139) (lf 303139)) (node (lf 1468229559387742274) (lf 1117010366875484204) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 136905372803301) (lf 1269816) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162411) (lf 6125057705276382412822) (lf 3162411) (lf 3162411))) (node (node (lf 92919873962120) (lf 16107044880) (lf 92919873962120) (lf 92919873962120)) (node (lf 62128917192721) (lf 1117004869854134324) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017710) (lf 9076437670186895654920) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3514795) (lf 1044925280483213348) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p35198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471407683931d89200e40186e301f201748f9902ca3eb14b41f2837aa3e7017477cc3932051200e37180f9010a0164041815910063b6c83b8f47212a3be41ca90969deb00140008ef48e8721043a14ef984ba426c83382ad00ae06242b081d9048a1594104853500a63be28cdc0530a6a0f94119837b036a12ac7dcc30f02f53be66c58d8d06b2015c1c891e3089a11ac2378465213e12a42f5909907ca0dec211843b090642743f482890a2218e432c88338e3620ca401c6e3010a200a77bc56d03323b1c408480380b2200c40fc3931dad200e02b8561048a0d6402c825d22ca0e648f18391072611ac23784651b0a41fc83d90830952135c2f5907d07be103c31490848bd7150c00480070a1e182c2cb856d101e1c34401881f09da19e42f54e9d8fea1ef274cc55907211b8e37182ad01f2016c02e805f00ae3a6474e8fb9238a3e4274ec0f900be056484380f900ba016402b91c51d92414c79b80e70042055c22691a09d331b8c156805b00be3a647ce82ad0dc63a6402d805d00ae47147c64e9982b23a640768e9c9deb049c8cd84829d9b1f94763c8410ed13a76042805d00be016402b8ec71dea3a740c481db085a156c2aa8ef923d63bda74cc057238a0d64042805d00b2015c0048001073203b47658e991d9a10b428991eb06ce3b3c3db85590e220e443f2844d090546fe087830c8edf14ec2898007000246fc2b680bf102e065c38fc71f0edd02c60b280b0a3e310b48f5c0090002144c29d91ea8dc70ab437191c981f247228f7c51323d715b48c88366a34310b405e91a0a3930d7c02d805d00be020c02b80090002421c7cf902d06b205640c485611e8e42541c881d9085a0ec422681f91fd21484241919d06cd1b8e371805b239205ec26d8faca3cf204c8f2c8230fcd474e322827ea3930ab402f81592392136c26b84d32126021402e805900ae0d641cc91bb02ae0e44010856101d23b028ddc44d08de119405e805722ca474c8dd84a923ca478e05680e8a3ab0a2460651d39e96428c21691a0a39305ec371c0b3010a03e48e980bb017a1b8a8ddd1df1b4945968c78d228eb70c3425484af0e021afc14b85330c8a19c2394c19f00511b8e02c805f00b605e41af82ad00ba020c02b86e30e520c441088239030e1d6c8f3840e8e5305e45198b6102e247b48d546e380be0cbc1af82ad00ba020c02b87290622084411c818706961b8c3add087205a15848dd46e386be016c02e805f00b2020c02b86e30eb63e74754839904ba3e8c8df8fa68eb7084411c81870eb64592371d175079e171c2e785cd042208e40c38d651ace40ac131830d06b215642fe86e30a1609dc8e4516583b215542b083ac8eb745d42e385cf042208e40c391e30eb6071c36391d51b111d6e8ba83cf042208e40c3916523c6067c0e381f9075a0d641c8814b08d600a40b291c88e53016c02c8179146a05c43ad87290fee47ac8f6c4b916d9475e8eb875aa3d713345b651e98bba099a8ddd1bb0761479e197831122ea18a41a551aba3561d6a8f2d1df1dc9478e1038399205547862ce85fca3bf14f48c951dd8d8a076c2ad855f0ddd476e2af81d8a3b306240ed51d3a3a60c8c18c8a72a3af214c3fb4131825604c401451d381760c8c19291d3153147561ac850aa3a70c8c18b8a3506220d2c37a8a96a3a3084413351cf895e110a8e6c55d23970d641c851a9a35213328e4c21122ea0c341ef84a90c96045c13f51c786b215841c851c5831215840ed51c38f6e21043ca51c1895a101c1f646138bba184a8dfc53b232546f63dd874590461d1240dc837103546ee0fc81d8a373190433451b7895a0fb28dad19d0901466e8cd8742a36700240008487233a0d8a8d8c8410f6d46be2b081d8a35b45a43fc51ab8e521fdc26651a9a2921fe23efc7ff0fbd469e3de87f50ed946961889174a34716441d851a1801200041b1919f890646763db919b90821f928ccc78f107a1d4a8cbc7f90ea31c843a8816aa32b164436046e98d8a1ba28c9c0090002144c1b2856d23231edc4208810a31f0594074518d8b3a174a8c5c78f107a21228c4c21104c5461e10885cf034208ea8c2c4ef0d51460e27d85010bf9460627784f10bf945fe392884ca2fb02cc2d591749053155c35447238e4620a28bdc851108545e616d830104d545de0c5818d061945d6108823ea2e71dc441f87b4a2e30edc254516f80ea03a28b6c7230e7e03fa8b5c7a922d3211c3a85167a2a60cfa8b2c313042206748b183e304751dfe386877f041d458e0ce831304711e363d488470f1945861ad835d095111862098460a2bf032c0d38240a2bb046c3278444a2b716dc11451598b6e1b3a8abc27322ab0844189830ca2a745243d44605907e1dc2301c60309f21812076c0ed003203ba3d8c33f0e4f1c9c3d851518e1a200c276478990561e228a7c337065e1c0a3c3c8530f0d04360868028a29b1054222514b8c261b3c4139149908e21128a3c06d01d1451618e9143868645060bb913f8f4e44f6429875aa27705dc89cc8570ec71ffc3b1485190a6214289bc2f105a544d6189823aa2670d0c898c85110a61e9a897c4b9152d44b61a1912b817644a63d7912782da1c963928756a24b02ec891c16d01fe44863a888470e79447e88f8b65017a26aa88fc0bb018a27d288ec4b9063a05d288dc3b507d5) (ReplayFast.packedGroup 6 0x212c3c2c82b0f09491e29f856ca48b14d40da5243887212a2920c0a5019948fe320866aa47b181c318523b86660b4291cc509005148de27784f10bfd48d629683e90bb548ce1ff83fd18f9440688291010c16440a918c7a5102d065e0bf80370446065a917c641244148b605280e68d5f126c18646ab8d5613ec357522ba132426c3059096a45306240edc55f03b5489e19791d0a44b0d5c25584ad06f5488e42c87a385da1ecc3d14791907a1e42910c5570dbe1aa290fc23b0486084c067521d814a033a90dc165019d486620b864c905f21044175217814a03a290ac18b042600a2901c05f2405484e15981bea4230074285520f8a9a0e0e1a88382a41b09cc186520b8312156c28552098c0a1caa3b4c769240f210439652058c0a203a901c3510706480604487c18f8220fc39551ff842209828fec3ff13251f6e41e87daa3f7142c3638647095147e62a78592908b0c6c19f4721908a1c848f8c7f909950d961a7836486ff0d441bf51ef907e1f028f5c495094e0fb28efc17f032d474e14b866aa3771b1c8dd51c9869e144c1b251c38c02084418651bb8c8612a28d9c2850a2a00ec0cc47938a2615b23b8c2e50ee220fc3c940d5842202ac07340d181a2004406a4f4f9e9e132a8d0c4af06d60fb28cdc6c5098a1a8c37551938b16102431b516586360d0a841c5bf0d9d40d62668f4f86861ff43ff87ae9df30cc43764ec5899610bc0b547118042006c074470f801a1c4438747978b460eea1c8c07d07211dbe36286870dd6125c3264717899a1c3636d86e390a21fda1c8c35908de15741c845eb866e1bba075c515032d001e02d805f000e03ac7ce40ef866a1ba2075c00701f2016c7cf800700b601747c680eb000e016c7d3800700b60164754805704ba03ba270c2d508ea09cc20a813681d715841ac800700b6016402b8ea907320e441c98fa3089a3e847cd84e101d60044010800700b602147d191f11e2e14ec004876f084610ac7c08fa9053e04da270c00700b60164754808504a6096429d8d491a8e06248c980090ede46841e5842b1f023c5c7d28fa9009e0a7c29581b3036a070c119830d021e474a003c0f900be1b8c84386e300ba017c003902a887710dc21d84a888db131c0bd40078dc6017c02c80071db10f662aa81d8800f017c37180071b12361c02b83d901da03a412c802102ae0b0c186846d02f6136c849446d8692424a1ecc0ab04a6039a003c44d0dc617ac042805f02b205447a29089234241d4076825904a6097402b80e923c600441cf805f211e41947a28d891b0e062404180572116001c7f3853507b22b940ec81b10366157c8aa82970d7d0f6629a908f211614ec84490651b12361c2268189038e3b141ec84d308da42447a787930f2e1c3438b883510261a0c270856c9d8b0d5c20d84150a163b141bd4ec98a4a164a74cc02101d10026004800123dd207e13d830c900712bc1f847e78cca1afa3ccd1ab02e51e5613982d28dc70564371835901f2021402e8057205a3ccc8178ef9085a0e6481891eb234240d42268e988e373b1c3ca46e38ac2207c37180f9100641dc02c8edb0ac206242f580850106015c8e281d904ba094c12c83950412014c84a9097213614ec6c58d8d06b20e448f1844d08d611bc23284a90e361824318856f23ea204c211875b8e2e1f9c241471b9b1a362c25486ef2142136484a90671d920bc438380530a6a0cec0bc834b05ce1d6c3cc837b0e36108c3f484829d93425c84d8d8b1b1a0c348cd90990c16311c360834909b21c1a401c0f900b21b8c76d80ed01f201643718edb1b1636340c485eb010a020c12982592106070c1619067061a0d7c0ac8f47212a10b41d888031fd214a47648281035e08cc188817b2132131c1e591b29d9300140008ec905c9420e37191c8903f0d6402b881ea0fb15847a9c359103f05441c848038a420024000842d050a0d9c8e182e48ddf1b1437746e380b21b8c40f80590dc615841ac805707223b74226815923423a6a371c56106b217ac042805900ae03b48f19165072209741c9846b08de1194371908320fe361425484d7073241ec2a190631006103c304856f10261c5c3cb8f4f85ce3d3619d817a9007135c1ef907d02f6182c19d856f05ce204c41187968dc7015c2b08359072203b412e846f08d611341cc808500b205648dd84d710061b8c85391a11e9d200e7a591a121451b8e29d86e323260ef41e5840f214a18a485646e38dc6477c1de83cb2342103c7a686291ea91b8e8f88f528bd703e402d805f0dc617ac7ce805b1f3e016c1c98f9a8bd703e402f8803210e017402f88030bd640aa8fbc357030e014c01451f3882a12a277bc297053a0c322f5c80300be01642f580ed1db117ae401805f00b217ac76c4007850a001a2f5c25d048a17aa764c1270e861e52762c3db0b51001e00380010a76145477b45eb80be200c3719075211e0ab4042805701d2478c008802102ae0e7c226805f21120d5c6c48d87055a020c02b908b0a763b141ec84d308da42442f5908d0a5a0f6c207837b0c12108c2b791e709050f661ec84a89d8b0d5c2338415212217ac846852d07b60dea1ecc44d06ae062424784d707b211c4207855f0c1207642b78209102614d438b837b0fce108c24148038dc60ab407c805d00b2015c40191c51d8a03b47644ec5855a)) (q (ReplayFast.packedGroup 6 0x150479252e9895a0faa96ec12d02314a66288856c905b00e4416527f8a3a0d9a41ec83d1fc549f680c845720451ce67f584571fe9039639c80e4a4cf1f1c15592a2907b0ac441e525f8152033a792cff91e4a3ffc9778ffca4ab06242ad81d90052477613c81189047208c7f147398e721c4a8d7c443093e0fb22b8c7d50f7115be2b884df0add45e61db80b0a26f0ccc8bc4853878e0d92423c0f51cbd20fe89e81748faf1de43eb483da41e49dc9224837a26e0d2a416c3c7239120ae36186410d81208e7f681e71fb120362ad81d690171d14006480980d649fa403d16125d11ffe2a092548ffb151493e477180ba1dc23fac06b235d1fce0c491dc8d070acc34147f186ae499a3f7c35124bd03ae0bf80ea832b05fc0ca419b82fe066a0ccc17f03310d861a7836086c70d3c1b14369869e0da20e0c181038106f60c081bc870f0d441c347b38d664b723b2c7b30ec91d663d987588e831ecc3a047a18ffe1e823d2c7ff0ff91c763d2871c8f371e943cd47358f4a1cd23c0c7f50f011c663fa87188fd31fd43f447c98fea1f223bec82b0ef91cfe415873e8f1f20f43c7479f908e1e7a38ac8470e291f4e42387d28c7f214c31f47cd90a61f32138c82304e11e2e41b878a8fab20dc3ea470b907e1c2a31fc82d0c7d13b640684ec8fdb202c27647d1901213b23e7c80709d9122e3f9848a8f9b1fb424547a18fe2122a3cfc7ef09150ece3e883b28f171f341d947818f9e0eca176c7a105d91c563cf82ec84e31e2c138420f8f02083a006c71500191c4e389800c8e171c2c00647198e32003238ec71d001949ae295926aa503019494c524580d64a0290cc1872489146e3639218832f146c0cb520f80d6483a3cbc35b0f2d46ce0f691b29df31b1477c51f586ae47d208cc16302311936363864c8dcf1b1437346eb8d8a1baa376c6c50dd9075e0c481d683ab06240ea43bb86b60eea0dac187036906ce0c381b2835f061c0d741b1830e06c20e9c18903a50dee1ab837a8b531b242d4427f831a09fa210c35d084106b60c381aca3b701ec8ed519b866a466a8e2c07f23894bfe18082fb05a5481620a84708487190435841bf8a82060490281be847b08f41798242a5fb1a5c35f52fb81c2050a97cc60b0acd494e033818125461d2c92952f7807a49928abc33322ad1d5e3ab82ed0ffe1e823bcc7a50ef14aa60f392a8a5eb0edc1f852e18aae4b82979c4c50bd54bc62ce850aa5df00f43c9919124c94816902856ca3b7062416791da8e9b1d340a25265869e144c93252ed8066022a975d16b06790e161a88384a5d346ec254811508414b9e0108136a5cb04442545243887a490a1b3c34f06cd4b8e0c081bea55306042a092a8a4fb060494c824b24f94b8636f86a6a5bf03cc04441db80f6062416781daa5bb14ac8dc52478a22491a96dc02f01150e1622a8384a5b302a425452d780f2472a96ac59d0dbe17f2969c59f09514b4603f91c6a59f14ac966c59d0ba148c69188734a53711a494d52cb80f2485a3bac0670ee9210625784448d07079402e854b0d051c5e25b87169033210440c52c98a3a10c432c477183ca0acc3b8808e904320dc41052c7804203c23cec8530f3a0bb2962c107258710b401e8126a5830c4c15447c58f8a4a628d7c455235d4afe2ce86190ba94af61448431024d0e061a88380a56b140430051af86a207942a692b505624a0241cc189235d1a0e04786390d0620e43bc444b8d2e0b5a1ecc18907b1111e223848f08954a9e03592a6a5770c4411c52b9820e10b40a284830e9b1d343d287eaa56f1a5c23b52b5a4ee0e123e2c0e50e721f12959c49f093211c2958c30104c14abe1798260a55b00f4216810706ce4aae0a287b50e8f20fc3a352a9856206fa419c7c910661a0a953d27b24ee023e0c0808e8f6f1edc21688410fca121a952c5970b814a8e0838144a54313f427f8028a4ef49dc3e4529f8f6e2104396808aa53b0f9c1ea84a8a537118c25452998a8a0e0a94bc049019d4a5642087b708f14a4e2fe92918d0e142a947c05f24f54a3616282cb06194a2e30c928890731e9441d48059082201427648338fea20e20ecc18903b11ef641987bc906b20fc41a521383020174047c54b242502360468001011d4a262ce8600a50f18648f05285a2d21d72903c21906191a1690387b68d031a142728680a50700cc23c5281830215340df527f86a206042a681bf070a0ab422686aca4fb1f2493b81bca4f70d442a48453070949e60288160902f205c3bc52778fea1dda93ac49907d549ce2ab86df244249c628085fea4df143c2b6526d8ada0e0c8f7880ea4d7174c280866888f30d3c28e842b06cd11de23b849708f149a620a8474a4cf1904298850aa4cb10b41b35261a4c20512931c0492439495e15d9256902f1e9440b8568a4c30aac3e3525f8a92116c1c2525da48e017c92dc8150e67022c16cc7f50e650b5e16b82f905b146ce0bf91b2a4b319a413b85daa4af0604929525583020acc0f381bf240a15ba39cc8370e71494e2a08067037d1dd60c08107056206fc0a2874b8eea0aae411874a854f0aac17882a6a4a31b64927d13902e946be03f91ae81df1a44077524d830e012c0d64673863a12e47a7466d9ce239b43078e748bb719cc279866c8baf176c27885d6a497101c25683f4a49302fc84185bf0452) (q (ReplayFast.packedGroup 6 0x170c2e4850aa8230d741ac84728f5714b42958440857b0c6415e83410f231e443d5540f8d92168c254540d83160624130540b826a1994223540988120dbc1d85407896e1e7aa02c41508854f9614f93e4a807085c133540186ae0d6c1f553ff87620ea42a991caa7fb070c91d82070602187c13153fba7d24fe68d684caa7ef4fa49fad1ad09991d063a08800a7e715d49f8c389074d4fbe24f849908e94fb60bb93eba3ae132a9f4c0bb02d94f9e2cf83baa7cb14cc0da53e38b1a1b029f0c1c503fd09a634784c50dd5099613482fb04c94f7e0e182d6a7bb1bdc9edc5f727a14f0635193c0a7b3070c9ebd2ff04c54f5629481b4a7a7130c37993d1866e1bb29e7d1310db14f363c3824ca797157c0ea53c9883a04629e3c48f08e94f1603b81d2a78717949df53c182a20b529dfc32b097e1b6a9dec52f03614e1e08d9386a4e313ec93853bb82224ee63238420a76f19249b251e981ae47a29dac6910dd5462e32b918aa7671bc42fb80eea763130c37753af839e48ea9d6c5cb0b8a142a9d5c64f0d994ea618f86d8908b0b8c42253a78cae1b329d2c211066e099a9d1c5e50db54e860ce81fea73f09cc152539d89320fc28a9d1530d994e6e3d0884ca733459c366433f867e454c3675397893e0fc29cac1330889462e8c586cc8ebf1e443af539383c240c29c8c239271f14bc0d9538d8b561b3a9c5c19d05454e2620a8472a70f193c152538582360a9a9c1c07700514e06279936ea023155c808537f865644ec36c537d8b5608fa8c5d18b05214dee180823aa6f31054220448985f608ea0b7c0b302dd0f3624483cca6ef0cbc13353758cfa1b629b9c55503a91f7e3ef8856835f14cc0d75371842a17429b7c5010ba13e3e09c867505a9386e0e182609c1314a40d74e059f1e382403580691c0938267c78e1b00ce38227c7c05b00ba017c7c747c180ba153404587c1070d4db6216803d233e0d9a9b5c04503614d169a2828705c94d862929360821b01d40865369822200a29b3c54d03794d96087827ea58f01d49638156a6c71db416c876b8ed6022a9b0c54f0c3e1ae42c9535f89861baa94fc033253e11e2932c02f25b61a14932527f886249fa77bc01101563bdc0d94e9780ee3a5a9aec5410f254ad627d92b4a55b00bc956535b809606c29acc7a706854d5e00781b2a6ab191413f53538a6a014c933535183ae455c0ec534f809e14cc14f81b2a69b11ac8e5534b8a6a014c1bd479781521e5a96fc02d00b24b7a3b5c007011906663b58198a55307e49545349889a472a9a2c28726894d1e2908364a413151c01680f324114d1628f819890a7148442953438a8a00b407c9202a68304cc152533f876a16a238dc27305a90b9638d82e48ed71dac093533d8a8e017407b92098496022490481bca67701ec95453398ac2075a99bc54500be00b407c838387061f0404353358e161cdc063533386ca46442b55331807a0a140cc532f80ce0ac4971532d8a6606ca995c27306660b52994c48d08e94c9e1899174a64b052c08c532383fa011403892a8a64314a40d8530b807e148495682850f7e1c7c0cc52ad885a0d9a174c28523661c6c17452a98aaa14a4933c1d903ae06cc8ab81b09d7f14d40d94ebd85f608fa75dc53503613ae60df84550eb71d6c3e3476b8e8a1daa75bc3dd24390fd602e81e925b50fbe1f7849107e93ad601e92a89d67282c506847d140d3a962e686309d2f09744064385883e192408c4065a3de0e0a031c06300e201941c291c71d6d0e16032806301323ae41c28ebd0a8a0574752806908aa06fc3e382ab00e2057c74b8eb325460ab415a81d90abe3afa1c2ceb901320d44038855b03b20ab40af815d1d2e3a94034845525460aac3e381bf09be14fc9568ebb07463ad20dfc06907090196031930b03f601c42aa81d9055a057c0ae81bf00ca3fac7c092671e454c7e196834aa63b132c3cf87f8a6174c2c0328fe906fa0e9c023931d108e3fb47f5853f07061f1c8f791e5101e403c7f7852d07d20dec211815d263e120a933c45524ce0e0298ed30b263a3faa98fc4551f014c764fd931b88aa05747c053198c1e3fc298bc27305414c562af81d6a627037c5df530ba6163f9a988c2190a154c3e332866306f54c3621f837aa4db14fc289926ca617018c03891c6a6130b8c4e652fba5ee4ae68c8856680c7018c758520f8cca1102792c6b71fed20f68c091f880c73f640ae883d1fd23e041a8815f00c60e8c2a6920f1fca1f0c3e387cb055647943bc92fb08aa4ae4791483d9fd205740af8063037f0e747f340639046018c7c0883d1fb1018e7ec882300c63fac7f38397037e3c947f653078a9e148c30c8592a60b148c2c952fb80c606040ae815f1ffa3e1479582b1020e00f40e092fb0e1d4c0e1ff8caaa6030f148e452b9885a120a954c42d06c549f629285510d6a164a929c3350619408e8f287c6a00f49ec2299006a023460c358500f8a1e18442b3500b8a5a0dea803c7c723ca12127c1c55923953cc603392a89e4f1f343a747b78f6e4bda0dfc1bf200e408c7c3927d1e5a0aec95c41bf8a823c9c28992ef037e3c4c15d8f309e4f3e0c8078f270576115c9294f258a82402c407860502be150479292a91f064bbc789500d8956110a805c56d0ade1444289860f201a402c80892e18c821acc9704f259ffe) (ReplayFast.packedGroup 6 0x486a950c16302ca4a8228fc16302ca140c28280288333147c1458198933f267c06289c4a83b01341ee921aa7cb0c1c17a8165019e0344025823aa6c7058c0b2818900fe00a299cc4a7092a059406880cd009a0faa74ec16302ca3a726acc4bf02ed349e02794209a1701b48c74cf7828219f46ac4ce580fe4ce2671cce519c603cc07a8cf699c7338c07b8d1699cb339468580f91a4d4bc66b281e91b254afe3ac884f0d9d202e4058126a55b1a3c23847c188aa1f025ccc043060e127417e84a31a1e4ab469180f319da01bc03880731a8e09846c38d8f08e611546b28d4705fa0c0c6bf82d10562299c06f8b98a55b01b403c807700ea33b46c38d651a8e363c3fa8d7ea54313d427b8028a4f7054434b82d4a473058c0b28357008e00a2900c991018a261a74ec187008a00a257ac1f90b25246602793e4916b017c900928e9103220423e887e8ed710ac45a471f8c36155c96a419780be0e1a078c59d2415010e0cb8d0f01e2364c6c78d7f008633b401681f10ed61cb416c91b11d8e205438f835706b2360c6c3853f0f251c7e38f8d830a2611e49ae879315ea367c6b285390a76368c295864103124bc46cd471f82c605948fb89191aba00a428a81890ada15046b2404381e2364c6c78d7f1a1e0c1c17a8043030e062411c8d5d1aca080401b851503da15042b688ad1022203c06291b10e3e0d946c383971b05010e0788d931b1e35fc021816302ca00a41ab83591b06361c289815f02ba34b46a3845526d9010e02380450086360c6ae8d2d03da4c2a57ac53d0ad9246602980511aba46cc69648c782c60594283923881e3065c2538163092a059407888c700520d5c48c83ed0a06148c6d386250ba12466687816502c603c4463802906ae360c01c83591b0e140c2ca81970a460c1c17a8627123208e46ae85d50a420ef41b287bf0e6a0e946768d7f00be07ac045491986b2361c1ab8d831b1e00e428383a519da246402f859303ba07e46bf8d6511964a9c3958da30c0a47bc404491986b2361c1d28ced00be0d5c6c18d8f007205943e2808701e603a469148cb83ca022a463c197030e0bd418382390a0a148c46385d28e3f06246b2806b0a9a061c6ae81630c0a47bc0df83871a8e11340ab82ad1afe077c922459582c6059495040f1832e343c00b80150e3e0774465859501e233b23e2c72d0e5646c48f79283251e367c35a8da281e3189c291849d05fa0c0c25180f10b260e646c3918f00be348c04e80f30f8a16742fe850b0d0e507432647c59a460c1c17e8d9b04ce1f140eb824b1ac903c618382fd0a9e15542a98d9b1aca098c6c3805d255a03c4691809d04961f122cace9d1b061c7c0ee802b002a005c0cb85231a1e362c8f583c715ea165430c92cc8b2b363c6c1834f0a46125418184a31b36231c2c98da70d721adc6cf84410c9a368c28e842b08f218e4285854312321ed42ca915095eb232c74e89ef8aa60ea2465ce9d1b1e360c02280431a5a0bd418382391a1e1254251842d08860e946c591eb078e50a405d89ee8e3f3a746c1802b032e148c18382f51b1e232c30c859d15ea33b402280430472357469685d50a4210b41de83690f7e1c7c9988d7e95eb232c2a781970a46005400b859d0a1618646c78e9d1b0600ac6878af50732361c3b58eb580be1cb439591b123de4a0c93d8d9f0c82368a57ac0831b1e360c68784950946362c8f583c7284e175469680550886067c2168af49197363c74e8d830056343c95f8ced1196362c1e394271a5a4d8c75a54278056013c6ae885326c71efc39a876a91973a746c192bf19da00ac0cb8d0f060e0bd431388cb009e08e46ae85210ed61cb48d88365077a175a465ce9d1b06363c95f8ced1b3600ac687830705fa12542518d2d00aa110c216876b0e5a46c475a936303f2359413188cb0732361a9b1c0bd13294afe1d28e9d1b06363c0218d2d085a128c24a8443008a343c6c591eb078e4afc57a48cb80d6059490488caa57f3574696830705ea0bf4181816503f6098c6bf82a101ce0a1469180f513893a760cb8d0f060e0bd402982391d394ab60b280f311953a760238ced0a460dbc1cf83951b16361c99b92bf1b35231e3128da6832f231c6cb8d0f1d3a360c0238ced00a6357401591c726c6065a8e3c1eb1afd3a766878d97118e00ac28c8e9d04463574022804f19da34b46c792ad0f7e1cd405d876b010e077402f805d00b6361c6b28d47238e0e240a881d89d3b1254253835f07e6343c6cb83cb118e0bd4183823f1d3a013c696835f092a128ca138d8e9d3b1254253835f07e6343c6cb83cb118e00ac17a8307047e50a46768d5d079614646bf81eb032e1db474e8364a85335740218d2d28520a146bf542985ea0c0c1508b32a84f110c2168b5ca84b12e49f654238aaa075a078c16501e1232e0788d22918f0bd4183823f094e058c24a81651b2e343c4658d5d0446231c1f98357119a00a2463cd5d0446058c0b288c707920f2c6c58d8306ae00a40c48d6507420e7c676820303c222b2465cd0f1b2e0bd4183823f094e058c24a8165030e47dc01483f31b060f2c46580bb10e950860b181650362061c27a8028a83f0c741a048c782c6059446388cb0051507635c86eaa8370724103475b88a61d6c93d54198ac201fc9a95417818a05b2a0ac1c3040d504e09981608b87)))) (q (q (ReplayFast.packedGroup 6 0x74aa32c36b07d5518e9f48b82a8c317ec285545f8cca50c2a2ec69b0a15516e0e18099040d516632786bea71716fc9c55457842a4cfaa2ac6cd0236193c22354538b1e18c2a28c0b302d9513e25e8176a89b0c740bb544b8bf24cfa924d0832492213c17594498e4e0d0aa23c2150b514e0e2c79382a88b0504a21c4bd02e9510624f83eaa87f0dac0b5943d8236111aa1dc5b50d9d50e61b58133088d50de8b493e8a86b4dd43175433842244d2a18c36b088d50be8ac942da2fe4fa2a15d1490d9d50a6285939503a20b4aa10c30104814f0614a8240a747046c0b553958d161a54285538b817e08a29c3c3f70106040a9c1c09926ff0674104537b862606a4108823aa6eb17c42fa850a9def059477b4d2d8a9a34b2694c1f71a51232e02e88caa67707e499d536786524e8a230c4b508c1352e29d8d4aa6c70cd49e0535d897e4dfa9a9c1e726b9214e189938a806f00dc4294271830a09c2107c183041d1dfe0c1877e8f170d4c3c543b386a60eca3c0c3530f014bc625f92f0a5930c949645347807e4d1a99ec06b26cd49fe01e927ea66315649a647ef80d21fba6cdc52f1b3535be2988d6ea65f0d649b14ebb80a63aea90cc05324314c36195913d10a212fc97881750cea04e423a530b87f2133297cc84f0e4e4592978c32b0db14b7e8b4914902d64e1c366483f8c9e1acc36682d5108604e441f52d5838648ea964c4bb26e94a4e34586950b854a4626183350dd54a2e256840b09b9499625f913d10a205d415a86d89a3b12d42654d1b9a3a346c254525785c20d12405c09d006a202a91cc4cb24231b8c36c446188fa118270dc3331c3548262468497240719949ca51c786020bc40ce823aa353098c13380a52705469e189937b05453ad6189819d26f64e2a6d9c2fb05de36be2e6823e9b5702f40b646e9866e17dc3744da78d1a4a42157c2af0499366e02582350369365e1e983e50951364e019851324b9363e19b80ec9b07144c95c92829ae714bc11981b09adf01449864d4b8a1e4be2698c2ad05620ad47608ee50abe0762696c1bf24ee4cba694c0710abe4d4a30ec16302ca1872687c59d116b15642fe47fd86d60ec2069c3db0ba1015e02b8ced2852365c049804324361ff41f480d29013057423a47fd82ca08d406640d39aba360c01f80d28f8b01ac3fe46278b9a033a30cc07701cd17fe00f9210837b071413040d38706365c0b280cf019a0ef410e82351aba14841b291a723bd015e0de8d8b1b2e034c6c3805701060e0c6c783a90bfe2e64687802d268622d46cd8da30c32153c96a8da68bff365c69483e9243506f66cb8d2901a6015c29183830c4e0e7c6c194211b1e00cc6c3805f093a128c0218b99011222d439587c51d6a368c30291ef0aa220242c98d65039201ec23986ac81a7034c03c8d2305fa0d646949363060e09846b2805d00ae154c1c18d97037a343c9048d2c837b034c17e83591a524d8c183807904c2359402e80570aa6365c1c185ff01161cac30281bd1a5b4a2c6cd40d386b234a49b18d6500ba015c1c18d9702c6059402180290bfe0e540c38d831aba1484045872d23623b1c9a391df077a034a694c00f00860124696804b1aba01346c183831afe4c2c6c747338e661db23b3c5212661015e02b8d928c3b061c025802880af015c30e800f009a01241c18d831a5a485c691805924ca363a30ec0571a5234c46cb8165019a18748d387669a63486c02b4d2980ae17fc6cb4767877a0fa48e48d828c3b0e0c6cb821d046a03ac6ae45ff82ca17fa032c0650ecd034e10e80d28bff00ac01980311b0635741f4823501a5015e02b8d871b2617fc0168d0e8bff14fc5cc8383240506f62a381bd0496348a02bc2fd008601e4183807f04c2015c1c18d970bfe18746cd8d651a464824687461d8b3a156430e86008bff0bf40218079060e01fc130807d003a0e0c6cb8d651a46364c6878d471b161504016933d25be366c396872b05b216742ac91b10c0a205441692571b06368c3f88d9f0a2215ac30485ff0dbe369a47fd1a90d9d0e0e6cb838311fe33b21c1c38319f7364c0f88d7e870707742918cfb030e252c021801f1a5215441c1859d0c324a4c98343839b3623fc0ee8cfb129633b40218d3100fe361c2a288ff03ba33ec4a58ced1a1e00b4021805717320e0a694cd2911fe077467d894b19da010c03d8d309a53352c6944d6b9a6233b26a5c8ff19da15546984d2983ba148c67d894b0086003c0d9801f11fe33b40c3830705fa0c0c25182d51a5234c403b81d504ce1674285865d0c9934c66b281e51afd34a618184a319f607744a58043001e4c84291801f11fe061c2c985c50a1619349a781609297012c4a54cfb91fe33b48e38d5c99e3054423a4ce9a5e233ec67481e719e11ef63de92c8929714bc11a81b091ff05740af9239285212742518d3107460e7423988ff1b0e351c6c7816502c601c40c4802908aa24ca47fc49d094611cc17e830305a2351c4a582b11b1e361c22a809302c6059447f89010051252e25184950886058c0b28d291ae635bc4a58d6a9a6336cc6988d4b02c6127424a84a302ca0e8c1ce84431b5611cc6d7894b885a11544a6894b012600a291cd2392853003c0208042a84f018495152399b2648e46b281e71afd48e60b18165031201c491c802900860d641d3942187c6) (ReplayFast.packedGroup 6 0x5340ac815102920a8415292e101ba533c6c0902720da092cac054cf83522c44a6795971aca3b04ac180df1149565e0f28df9049638baa67cef701cd2c466b381e519dd0376a728b10810b03740428b9b14960c4c1a594cf17b55636a3a80ed1da9533e19186f517ba12fc06a913d10a249940ba92f10576409a06ac3130e9e210c0b5816d27561b3c08d80b3054a16ac180823e810b0c4c1a580d5010a2b8453480df01da533a754d1f90b26227e2a886ee810b0a04042947f163206e470b90271d8207c40f5807520623f645568f8d03520ad49ae903919be154437c859281ab0c4c44f8ae114d2037c75480d5299f3b04916cdf903ca3b5206ac0d5245a08fa754c32701be16ac3678843109a44f439281711a6305ac09c958c91471bf437a9596913f0c4c1a58281010a51fc58c81b90f7b03b476040858dfa1bd4aca959b1c2e409c04281f120621adc35c9039206e40bc15a90070c723e348158159072a3ccc3de902881bb024c0ae80dd173603b4a3a8ed51a623aa206ec15f02ba0c4c1a580ed05020374a3f8ed51d5234c462140dd8dfa1bd4aca95972b360c848138ec11f1a3ccc81780dd01be533c15a810711462abc44f85e520721b5c3598855206e45a4ace816cab4f06a429282a2ab1709ccac54e01a8ea380478581f11de1569619584bf2b11568e08d82a0ab431544354559fab2e2e6a890c421095103ee0b6912101f55676217880aab3706e4acb5599897a0cac9648141249d565e6208a69188a55c61939570ab2b2b1c58b8ae1144a2c6c1909570ab2713cc2c95591852a0c32ac7c1d70abe057416a558d82360582ac5d5232729562636c92df10a9561e34882d2ab0b3d3462e4d23a2ae53fc0b28057173200a42d580cb27c918660b286191a4556066bf95811da9560e189830d2a2604bc90a5581861a01d406a5139842209848c480d70bba44e46ac557fa92a55f62aa8262aaf740ec9e28ee6aaf301c498a557784ce09842ad954f80e207623afd37b0be217d43af93749c83553c720557582be0a823afc6c7293d0b063af82c0aae708241008071245155c62f29481227344e49df554b866e552aab7c4bb26cd4dee2e5937aaadb063c0f9556b87921b3aab4d3cb238a074c03d8476aab709cca9191570d8e556aab3c6a30ddd559651c94811659558e5ed9481155952166d59484aac319d497847518ea21ea2aafce7901e63b9aaaed2852901556e139915706661b24a1454358b5650d2aacc6652aaf04cc15355558aae1ac2aa9c6750bba1b72aa8c31328420a82aa7d467208d55362fd85eaaa9717ec2fc949eaa93037c15b5547863655168b58daaaa8712f48a24b1196222b1aaa0c1a3054d54fe8b493a2aa7b54e451c553ba85e3372a9cd42f155550560ae9414aa6f20e423b5535829e0e2c23b4f8fa5e23e3c0ba5533891e127c1f955318b1a18baa97c31d22d554b60c694a2aa370c7ca8d51e9a77e47a46ac50c987964322a95c0b32a531b3c8bf816caa4f45248b4816d0d9e02cc2d59326a73b12349ce54cda99a2f62a92c6c9042a0c32a91c3130352198c15142b7a27a1e1c15b879caa4351d46ac551fa5922a8aa40c4bf2901547606f8aaeaa37210c42792650f6154662c586beaa2f2aac8ad8a38844f16dc1068226a99f533c5ec5515a2d605aaa89c313061a0a840d39214aa231bc4077516da2da1d82a87d4f5195154369f48a38aa174fa45965509a7d22d12a83d3e916d91b2e32786caaa0b0cf489f817496232894a7a8b10aa0709b43ce5501864e05da5aacb55285e31baa7fc16304ea4552a7ed4f302d553ee0d3812f054d53e676a93c5204d53de06f8327097a50dc0bb54f581be0c9ca2754f3a2fe1b32a78c7850ea953be6d58c24a9db36ac5da54eb88123a92a74c1a72439539e04c83aea80b0daca0254e5a5be1d72a71c07b03ad4f3618d9165041a4f343d354e18cd20a92a6fc30104c545ae8b58342a8b7163ca2d54dda27a4d62a6dc2a729b33aec22346cb8b561b2aa6bc09929ab04e40b054d38b3a08eaa68c31306020a5411c54cf81be2aaaa64d14922d24e34a6454cda85e2cb2a64d4c929970c0496f54c9a8a208faa63c1b9204d531613992dea987082c1864cdb99b650bc5c254c186020bcc1839310a97f13dc27a830105e6085c15282a3009e52f60948028a9770ebca5cc3db075952de2c886c2a86f50dc3ae54b584ee1932a50c58529411ef63de927ea96709dca58c2a3054a52be02781b0a95b161433186c2a95716443f3476f84ee19743b754a9a7561afaa53c6cf294b51244274167a2d2059a979c68f25e5525ea34949706f5528e13a8028a943198c35f549f862645548bb82770a155276257836b28821102a4dc1b91d810ade12682b702e1526695f93e8a8bb16fc367884d0e4a505a350c6a128b9525ea34800f008e472c1d7549584c652241335493892a129c99c83f0a92301341d85311a2ee4c44186548f81da51d4773548d9d760eb2a45c0790759522603b81d8a90f50442855485a7d22d82a41c2770619520606f8176a8ff2f6c06f8aaca8fb13cc27786aca8f750841545479861a45dc10a850aa8ef01ec3f95475a8ea2f0257bcdab15ed51d606f8a92a8e744a41a05471a2d205b2a37c04d06f551b6323850aa8d706e481d546987620e9c03991caa06738b4819946780e2)) (q (ReplayFast.packedGroup 6 0x47b68f69584ab1f12bc1f55565803e2db2a85c55f0d5151d63928856a3db193c00f94752a1655248f6515b841a02ec9f4874f0eaa44f43c294f522b6333aaa4c64f29e5543619380df041a02ec9f4874f0eaa0adc3c2915b188147b600f8a39064e037c32791ec97072e0cac5953d041a02ec9f4874f0eaa44f43c2948122b633728f6c6cd108644f48f6817697072e1c51c9571170551d6187864f2b1e55ecac5947504e65594a79d4f327d151d6ac7830f0c9e007cac5951f28ea0d2c37e8b852a9253cca865549841a552442193aaa8eb03b4a3a83471dcd56be2c68636ab5b0abca4055a7a9e20892157c75d0ec21c543c482aeaacb007c5c394e52ac9569633a86c0ab1f193c00f958eab3b07b4818550b965a2f64a8585b72abf1d64aaf5593817603eaac7d4f32a155576aae93e8ab170c9c1948aaeaaf70cc4abd558981762e1aac0c0bb147155ee37c834aaaeb123422155278942124c2214ef797ba292c1958ef6aa472cb4a8580bb2a431d543c2822a9bf703e46fd551faa123114534951d8e9e0ca489e9480a7271d5405d820d0f0a089277bcbdd14963bdca85489f8a9e227a753cea71fda4e4c71554f981ae03fa753cea703d207bc7ec54ed831e568a928c06d00e20982927c14d275d41b6180829704753b0e0798e20891312241a54ea79c1a078c70b4d238aaa164a685c6750272494206ac5512b261aa200fc01f01aa0cbc0bd4ce98bba4efa06ac01f01aa0cc40bd4b1b9d860ad475340d5ab0a007c19682fb05f20c4c06a8b1b033a458c11d82a1033a471467483e307d2057c1d44b1b9636007c19680d52b2a07549e294670aaa0d1c7004b1b803e0cb406a82fb05f20c4c58d819d22c608ec15085cd19d34a5c00c91d902be15541044b1b803e0cb406a81b7062607549e294670aaa0cb418b82fb1a4651d4a7c8a2515ef2c6caae8af681ab007c17c83131a1633a400f832d062e0bec18980d5173629a4622875fa9021d748b4816d0ebe53ba691cbdd1496348c77bc74f227a54826d7c41b0d121974a5a4d2382da1d7ca764af782da2bdc3afc0b31b5d035600f8347062e0be41898d2301aa3b9c3af951d17b91d7e00f83472076007c18b82f9062606e452584bf2b124b7c15d95ac81ab007c1a3832d01ae03543af8bdc81ab035c00f8347065a0c5cabd80d703720352691cac7144a2c6ca72948099d3007c17c8ce90626342e0ce957503fd33a600f832d2b2a567c1a39073207607941588e3502ba3eb241fc15d08ed1d7e0dc957a81ab292c77b8d58810b0cac25f924f277d007e7a68c5d20da02146748189003e073c0e880d526f624dc3af40d5810a33a400f81cf01aa0c4c1a581890e021b1449b8d228ebf348c36386c90a15007e189834b0ebe007c37c8cb4803f0214189834b1606035467482110e021b1441f81d9292a007c03895a72a9647e467d483f810a0c4c1a5870119d217ec2af92270bd6035c2598aad107e05dc1918c2c8ebf0214189834b16060354674818904221b4c3808d0b003e01dc03882670c3e33ec3af4d0b83b217d491380d7155a0cac6ac883faa4e1d7206ac313010a0d2c37a8ce9031203540e781d1107e1b242818d22907f09cca9183131a160b540ac82a50cba142c4528965065612fc41f4d0b84e60c4c33a958b114a56944b240d5810a0c4c1a586f50dfa33a410888391a16099c2ee855b03b2007c03d80712b4e460c2fe80f10d9208ecac08477196a30b4a8f885101a9547e9df951eab031ac40b082952622128c24e84729a1733a441c80850626084403b948909de157c2aa92171a1608e277bd13d01a9342e0748ef71a16058414f86be9def00840ab86bf1dee128424d84709a1703a40ae86bf1dee36246d28d911a9201a48034ce9ab020c4c042834b042209848c4959d1a16563c00f801d00da56bc37c861f0ebe33a458d55af810a462410882611a16563c38086c50bf217ec108826100da007c8c48b032b4e47e4674949eab4f003c00c8313035208ec11c85cf019d563ead3918f2b1d569e10883130d8a03a48c79217004a08e40d4954a9a17084413091890da644e438088a1114a289430f875f1a1633a289cc32b22715676189834b0dea32d48c485dd01aa21449df8a92ab2f09cc168558f8e0225944b1875e8f7b037c3de51278166449aaafc84f0da1189eaaf8e348c33189c11c40dd90a24b22042d58520da037404245959bf2394407c8eda81bb0c4c1a5958f2b3a09cc2ca82d51606157c0eb8077003e062406e95af2b4e164c315959728ea18646fc8ed51db60c340f580f91d6208b472855a78626569aad7d4752b0737e4ac18ed481bb09cc189958b0d2e1adca9280dd19f733ec676459584e6563c189807b02b205440a481d70542037427e8555034e48542ca95ab061956b63ae8174ab5733bcad4cd8103e23652acec1b703aa4f142aa8b0328ea53e2ac7d46700e209ccac74df19bf237c407a8e26ab3719a4151559799de349407b8d8ca9f337e4a7c958383e23b7a042c0852b030674a89c09903fd41b60ce831320da214ca67c2a125c3193c08d94fca0db0c048e3916311c716aca954085810a09cc16982d10cea41b452588e311c209cc189814d02b2052415092df034e215401492f102ca2f743629512a0db41b40424b1196223602836c27305a2057416983130696) (q (ReplayFast.packedGroup 6 0x4e4663869724d150fe0b6874f227a037ca40943f19b94df63a787591f1e213c180937d0d9d5116294823ca87f05b407d874f0eaa1d640f287870e7e213c12880ff240f183436751e9abbe127c8d04c35ab1a523c37c86fd1869356616982d50ab605340eb4c35986a2f6ca3f8aad19be562c8238d58986b007c608475f96061d7c0bd4c1d82d640145f3c28b0d992b1e33086c28ebf1d7c1a4962320e51d7e3af8b02914704940b5475f803e1d7cb0a88a323d22f9c60e83450f5245a48a4950929de05ac0b693a70d9a1b3c108811b016630d432785ab158d462e092918aa3d31d7c45191e9003e585462e8b6d225744acaf751e9803e585455d87a92bde317255dd16922922aea3afc75f18592b8619591e88ebf1d7c4518ae12bce0cbc56b93fd22fb1bd46594ca19b5645fca1d4af786465112570c32f0df21bf45708cdf240e1d3c576d3e917092b8656b92072aca2aba56bc74f10862aee0b6917d0d9d228e0bd875f2b1a2aec5cd88a318852aee00f82df1722296460886f50dfa584a3afc75f157657ec00f961895771d7c00f8ad715c22aecb0b8aec958f1124120837906ee06ca55dc75f144a2b84563832115760d2c17d833115ee56523afc75f2c390cf662e8c7d19420cf43d49169287d4f1633a93a8a7271544358475fabf61d7a75fc0bb2a424fa23c6c01f0f1a2e423afc01f0ebe586a5a2c0531d7d1d7e00f875f278a2f9c5a28b9b272654229e2c75f27890a363a9878f05194f161a58317066256b4839478d965a0644a91475f8f1a1d7a823c75d1c8345a48a48e0182d60a24366475f97360d2c17d831706623114acf875f14d11e363c68bc103723904823808303aa4f14700478d803e5882147c33d0f1a0a3a55dc01f15ae2aec5638ae12c4f09bc3abc20d27d20c843ab539383224e4ab12c01f1805557600f8b9114b22ce4609958b2ab9588e00f8c2d2c430b7c601551faa3e2e6aad6c01f05be2e4452c8b391826037c10695acac3f1494335561d803e586eb0a9072ac332b5c5768ae12c2f0b748395615ac2a2f9c1718c1cac2b0b7c1708beea33302f4aaf4291a3320a42b09c01f182655c460756118cc2142a700c5551c01583e059955faabe05b2b06c23f0476012c996560b86ba0d5c22056098096012415055bd99be19f46684ee9ab7a1e9a71cce7d1c7203cc7744ec39cd23b0c76a54618bf25182b03c0bb1cf10eae90b807900da0eaab02cefb1d0e03cc7225603854a013c1515265864a49943a75601897e0cac0ba55ff86564992afec15f2bd157ee197834aabf30cac6ac5233a46632c2224c4af07e6127c22455f78be24cfaaf4d585008a0a829e8c32327a21314af455f589f6164aaf9d42f16f557c61c483aeabdf0c6419e53858c9e4e12af6c6752a3157ae2948525054d57a6a228ca8abcf530c5b6553baa762e1a8a3c26304ca085c8a355e58bba035c13255e38a0213e435655e1882a577e1b591ce835706ac153421f8dbe087aaeec18b0312098aaedc21701d14ebe0e793af00ea0992aecc4c50ddd44ee9df832b097e44eaae9c26704c601dc90b55d183de3882a06c0e92819561615095c5036155966748cb4a97f01b490b53fd996a30b4903cce9152531066208cdd19d22aaa8f6c1c704c9007e00f95849a4f19f436e4b178d92481a10fc25505a5007e58b821f003e336a10fc21f04e655948f6832f061e007c9fe81dd2a920a9415194b102b2057c29493af2b56349ca5f830c962f087c139956523da0cbc187834b003e1bf4aa482a5054604bc0ac815f275e4b5491d82d52b7e52c46939321297e4a34ad58d990b6e2c5aae7c415095e0dac22055b789f2174a10fc21f2aca530ea178cb099d321446748323227a21446ac82b901ae1e741058266843f0c3cabd91ed065e0d2c37e95652b6e574c18791ed065e0d2c37e957b29e6193caa081dd003e573c06b92411732193c8f680bb27d252646888725224a16aca6183f704da0c04318826303f2397c10f95d105d956de187957b23da0cbc1a586fd2aca5524ae993e929321d542d5873f017647b4adb830104c6099ca4a80d70aaa03fc1fb8630ab6f47b400f95b72962082c2779494abaf572c03d8260a7fb0c3c8f6832f06961bf413991ed065e0c3ca79864f054a05640af93fd16315756191950285730c9425f92f1057205d2ae9c5dd28eb337c556947527d1574666f83251885573e187832f281a099c132940306020a940978129163207144b08028a8eb51d49df54838d8e520aae6c04900960a9aae5c26704c2156c0ec51f381762e126f8c4af23e516566f8859501e603dc73655c98c82461433455c7883a12a29add5c526b60a82ab1d56319bd3e3e25f832b227a21447c753b5866a4ed2ae2c2a10a660a92ae1c5b50da157063b182ecab7f0a8c29794b0817f02fc2df822aab4f0804104807123b1530ea6195a6ab7b214497855b5836e0b4aaa0c12f2a8156c604c858f040d47b67a691ecaa730c7c1a151eda3da3172a86c69105a947b600f95b1299a0c3c8f69565041a56dc139950d2a7156c6187957b2b6156ce2c586c2ab630c3cad995b123da562cada820d2b6e09b410695bb8f3a56e63a793e8ab6f02ecad3c2a3054a063cad393a2ab6b007c5c255b18dfa0c3c8f6801f2b620be41a555b3803e3bdaad8c2a3054a04bc361858d2641) (ReplayFast.packedGroup 6 0x2fbc52c8b9106220c9ca4096130eba29e48b48dab02da2fec0598db2998f08945e0817b05db0c44ac58cdb02da05ac05982ed198d336e3a7913d198f5204549428f84de0b741474c99a2d2228a620c8a322fe4e9a61ad1691659303e0cf809504112f6636d8bab90aa21643d8ce410f612e1e0c3818904012e0e0d0867096eb1a5c3604291824a0a425aac19f019608f253cc6fd069528e602080ce92cb09e416a496390861d3c0b582830d99229604c8160914319043544837866a559a3c6c5530a15087e0e18e1b04ca0c0410f47578b22081a3aac33303861d543b1885725e24efc33a85dd27ad1d5619584bf2bf205d406b81391472386a330c17302724f7c96a86df29bd08965b68f4d1606089433094c318ba4fa43a7913d01761be43aa85f70eae2ab49e88c2c8eaf17dc37c858d0c5e16acaaf864f2b651d565e08c2d2c4e5892330c75502f61d5c659832f27d21d64427874f0176163437e95fb05e658943c6883712c6259433093a7198d20de428913d097e57e419580d704ce1774ad286dc8f1b4fa43ac884f017622844528661274e2a6a330c58d0d821b0c32786410cc250d4aaf4757a7d21d3c42880bb2aba547c137875717b6292c5ee858d0dfa0c8c25f86c10d8619d432786dd2abe17742d5862e8eab2e0c5aa94cd065e4fa43a7942f188108969f4874f227a2c0c11287550f1a29e441b8c7094730c0496a4837866a1a4437882690dd2543c5d5478da7d21d3c89e801f0df2466c5ec8bc12a1e2a4a3aacc5d066a007c3c68a3923361d54a6681c306960bc417992d5170e386c0a6815d01d207fc00893d48f1b0cd434886f504d21d545e081c3106d1d569f487550f0a02ec106915b2a2d089662e93e90e9e2dd43aa87850e7e02ec19682250f1a337c1288aac97b3070c196834b05e20bcc96a8b871c3605340ae858301d207fc00881b48f1b4fa45ed958b0f190896581832d0b1a1bf4112834b05e23bdc5c3d41525a92dd65c1953d299a0ccc128953a965b1ea4a9c4aaf84f24b5251cca390e0108a606b8e1a844b08341128aaf04512bb608e81210e392abe2d5818f0c6e4e1c1044a398df2336a05fc0bf1605209e0e782608ef708448ba875f8476184e02585cb8a5206ca115c27b02e3196c28d40bf8b9602fc0b8875f065a184ca9e822b165a54ea115caaf04a21d3ca318843274e1d3c00f942f045605ac0b694850d9a1b3c5ba811b0166193c14585ab089248647f146138b9645f40b882110b960d2405f875f065a007c380877b1472296455d882715da0e0c367884d0e4a36ac0b5816d11462a1c08d80b3153645d411c84af0b9e06cc1bc8045239e549c0b0849f061a0fb416183f70c264622576cabb0e7a007c52c82110b5616d4b06917504762a1c059804b02da06cc3ac85290a6a213c9d38a9b095e110435f849f0942128c1f5928d07ee53e41304a39865a28e2555c15f076128e6108801f03ea304c51c884d0e4a36ac0b5816d1146326408d80b3198e2e648ba82390b9e06cc0088379008a549c0b0830d058645bc1304a39982625944b182110d9e1b349d3943b0b56193c6638c9922ea08ec06581b306ee111c095918123511dee55581f519b9172e05f875f065a03ee1a583112bcd02fe3af8171017e007c5c386f90dfa172c07d877b147205b4a4280f90812419a51cc74f227a2f623bdc08301ae03dc7619067249a18ac51c40fb8ebe05c405f8b870b961bf437c832d1c42057c0ae8f4115da0c043bd91f301f52bb600f923b036e2bb43aa87590efa213c0f986cd051630423bdc0d704ce1774a3a8b6c8b971bf437c834915761d742e58bd901ae03dc913862320cd172e1a48abb0ef60844196801f1c4230d406b80fb016645d411c85cb181d30d6108922704c2186c0db956d0475303e02281b297b3337cafc8aac970f1d7c0b880bf20e528e683581ef1fc502fe196801f017e55ec2fb82f105e60c44a8893af04ce485c07480d7002206b45c280bb2b2607ac72f40bf865a02fc1a486fd155a337c0fa822b04a344f44288f8f06022b82115c01f0e9e210c9f4816b0d9a0a2459c41f584222aec42a875d15c102fe196834b05e60c4465981f503d607c405f816d290a03e4204858b212d02fe00f874f0eaa44f439f8785017e035c12895f9170e5624115912484a3560451c80ff045708ac2c583f70b5618da05fc083017e3ac47049582817f03cc5b6822b017e16ac8c98c7c83eb541cb12874f0eaa44f439f877d04a2035c13081b716da064405d81031d7e07d41fb85ab0aca18da128c2512bf2564c5c34251ab0203ea127c25105d6093a3c6c74f227a558a36bc69702a2112c672847682e330d43af81710dae2e0c3c68b2d8dea336a557c01f167250bc607478d8dae2e0c196834b05e2466c3c6953d22b62e123c6c6911ab203ba36bcb2d0f1a16dc5ec41718ebe0cb4188834b186a58945e0917d0e0205c4ac642ed8eba1d8c8a486cf0d9a16ac141823f04160bb20b8d58b0dae50fc05981708daf562c5578aab0bca51fc0b588a305122a6c366884310a24d9cab786d709662a8c33a937ca8ff17943a7875910a2213c9b3956f0dae4e9c2598aa30cea2a6c9bec15124d105c606f937d02d6228c14486cd108644f4a7a948102ee51fc0b8537d81be1d3c3ac937d227a213ca7a817702e24e9ca3fccd30966))))) (q (q (q (ReplayFast.packedGroup 6 0xd82b3ec5130a223732b3dc407269559e637e95faacef0fe42da88feaceb16dc2df89f28407153c2ad8202ace70a549b256718a8215b2b37c06908b60e1ab36c6b5247d59ae2f28716acd30ffc06f94f8accf0c7425c9034accb16dc47f554b8d8a552aa7cc4b929f1598e25c88feacc30c4455d565f8f521ebcb2ed16922921e94b2dcec50d99120e75c845509ca120c417c659105e1f92b2cc30305fa0b427bec285050e3df2b2bc3b507e159560ef903aaca71adc839565183fa252a99ec245267945ce8b981c0ac9f0a1c7185003a0de10ac8314ff9a0063fe42158ffcac9b046c18f9514ac9711f468e53cf863e12ec9e795389c7f4fd40b54e379c6e10ac71f564989561102371c4b9099a1b8c9785647893e1244220564589824e22b21c49709b959069fa816ca42312dc908448986221222264d1ad0991059e0b387f8ac7f12b493a84dca29b12ac8a6547b86260674a3d52d38dfa56ca3d5c7ab0ba21b24969563d82d64a140ba5459896e13343fb87f910a245249d486cd0cea5162b1dc273268157762db94a6a44708349119366a8970ca491c535783aa074c2779356868b1c9c1a2522f8d6648baa05c2192895107e13e841ea66301f49985369860e015c2d582f5047d46a6aee91a898e3058c638470d896e1c34265520f8cca582ca05920f26d2111ab1cc151256d5366099866529b25562b1bc4b7097228aa992c129264958d671381e1205958ce711902903ca418ab18c4b7097212d4554562f8a620deaa77c0df29dd58b625b84b9130926e64dc8970aa03037ca80562b8ff21332b14c019001e03328ebd1d70999589e2b0850aa8df0fa4a375625a3b611c2b11c21b0b51588624f84910889484690884cc8d07419c713902d213e1a0c84e561d85f20bbc151561b896e0c7c81a5613830e584aa74c313047653a411f5619860209cca4a5617a38a081a096c01304ea04b4ac252dd88324b72b0ac41902ad146e13b851aac27062c11d5611a0d238a40f58feaabcf16ac02b5325883a4c92adac1512b2d56b629882a6ab4f389c0f2902cab4b15dc8ec559f8a4a14a4151559b98ae02f44f55595863e5292ac6c32d065e4712ac5ca9f08fa2a9a836c31320d9336666c847d199948e625b9238ab133fac81781e11c5155760c3955c8f3312e43cc52dd84ea4b722ecc4f70a0a1762ac1c52f26d54c9613a9324ab030c741a149b9935e2bdc4dc556f8cce0a8aab6cba31b5626c228dc65f0a35559e75d8443053e1102ab2c2a7054a0c4c0d85479862651e2ab1c41b0d3211d2864d0c921a952f602494bcaabb06240ff546f8a5a51ba536ca7d14da28a2a9ec3350d363822a9dd3e50085475e8eb8174a7d712e49f58174a9bf02ec0628978a4a71b141399252a063537c813903103e2385aa6fd4df1c56079c71054df83d207948354c6ba9be31aaa91c27502520462a90c07500ee565aa51d17729460c32a8fc4fb09de19a2a84c187031a5422a8bc07500da0582a87c64f294b529436655098a1213dcacd5507a14a39bc1118feaa9f313348eb817694db0b8453654ef864e5092a70d02f05623e82a6fc47d18c94fb625c831d27d95336152864129875714a7044cf8f4a133aa47d28515ed521600d800f026d196e32d9610a90301ec239547f83223fdaa3ad36722f650eaa36d17b0d9d518e0a681cf05ad505629781b49d3301ec8ec42c78c224282089c2c7022502fe05f817a81f701d474c8156817f02fc19880faa46714bc0d98cc38022003c0744c95a2c251b42544c6f84fe0c32628c287050a3d42089c113155d2fbe0d1809503fd2abe324827e8e97052455743778cca4d0219ec139247502fe65a801f017e300a112c74b038102fe1bb80bf067a0894207923321ae0b8c628433d817e089419e82e318b90cf61de80bf17de0c7c1a187a922923104366864f06792fbe05f8c5c86ef0894a0a80bf003e31bc5f7831f06860b8c62087a9198645a48a4816b02da1b3c3668be7023602cc2d5864f08920de41bb81b320092fbe6378c95063e551205fd415017d0c961928beea87f0ca4a40425186660942148c26f052150d6125903aa82b077411253d58d124f52a06c41b09514ff6344841b08e14f5e344869327594f5634985c2a3f715748fd52d5841a1c52685c4ef0a5e569a3c4d14928751d8619981c3065612fc96a8d0b05a509363ae87610e2a1e2413695b504991e468dd8670844b08940bd42bf84de0c64af78791057d3bde0cf8ef6a7a3008c00e940ca75f44fcaf753878b56193c9bec841093e49325f3cbe702d531466508c50a49b12bc1b583f28cdf14c433751f38b1a081a8bec52f0ba1456e298866885230a44451424181920902073c023003a039a89cc5910d7d1916188834a85db1914335422585da08941888ec31965449635192689def032c11c4ec386621bd41a542ed85da32d275fc64b083a09fa0fac32f062207d2176cb0305da05ea704c27b05a535660e183332271349e0e183332311107e20f864c857b09bc15e4cdd9c6a39e407c90a084871b0412186c2857b0b7415e4cdb84fe192435f4cc78c8a1afa638c6c704fa0c3256bc0210026033a176c2ed15ae0892570d13d10a22b8256bc32f062231c49fe8ad698e31d545494bef8976349a176c22517de32d45e096251e9a0bb46384bef9e9a32d4112801f198e) (ReplayFast.packedGroup 6 0x246c486c90d8a0e6c6808559032d2b5666083591616363456a86c90d8e061c61e85390a1614cc2b280832b5600cc61f8d08987b159404195ab15aa30f48d8881124dd30f61ac86c90d8e061c6ce8d910ab24a0c28585331b412c2e6c68ad50a1e1594305853b187a33046c28cef1b0256ac0198d030ad646c440a82d91b22360c97b88cb1b42023c0c38533269e2c2a681c53b0c16143c4088566998300246c44c3d80120e6c6c44b0b921234aa56ac0091b12034c6ca83590d921b1c362818715aa156428585fd0a5e188c6f64ad5830e2b545858c3d12112c2e6b381e9073633ba56acd8515aa144c6ce853b0ad92b560478811236236644a58d11007247241de86e3890618a46d440098dc61b24362800915aa153c2fe861f1b5100260048d9c89071b248be400980122e7c6c2848315ab00241be83a6890714a436484830ba236641e2860d18fd120e29486c90d8e061c3048ad5078a0f1c6cc808f1296120a56acc7f122e15d428548b79bba252c68d480f811e37ac4a58d1e8dc700246c644838c4a348223fcd11129636620dfc08f078a0f1c0a3cd3b12963432004c08f1b22051c371853f00124d3c23f81bf0f264bbc40791ef090634fc3598d40890714fc66041bf801214cc3638d91011e4d3c371853f028e0df4364849b0942061c69a8dad090611cc6a7806908aa06fc69688b70f8e35b428582ab0abe4a8c15a8dce8907120c0ae837d07590026371853f028e3644241837d2cfa00246e6856d101e47bc0df8d4f15aa10bc69a815b07592b566e684a10926110404782f7060a0eb40ad8d3515aa36b2004c6e3028e36446c9853f001210ac2168d031a7a056c3c98d57101e47bc0df40098dc6051c29f800924d91b8e0a38d9109060df4047849b092612846e486e30882379c21583ad1a5e056c2398d5508aa2c2a697cdb71bce0bdc1828d3915ab0a941448ad48dc7120c6c8837d011e4d3c37183ac88ff14cc6b44147890656ac0478147269e3614697808f090636440a3934f0a6635a4371853f25ee1ed48f7847f1a8a1acc6de4d459b763306229837e88ff023c2418d91008a051c9a785331ad24cb414086e30a7e4bdc3da91ef037e10b423c8da503ce11fc3598d7c8dc7372469c842d02ba355422a8eb909be4db223cc4531dea1d6a0a3cd910906051c6e48de72d0a147422a936d02be34e20a3cda1028e11e46c8853f0dc625360f38d808dc735b42158eb888f3051c0ae8d4503ce35320a3c4a1092611040a384830d7e25346d241478a7e364404791db028e06fc6a44147811e157caa782ad09420df424d8d9123b611cc33a83f70d8a1f0c3e391b10556479423f80691b0a10ac23c8003028d11fe04791db1a91051e22a8cc108fe1b8c0a3476b80be4b6a241c52909061dac6b4894c997f1554169494d8942124c220849b06fa19d42388d851b2232fc6d0476b89360df4250867508e214a404786c90d8e124c0c385790a1617fc01280170b96483c6c28d9108a62534216842b1a5e4d3c6d044839aa614a404786c90d8e124c0c38d750af2142c2ff8025002e172c9078d850502020c6d286b50906476c6c88da116221daa241cd911b42352428e842b090535d66c284a1092614a46b484410d921b1c0c38da50aa2142c6c88da10856255a6b8c1e5242535a604786c7269e549c3344d53874a33ba65fc42b08a632fa5cfc08f094a124c1f6894b07d51f060698d948f1b2bb427640d3830e14a43c6408f81a636245cf87c1011e07e40ee81870ac2242429785331b2a354c61f8d989aa700cc684cda10ade364494a8810987f1b2436286090c1617f46ce4b9f9b0a034c04781870a6a2e7a61ec52f1b312e7e6c489098d921b1c1ac9626832f17f43118d0881a74a64677808f03f2365404781dd0d921b1c29f890906ae14d4905819724de15bc304896b0d9236640698d8c92d7183c6ce4197811e2424b40855f0396071c36486c70a6a0d5c905853f101e47bc0cb844d1b4a36743f792811a924b1c69249099b0a144c01981dd24b9240636386c50abe0b3c35847f585b220542b7408fa532081c2be81870a521e3404786c90d8e142c3fa8da50b221b14480896b0936128433e847112b9240618282ff05a624223fac5910d8e1b1435381510d511f0694c8cee8f1b1b2436383590f191dde1ac91fa8af700b407c80888aef1b2436288b48ad3143c3058568811f0c1417f82d12532077424d84a1030e081c29494870f8214e42bd85770a9e154c23d808f1a0a36ec6bd8d5b1bb21fd46ef408f9c0a0bfc18282d11b02362418482ff04c61b140478d451af20ad422d8b9f187e179461e408f811e1ddc3e4966f1a911f060c3830505fe0b4494c82070a52521c36486c72d02142c1ac830505fe0b440ee8591120233cc6b48d4d1b6a36c43e08dac9203126c250835908f6354c6a28d711aea35ec22982b51201354e1ac96871ab6354c9538d50ad0f0ac448447c180661f02a43c6c90d8e126c3628551290e1ac294cc1fd25323652b42c15d1aa94a6694c81f71ace18146c08f3102ba352294cc1f703fa07740c3880f1b2a359c6c096851b4a150494c8da10d924d4c6c2856f0fe2155c1d08d9d0c1e3632b42c5410ade15b42898d852d020e846c88d8d254e183c6c496838ab23672b40c6c90d8e061c1ab85350a1559fe28b842b078a)) (q (ReplayFast.packedGroup 6 0x21fa44ec75b0f8224da44bc35906ba12d425b8933255a2522443c94d1235220626684b9113921d626684b9112d1f0643a84db09ae1f0243ac35721d6370c6e088868fff101c3ff475b87ee0d641ab83a70eb6162c440887491e70c7c1a04881911a005c01283f70ffe033c4928357017a24247428d1309aa220243ac3f706ae0d641d3875b0b1621d44b047ff895a1ffa3adc3f710ea23cc3ff84ad110a31043ad894e91e7245c43d8ca112792216442801f11e522061ab8e851a2a2202443c4d5110313648b0487587ee0d5c1ac83a7110e22043fc916922922b540b686cf016616ac1f789250b1621d2443c3f706ae0d641d484b3162612d4499488187ee0d5c1ac83a7099625ac4ab858b110e1d6c490888112b1248623e895111030ffc4404887910e21d649083ff10e9221e1fc83fb110d255e4b583f712ba255c3ad892507f622324aed64b12b925ae1fb835706b20ea44b587ff091a2c4e0ae941095ab45a48a4956b02d925ae48b83fb10f525368b4914928aa05aa484c3c7078a54a2465d169229205ac21886cc901f0d5c1ae84ab101e4b84221480f86ae0d74b2447ff86b60d5ca0088e307d91fd6215842d29f91f061ab8dd11ba6134c8b0475b86b60d5c1ae84af0882563c1f687458c9e16acb07436988620da2371c04129211a56855845b1f4117fe95c882c8a7314f428992fa890716742d0826688f3062428585ff002e499a16dc4152aea4e220dfc1ed20c9065e84b81ed20cd023e0298089265e5062044c0891b1a00240cb8393011d065e00483db0dc5023e29c84831b020b6c0df808f00122d140cb934f01125a0475d830905ee11e49a583dd047d11e614082f70d8a0c14211866508f22c6459084b7099a4b7c3fc447983e2079c6738cf519d611e42af8d048a730e84004448380120e7c6ca42db837e023c0048b45032e4d3cb40967b0cca101c1d0839f0726103424182db1a6636e46db8cf31b6200bc28795ab24b90b6e21184c705020b6c29c8ce719ea33fc23c84871a0a1fa42ab88151a96340229cc40d03e22bec58e85b509b637b216dcd3919fa375c017805f0eb6121c6f487eb0abe1cd44658d76837f06fc26d8de2837f023c0048ebb037e023c0cb934f1a6e00246da96810a720e841cf839319f2376c6ea802f03e2017c04582d9102a103c304856b0a1e37743148de2837f0f741ed81be832f00240478ebb06120bdc0cb934b07ba0f6c11f4197811e00245a282f7060a4d02044c19700125a043a2855f06c20b6c0478009168a1b143e0874501121aac25084932405022600496810e8a157c34a855d101e02223e0c0092d021d14349808f160d1d1616d81970aca0024b40808f168a126c25087e70e8a1f04589838908e11f063a282db011e00245a281970aca1f9cb40849b09420d842b0847119591d166c8874515aa02223a2c0890e8a1154229815d1ab51d166ec845702ba354216dc197001214d4044839726965a0416d855f0d920d5c363920b09361284238896b011e3aec2b294eb0e890b6e004934b032e15940478ebb05b625aca758b0506c325346b342db9b22002404483972d02155c0cb8d891b02359c1b08da4832f022400483a31b290226677808900125a040cb85611b11065e04481970f8236220cbc0891b120024b40853506ae1b24252830b0936124c0c391fb0ab225ac6c08d6700ba1ffc6d2408986fa0fdc00480892d02034e2aa83ae811333bc0cb805f05b6182406980092d02023c3628d991ace252c688802d0fea36544b595a901121cac302933d0c051fd62a78d9d16224d0a23fc4c70e010b6e06980092d02023c16d8cef1b3236544a5854f1a224cdc6ce42db99de1594069808f00be56a43fa8197011200b423f419781a6023c07c847e81a7034c6778ad51b120024b4081970aae156c56a815d0936128423d82ff060a0b6c6c88d671b4a352422982bb1855065e04780091d7616ac18482f7047e24241fb82ff032e18c4a5f8267178627fc6928b0b81be2a5256ac3970011242600480d3074633ba45bc3fb1935203e24d82ff0d8a0c14250815d05a211cc355436183ce4a9a069c5ab06c20fdc0049681101e034c2ac8630901f0024b408575010615de1fb83ae86c3020c1fb80092d020d843e08577075e126c250855108e21d166c88d891b4a114c65545778c1a36542a78d9c86c318442b2808f2b522c120dfc30905ee08fa0cbc6110c1a3792004c009010633040698ad4828f183495240098012051c0698d88828f33042bb8d9519de051c6cc83590d921b1c0c3852f2d06142a0a3cd850a76065c307808f0a26159c40891b1105a0d8497b81bf101e4d3c0a34361811e129424d8493094222da0dfc53b032e183c2898567102246c493f842b06c2057c0df457786b2065c36486c7030e15dc56a89091b9237942ac850b0a66379c6ed967f0f761d140ae815f1aaa34e46db8289258924266c28187161624242998da1030e2c2c48485330942124c2208197078a0fdc5cf8073187a10c4215815f1a6d30f60c389090a66023c41c856123964bf46444b0b832e0d6436486c7030e36742ac850b0a66359c2a08da11b2259fc8d88811201d2b560cb83f7076115de0cb860d0bba16ac1fb8b9f1b0a18c41e28c7e832f33040698d951b1a002458581971b7e372c2bb86231ba5065e5858d8d15aa) (q (ReplayFast.packedGroup 6 0xa54186861d1b6e49446da941d075936de03c807f04c136d61088299226a0c3c1978d9d052a0c3430e9251075d0a666ce85ab00ae455c1978211053213bc2e7926304c236d46c481d89b6b0a64291815f26fd283600f8a0c910322046d881ed2ba136c67068dad83e23f8a14cc32f1b3a16ac02b915505320844187804929fe34641a5861b0b3a34ac69685570a9e2f9635f8be49b4f193ca7e4da18a16350c2a783a69b3b0c1418780891b27533c1514d918402208c4564d898032003c0674d85826645326c1c31d29ba54026becf491e2e11547a24d7b863a44ca6bcc2f906022b826bbc525237135d634f86990a1535b625c9500929308441309175129208e26b4c75111e5358e8b4914902d645743664d61845e08cc1864d5b8aa219242854d578986180a6aac2b5056240e26a9cfab05663e326a8c097012600a26a7c51300ba07a497692312ce1002605280490011343627c827309f613bc6864d4b9d76560c1f74d498d224a426a2c313187d350e2ce85590a1535062c586ba901705ac405816c9a7f0c1417b8089054219c2419c4c124091fbe3f7845b106504362cf80a907750026004810c9a7b0024a3c4d3b801254b269cc009294534de00494bc8cb7002432d4d3580124f52699c00927ad34be00494609a5b0024aa54d2b8012527a692c0092621348600494c09a370024aad46a180121a8268cc0092351345e0048da69a2b0024949461d80121872078c00901e1344e00493ac9a1b0024a144d0980124dd2682c0092729340e0048e9c8263002409845c38012170a680c00924a933fe004921499fb0024905450b8012142a014c009005133e638080be83fb01140fe4721896e1c8267ac049248133ce0448db103da35820e9d31505aa074a480c089089a114c22a8d631202350a675c5b71b31339e327959499830b74af747758a821dd259dccc1166616d459d4cc18b7e16dc5fe4be582f21c0224dc4a1093611d418282ff05aa36046a48be51b2132660448d811abe0a1c6d04c3f8d72587a5f2cda5056a115c5f2457b8a4615ea61ec0891abe34441118d988d0b15540fd954e8af718942e94037806e1a142bd4c2b80be401a5cfc0891abd2c7612e8606962732bc5df85e519552b5636386c50aa21a9a4b5c6c70d8a56824b0c4ef0d4d257618e8959a2d605b24abd165227e50fa4a8c3ff20691ca6004823f04760294394482780120ccc108827322ae53fc0b293692c1200a4a908826929f0cc4aec494d86020bcc1504949801214bc078494380121874021493d801254f4a3043cb927a0f2c74383c51d050f2e1e483cb21cd24f68818e8f078e43b249bc11b2a2924ce18f84b71e9d24b626186e68bff144c2ff4925866a1bb2490c32d0e35246e25b9366922f0ffc484c3292cd523be77394352181233e1979188919712dc26848819fda38ac0f5906a9047208c44081df2b39227637e88978b161b02446c3292445221e11190988e431c843674885ac6a3fa2440d02703c641aa43fc31f0db644c4a9c487ba8da4efa43ad4710ff121ae044830905ee08ea432c2dd275e2bda430c30f06951e263c487a889931324451480f866e203a42dc08924cd203e2fb82668fff06c415347f5861e4e7a3e0c273066a54323adc45b1f991a5619682d08a0f0674153450387fe133227ec843274d13d664c87f889a30fec26641fd83fa06ca267c6710d85125634a9088892713042394479865e47fa224c4c109b9087e19a821e8853133c4264427898a12a21e0c30f2af50e0e25c832323ad0d7618e94a486b74afc0b54359862658ea1abc3111d850d360c181850e2900961939668802f0c3cb3c4009885224dc3ff8449069a1d6c00b8025019e00241ab87f5123621fc23c80bd081a1364746435789ae13648834009802e00943ff80cf069a1d6c24987f506ba0d6c48b8c41069a0d5c05e83cb018a0f0443586cf10ca210c42683130e4a05ac08d84270f9a0d6425988610706458418280090541124e00b80250ffe033c224875b123621fc23c80bd081a345c7468d1909aa45821aec017004a1ffc067834d0eb61fd41ad8925017a22321adc35b06ba346c74384d11d2511e643f8ca112a11126214880f126d10a63ad888108f210a41a683570ff245a48a488cb02d605b436686cf023602cc32785ab089224b223cc34d08f21fe48b4914902da0f2c36744798eb62202214c75b10ea0d341ab87f91196221a1a6c9430eb61f041ab8909069a25343fc8479126d0d36214834d1212250c3ad87c1129e246c44b84cd0ff245a46d5887e88530d3448489430eb61f041ae84290d9a213439287a502d6046caef894f08f3225c2664429869a193c49684af2c150d661ac83570b2202641d6434d9212250c3ad87c106b60d5c620889d077a221444b84cd0fee1fe48b4914902d605b436686cf023600d4214842f023e02cc2d587cd07e602842cc8493092a193c28184fd09ea0d641a6850706ae438c43d885b076623bc9fd871d119e01ac153947b08f2412a44ec4231212250c3ad87c106ae12c444e8897099a1fe48b4914902d61b342178dc71b8a4582484c75b06b60d5c24684b3113a13343fb87f922d245240b5816d0d9a1b3c05985ab07e6242421487cd0786245a484c35b06ae12cc3ad848d113a13343fc91490d9e16ac8b4816d01660fcc4a6891b017a) (ReplayFast.packedGroup 6 0x23dc823817491a725a44ad89050cfa4f3a44cc4c31131233626193dc91831bec94548bf8312061c7f185d9051605647a048b1831206340c3959705de24a244cc6f725152256a6e8174911357e4af293be91070c7418c889490db05ac434c11b2299219e48790b8908f06240c3951284473ba447940e78446039c17788b88bb317644238d531f31211e15d8d55204d17668388d551f5514160c481871fee595483940e78a0a088c197832d06620c5c44c80e711f6236448588e7041a09bc38a875d1ada2242073c5d904460cbc00a802301ce22fc43380cd2c0d039e44c85d904460cbc0c48847277e039c431c5dd11dd211e44c88570ec650fc43488570ec650fc111832d10da215c3b1943f10aa088c18b826f25aa218a2ecc3470445141649f88ed04460cbc196831711a6240c47088f1041a09bc3ce874f27d2220a1a4c40928c9088e11188cd0692211c44484f70a1219ac2528505002a008c0668c3d0176174c2ec8d1f0812468434a484791ae0d26466822305ee141427b834b0dfa174c4608847170e22c41a448c18a0a13dc2e98509187e230464c88db1b31230664c88c092a706340c38929854204cca8448cd84460bdc45cc18d030e364a458cceb1171211e0c481871b2a357c0f18d668447088c466461d8db6183426643498312061c6c84223908e0d2430e88b11cf2061c1118ff6921f39dc1118ff29163005401180cc908f062c0c6890f06191a5642388f68c3b015c8bb861d0d291d167f9903703c238c234ac30f0e8a0d2443488b1030e218c0ae81910d2a21b416f900491630c3c3a28869030e062443181911c1a224e7f181e51fb1217e7f18e2103c2409a423c65712a51d1642f88890b222e1a30ec05722ee141427b89290ba617642048929002a008c066830f0312061c30e955d0e8a397c7328e6903be22c4143955e8e8b55740c481870e8a221407c8e211c1a077c70b461d8bb2141427b85d3002a008c066830f09ee14240af91e90ce24b4c00a8023019a00740c380e927a2187444988471fd225166289066908f211c07a8c511cd1187600a8023019a18747284929869242f2487c015003a008c06680428dd7062c0c683112c26579c1864619862200540c5818700461864b0946e78a0a13fc3758ae70dcd23b6494811b02f223b44a2890f030e2f9c695816b115645a46a487a9198222525f3c31d2a29251648786f3162a5452494c17911da2264487831d003a061c01180e919f61bcc26a84db06861e9c3d4913d10a245a48a48945274e580497881390cea24a40b0926917ce018a67dc31d030e33ec1a14d2baa7233ee3d48c1da2d245247208c1c99ef12b4945840b0932130c67b83f1016605b48b487a92a72251267bc5ab294d1a560c4818d0d292c5618e831f11552c06137918a95cf0cdc3004a23880e1372507c2df05c623f247ac15108950b9614282e52365236e2db88f49127224c06f88da94171adc2c9497f897212fc65a48ad85de0b423a2c0bb1159187605d88d685230b741484303812a067c0ff429583861e520d4d675134a16d44d4410182024da46ce832f29fe084418783032c1234641a58295054a0a840ce93610c3a49446db8187104e48bc6d18cfb053206a437a8b0683530c0c18781a914562b9c58a94e515ed0a6624e84a308e106a6917849d094606a450d867d08e2288a0d4c5dd093a128c042813908f62c0467b8ade8203367419794ff04220c3c8bb9483020202cc14c8745226a06a40258d191a5a34244bf8a0b096e5902505cbe5099a12e454c497f92fe32e40fa8a9492ff0ffc3f7c97b03ea280a37fc26701e2098214cc7ef065e36748aa830f04220d2c3a29135238e06a44bf82990dfe283a4bfc745141e0404108913500960cbc6ce9155238e455c187834b09b625fc0648d3924a236dc1d7497fa43a3624ae54745852a040411a8745054d1fbe08080b3065e084418794831b3a45dca7f937b1a12489c68c80cb2b9a53a432785ab2abd04066ce9157065e0844187948322ee4c9c8b182390a5e1fbc4bf8a0b02012f96b3087f8941f007c4fe4a0b834e14bc19792a9119e16742a78d2a92ff350c41c88ce82030cbc6ce9155061e084411c829706964c9c8b1897f0d7e04024bfc32f0e3e233c2af9618820325fc500832f0422458c6ce87ef22ae572c5f281790106035c00f8a0b020228361ff8a9482030cbc6ce91570422458c3f795cb01ae2f940418179003e44bc0804a0b93b212e4080c1010e7e1fec26649d987fe32da4bfc32f061e084411c91631b3a45543f791572b962f940bc815d22ee035c993852f29060d2c37e957b1a1253ac68988cf0abe11dc506897f13b20fec54081f5190527664ea897b142a5664505497f803e25fc50789d92b7a4d72506ca0d2c6213343fb8a97227a35e40bb8d47864631225f2cd9d065e0c3c108916322ae4c9c1a58be510720ebc3148d4697cb3674197830f042208e48aa8297264e14bc1a588cf0c3634b438f8be48fdf0c3c108832f29060a543f795171291351e26d94b9081d1fbe9138077119d0a6669191f9119d0a561088d9d061e0cbc14a94d126d20c3214acd9d065e53fc108830f0696012468c8299226a06a40ce8295053e0c3430e8db71b6a187c8fc86b702b235fc6c38da31b3e351c2a48639056a1fba6dac32f04220a6489a830f1b3a)))) (q (q (ReplayFast.packedGroup 6 0x21e465094a50ea2245432795cf12551d46a528343085e1d423b2c4ad144510ce351847686a30d541a9848b0eca1d640bb80f502d90d3e1a8834f08be12ac49888792a5e05ac6d5811b280a24521a7c35108be25044958931098221e41a7893b111632842038914869f13041a7835506a6230448a8dab0e9e1d4c3e687db097e10cc4a3864f0d1e24da445c35506a6560465087a7122a1f3425684bf09ba1bcc4a347e18e4e56023eec31d06aa0d4ca24848a88bf05e4488445d89861bcc26e43518fc212f449f84bd06aa0d443ee845f08ba04e433a835506a6122c3d08759109a52a444593a302c1222e1a7835107460e7487147e1897a0d541a883530fc2241c49f875d0fba117c22e81390cea122c3ac888b2a0236ac0b5816d11ca248c08d80b32656101c8f488f9114625523f0c4bd06aa0d440a0845f0fc21d9457b4d09861e4832585cb0b1785160e0d085830411341632f8022993308441788279047645d4025801c992b232c61fd1ad1b552c460ce9572927f0d4c1aa879e927b12bca7e86cd0236213489391ae92275874acb48fd9822195c66248ed899a12dc25c8ab485d70bac110895891d717348d248e3863640d2461ce3503ca40ea45fc8bf1c7607847fe48bf83be07947084895809e172a30ec7af0f4a1e9c428831f096e1874a5348918b6a529a441c52b0b3e008a00ac015127d002600a800890df00546a8486d802a350a423c0151ae9209e00a8da08fe300546864777802a209a394c0150e511bae00a893c8d43005464a465b802a34da30cc0150cb5170e00a87768a17005469a4509802a34ca282c0151a5d13fe00a8d1a89ef0054350449b802a345a0c6c0151a29062e00a8d12831300546844187802a3412098c0150261039e00a85c2805300543f84023802a142a00ec029002b005400e8f4c802b141400a8189108e061c41181dd09fe13dc0c68023062218642c986b70d720a8c1a386eb162232640ae849a80470054448801501ce061c0c588e304760bbc01189130312211c0c38894804714240c48847030e208c2828c3f11d6077427f84f70045039e2828189108e061c41181dd09fe13dc0c585091a9208e411e82ef0626351431288eb004723b42c98d410d6e220c47e88bf20dd005642380150046039c46180cd10de02ec43643498692127caef45058a0a211a6a9c45321250666217803b033122ce26091ca908f211c4594d498316061c95d80e691db1c0c47687069a8306240c695869a7f13044604d2b8956103426e4d298972360a690c3ff2cc9347e18992528ddb0cdc3764d0b9d76013c2234cfb9072589267bc6350b3a18da675c1a71a7533061038045040130f603880450a66216a5ecc2c905860c325c3c10700c21c2a072c061013a039258ac2811b352b9e13c93c88ecf07ac3b34ac780fe240a418c81b106106660838198941f1a2c13d82d492d316145634967846208b4946495f820e0ad40a2495b863e12dc5ec4953847a2d141f74197832e3fa2487c4c5121d24fe37895110d2217bc2f9865b0d79221e4438e6c869312bc1a449378df63502494c6c71a7d249e0448d6086d300f41b4490f82a244922b4c53b0ad1242e0448d28920b022499d490381124aa2224c4ab089123ee0c68d5a91ef0c44afd4795865a1e52478c4ab26f123a6292966c91b30bec46c48e781124c8a1ebc6f31a9104361eb810c83fb14a40fe43218b8e515a157c321055d0ade19082b6857f0b7415f428f86320a3a470c2f92c31236e2918d0a91b30c2469048d784f61932469c3ff160922ee19886f504d122e613c8149247522c605e952891570cdc18646eb8dd6039a454c31d0972599c1a180f52281217605e885c912f45a43fc930a9107283c47582e111d121b60c481871cbe39940ef8e688ddb130c3764869863a551242ecd6d01be45b21a0c2e106811e3618e84b90dcf597c1a146958c9e21a219ed3c709b90076373833d003a063434a8b1526c6220a34ac4f70a1219ac1a194a50f521a548b4886c867b062400e86e712a60bbcada8883030e0d0c19e94a48dcf062400e88ed11ea220c42e878d0de6130434786e690bb007447686fb10ba1a3c44b485d8312061c423885d112b162c411485d830e217445d478d830e21743c6401d803a24fa448c313117105f625e8894804f0c74aee401d82fa1bcc26188ed004e00749da81571106224449b81609123061c0af950f054d1a9e303862c867b193c3d4953f054d05f6353817d11da06240c688a912be22444588b1511561e3425e86fb19ee249c6d5874f227a53d40ba833d11cd22c647684ff0a121ac4485831905c222ec3c686fb27c51e364b395dd0f1a22e2454c17d11da061c42ed5950c9e593415346a78d4e05f23c6c31311b11a9e476818d030e2c54353895f115612f43c6885d027205d4b1e875d023645a4150889106264fa446c478d830e23b4353895f115612f458a818d121605043c6963d0626568a42ec18711da1a9c0c4818d2b2e48ec17788e70542046c0b5874f227a53d444846a7863e1a9a3c6c90b11b244ac44846a7a7324e146b4417d89fe142435388d312d20c7c4ad84bb11ae12ec42e831f02fa22a4a0f9505067e4e646b494730f4e04e409f8517227a2144458817725e24efc47b809d0cf619dc2cb878c91af06240c682d705a604e417789531152) (q (ReplayFast.packedGroup 6 0x1bb66bd92f08dd3163436086e90d8620ac5c195728c73145c44d44d19c8223ca205cd6d227a1fdc25c84d081df03bc0bc840a8bf3362490b45e18b5654ca24dd18318dd102e65680ef0e7a126c62d85f913f63454a5394a5068616ac28b87a70f5245a40b6816b1a2e02cc05a80b90b2e178465588c108164e722f0cd1506861e9c68b913d195e214454885e12bf25804978892f01b6041c31c8aa48bf327ec68a9545294e52941a18c93150a247428b87a70f5212fc6bd913d22d24bc436d817702ea05b40b586390a86165c06d80d901722aa224dccad066e1bcc1eb86ed26be17e424d858518b620c4a52864f0d851cf607789fb126e316c39e8a670f4e44f45118d0b15211cf64fd88990e7a2efa371c6e3243924de49b895514ce1e9c5898d1692ab24dc4fd8c6d18d22ea4ab88a76926f03bc65686f3149227ea077c17b067603ba44dcb8725491cf6aa38c7a856f45ec9d340ef856e316c39e8955195a27ec37e8017154603bc49b8c01113632ba551c9fb01a22d7c73c49558e7a0c44b3c8cac928f1be49ed473d8e7a334439e894712aa27ea4a3c73d13f60c444a383ff19a9251e55d87f916fa133239ec9fb0e7a02fc66786f519a657cc0fa8aa28e7b27ec39e894696f71e043f64aa9820e2a9638c87ec8e7b0c4447b86f52c622aec3fc84cd07fe2a940fa8cd68cc330fc26642b78e7a198462d8cad13f61bf45548bd11546037c5d98b7b041a4fa43a7913d056e5404a1f8c3b09664ed46694bb3862217341a5957b05f6334c595c23f1a1a50fa554c9fb125a2aa449a8b2a96fb12e45484aa9926e35b43ae9149146f1b3432792d2926f28dc49ad54925a524b637e89308cc3316c3308ca913f624dc548466193f624b449a866106562aa458993030e2d2aa65e89571199d24ee5a283f2925b27ec19886f5017e1914496893b09722f4c5be94372a0121767788ed303ce3c2a39ec85d18b61cf465489fb17662aa46484bb393f61be4524c0ed1dce288e9898a908e7b27ec5d98a4917a232345bd8a2329e21cf2524cb5f15224c4c524912297671bf44fd8311069655ec17c8bb317a232345518cd317ab54746d54bb395522ecc5428d6d0eba41cc96f8e4117f12aa61fd8c3f11962aa45eb80bd01be448a5afc0bd01762d7a5b5c4b9235635b242ec9fb16d6333c5e98c8f07f621745524b6b93f62dac6508c8c8cc31984551493599a624d45544b6b97aa00945b548218df656ba2d7c4bf063a2244a5394a5068616ec2d787a710a24ea49df85430c721f3e2f688210f9d345e4288caf277e2a4240fc6c7103d345618f831d155120c618e8830970f206c3e7426984d22e1a072c26901c9202e134880a95db09a4576471384d21c4a006c26900191c76134871c8e1709a438547cf84d21f3a3f6c2690fd92016134880489db09a427647d184d21f42689c26922a11c6613487188e1f09a438740ff817a03fa686c4eb0eb9342eafc8cae99330c441aa4bd597a632845d94b6b954a328454247d38cae1b4239ec20d27151cee256840708b90f361d3855d28d103fe06f80ff0e761cf489e87d3079a5402533d1652a722f5a1a2c7f9100239041a24a4987f631ea511d3e91b562d7a4aec0b3249925565bf942f19a9251e655942f16d525061fb845e927f1bf443048318632299a32cd2a5106219621a7c34f0d9922a6454895c927b2aec3fc466194922a9448b8aa8843f070c10f80d70cc124ee25c80251a422caa49bccd5004a2f5249acbd7004a335a496caa507fe24b451b84b30b6e3be42ee914a926317348c9492d946e348455242af841a0aba126c32b287e037c106935d0cea0932495c8512ac1248e0c58c988d1b1a3449646e98b1a2c4436040ef866217dc37480ef06961a3434382f301ce54c4a4a4915863e44cc9b349118312099a486c0e1120f45a48a4826902d605b4a1d8107006a4cd215cc32b227a214415c879c91bb0c3c377c27325be1bba464c6fd113a162c31b882b0c6a155c0c541ad835a06bc685476184e61d8244dc32f0dfa57ec83982f315c221ce3a788431c01187630e95389007005c0bd47e1865651cc932816c8ddf1d7442a92f12c0219d409c892086ab1bf498f435386de4ffa1a8c74f0fee210c0b6956b099909a644d826909720d541a9835109161e8449f8759109a1fe43668ec512550d461a9835504d212e43d0884d0dde4eac1a846ef84d212e408d86ee86a30d441a9835504d212e43d0884d27190d4613484b906a60d54245875902da02ccb10893f0ff213341fb87a1109a200c367826909720d4c1aa848b0eb205b4059893f0ff213341e487e1121a0d4419388dd234a23249f4887286a309a425c893f0ff213341a888728fc30d4c1aa826909721f8424548f98c9e5462472c5810c6d237e33287f48fbb1a4c34480228ddf0d541a987dc8d370cd434d86ee9117106ca5a48798b161b04285919284d309a449a4835874643da3eecf2702d51a568a4916902d61a543664443898249a21bcc131003a0de4221475188ae4bc233fc2b11ddd13ae8b4945089cf09cc9b1445f86d624f4327949d2c8e16aca9591a084d309a444d434f8c9e1b3c2d5949c84d30d3c22f87dd097e251c25e84bf098e13ac2738751128212143f188350cfe24c443c82690d1e0cdc6c788df01be3c423a8c4bd08be0c7437b89311276) (ReplayFast.packedGroup 6 0x58ba38fd5cf06421862181cfe921ae41540ef87c481fb11b437e88bb062203f41088101065e161c181864d19861bfcae99217230201e403a81b308ee1c7c11d46ff84220c449c891a48c9b161c1978211062216448c380990412081c044825d038e01dc190918f00461f74663830c8607161c080821106220c0c2fc91a5246608e2181c5870b220c0c04c80890411161e197810104221bf445d8311244e11e42ad8469230646042fe86ff12921b2411d80cb019206cc54881c50132058474c8bd288d311e4913855b065e040410886fd11760c442418d89230646042fe86ff0d924f9411d804b1206216c70d8cda81fb03b407e41679bba1b6a07ecc0f08da1bf445d860302ce03f419086d70126025cab48bd3083a4c940a584690d721adc20f8c0088d3285c0418823271e4cb435f86750b0e11a41cd8473091a1264259893b099a02cc081458787fe283465c8b0b26b911a63018d0c81fb059c607846d0dfa22ec2638c7b0b0e3ae426687fb0e7e03f435b83df873a20fa07ec6fd081e1b5cab48097010622ec30183111046362c1a3815f02ba11a41ef80b3046a03f49158b0a88d30e9c5a2934b24124e221efc08907120e5c32684690d7e4cb42998daf07bd1936044864d0d66118c22384b109521e6410a859f047d1e661dd87dd04263a32326c0890d7e32bc9f7932d0a6646ec1efc2971a79059e23686fd1176180c607831102ce0c8436b8a172ad240c42b286b90d6e3004a9a841b0c9a107c1808bd30196165411f83f7073216ac9fe8477096604e426687fb0e46185c585879915290f3e11c823d06120f3c1ef416788da1bf445d8603098e103c63d859501663ae47288167148a046ca6a8e829d7b36bc6004eb9896e12e45598ded99422a322c3cded0b0d285e4698a16981f11b426380ed07bb164404c82090342081c9bf8c0f0dfa22ec188860307ba0e2c8e2958d0d2e054493d9139141e058413c8671087e2f4c20791a287bb0eb41d7840f07ba0c841ed87dd047e11dca9a814b19fd2d7e2518e8495871d7489e916922921fdcb2d4a17942e2dac5624587942e2dac5668c9515850c0e197810104221bf41888b5f1b1248740098c0f06061ca42c381c30b56174402b850104fe2c5a5afc32f04220c448d28b9916be3a342e8830d0a02167469388cf04fe4d940fb814b02c13a761088b5f129245e40cf8c710039336e607921b019e0c34010935519b5120e19782110622469474684830ba1059e0b384cc9d33058c8df4a2ba38a48a423b486396d628ac19488630e2d133e41584ce9c3b22fc70e4e93a32a52dc2c895731d1f14cc3ee4a179456285c4848a269d1b08fc29782389d17207c646444b98e232320aac1cf02aa112a743c21101d2485c0088239047e4e3c29785d10b3a4f62742c4a11d7e0c32741c4b9099a1fdc89e9601178d394663d8e51152a426c2f28a989ca3037c76d4e3b88363afca928022976f0ffc1fd8bb6955f1f7455795249c2333942aa94e3256d38160a98cff17b138068e286b70aaa3a6423b4ded87fe0fec57c4deb81be2a5a6f4c38b075d379e4d889e713d627846f2c3f91211378e31493f30315377e0768bd29bbb2154b2e88569bb70ffc62f4d999b3229ca6ecc3a7008e0eba6ebc5cd064218bc2b980229bab0c4c8af4dd3891e51026e7c15502a62f4a6e6c1332bc1372e1dc929a9b930ebc1d68629269608f4026921e9b8f180c1904dc58aba15441d74dc3879627b2668ccd1140536ee36f8dba9b831054238807d24d136fe04c941294df0c7c18c8a6e9b7b0ffcb0d4dbb8642211a6dcc9c7188227e26dac6a305ad3686ae792e12bc1367e6208ca69b3b44bc2664d9981be2e926cad2171b27032c5e94431a1523d2421890789b2352140b04d87a1423b9c07b8e349af3012c90e4d699ad228224a9c0cb16aa254a6bac373075932a66548a068483052c0a78a9119fe09026b4cc41139d35864e58c411409357e1778ebc9ab7058cae343df87be12a216ec2dd1601355694b81609aa325cc620897c97a72f4c064801c9a9327fc1fc89ec9a8b12e44bd4d43a0a60ac486948ab8d8a08444554a679a86299c4c54d4385c60b844e04d418ce21afa69bc62b206134d6277837a9a6754944234d2f89de13cc278827f2385346e06f8bbc9a2f3a2c72380f31df9345610a823e9a1b48ac5858eda9a172a8c54f48b787fe22da66bc15502a60072632cbf30cae3192669c5ef0b5133464ff85e51369333e4378160995f123c9944ca98cae2732649c5a90045324618093c0991f052c9f74c8d8b9e171c0114bd397a6007249dd38f127531ee1ff83fb18fd1f1677f910921ea1f1482a4c6f80f211da636c0892b2131a6314823e987f02c49f783b90fb930ee67f80b0980315e45fcc58500452f5e1fd8c828e83106c23a4441968a4cb422041038e82040a1e7c3cf0b292f4e67f917897a3106c3264bbf82a24caa5d9c19d01224f82548c14f15212ea633c87ec97070eec28084f90d512d7e108823896270be49e44aa987f63202552c415095e480a551c65714b917de2fb92f29523052c00e4a8593ea0fe45084a77847208f4291937094cf0b744c64a4980f20072511c18903a209924aac3cf081d24de0c48632925f101c1b583a8923b074469248f3820e0514418c2ab00191a1e34385048c8f191c39ec1150841))) (q (ReplayFast.packedGroup 6 0x425441f84770c92236c30f85810b5223ea46dc631074e20a4ada8b44907f025c1c4839d072e18c430384f1036641b422387fb19490a5e0498097173230ec08c8239047e02249c7892729060a5c69c8de3016258849a541198602046467f475f9b160c442ca9067181e236c84b85810aea1894a7181d510d634f4684875e84fb025407e8b06845f03f44ec8b5502ba057c049809701fa131c1178bd3083a4f2413e8701098a11cc23a8389073a1b7c6468d0c845f2d5423684c701fa025441f893b02ba024c04b8c3b0e020d1c18884c5045e11ca61dc093012e127c20e8c3a845f2e641c4839d032e043c686938f124e08bc2978ceb0ba20ee4058410fa512043a61dcc3b10dd2d5604a80fd0b2a02cc41f8b55019603245488161023634541ff8a0d178635b494281689a2b419c60788db19ca425c1d485271a452d562ca8c7b20ce303c46d90971b12508a580c4c5106d20fe04a80fd11a620fa566c3af0752149c8fc4acb8836365a50bc4f32309259e672956912ce11da46dc1f11c4d20fe5658b6b1451025607680948b071a9416b43cf88361aa204ac0990129076e188838908de253c41f810f9a2a1802037c06f00e64e2204ac09508da0d1c07e8311098e285c08782030b9a160c5aa8dcf11b61a743528d3d004608fc19080c90c3e0584a0d8130821f285c263846d01fa02541e7810f0c564dfc10383f70b06471420a80fd03b64e2423b84b3247e2b34420410f88da131c07e8095142e0f3c087859501922a440b081310b1e37a21e7c415068e0c4445f95cf1732165438084c506060f3c103819d073223a423848bf81960324548816102620e2c45f9388942f025423680fd098e285c58086f901fa2aa46bc8bb9192a2f8a6bccb6b152d2c064878700942f025420a846d01fa131c50b85830b1e081c9bf91c5075e0fdc0ed938908ee1234259923f088a2b3608d8e3e83b7471420a81db00f611c48ec848d09f605643358444942f2b341a38311081e165490d82ed882a1c0436284c50606081c0ff8589033a08b418682ed142e4e249348395276e111a50bc41502b2044c223839508e1043e007819f041256940ff4095942e2c04087809182a20254048410f9602285c087846d068e03f4263840904071c0426288370d46080c634cdcf11b5080e0cf8b5504064a22580c099160121d643a88ec9603285c0878b0102c2046c1fb80fd232e3672566c00f033e2b32580c14f02962b340cf8bd2942f043c23684c7160202640a883470622103c31585831b92285c63483891a7b0c0410a82d5178f1a74011485d88362172580c09908da043c18884c7081e18acb0b8dc895cf076c2394acd841207fc2be91d891b70b5c16a827903922f4a1efc4c5068e0c44104820726fe06843f98dbb039a0a641ef486387160202087c46d068e03f4188810f11b617345aa8acd01922a445808ae7012302444314ae788da17345aa8acd01922a444358347062205849c1858f026e2b9c1044b018b9a0264515cb5501922a440b08a2b290a06749bf93a1234e47146bb847691b711b40878acd11b6026450bc6e90c4a08d410448db81322b34087858f2c2e236a087c46d068e03f418884c7142e2b3406580c901322a44580810f07160724040410f9602026406480cb152205845e9810f26c61c02580c0990192032c548816114560e2ca9a948507523714939819d28de0c8401491a69457032c5e98a2b03fe0224573c22d1d312b3604c8594942f026463d80fd0b2a24ee059893190ea367246dc3a9075e01342c4837a82a7054c57348d788e622fe262870090c7057c5738bd290bb1a7446b483f91b64b32374c31102a205840249297243e00840ce81368c5f367c60440cf8962033c90d92d8860713143f991c5290103f6236831101fa57ec18145c5a34a35e411d43df9c7611ea181c3030b1603f4236831106960c5c17d82f906064c7c45d86c10a121a4c11f80ed126236248ec85c506ee0f7c04c91f28b8b1b04284862f0bba18dc1fb86e90b8a1c5c42e86bb9532037c5e345c590c61c5c56643df87be18bc11f823b0c0e012c27881b287c71d7c11f43df8b8a142430c86ba860703f42368311263e22ec263834b05f2180c181837707be55a450b83e30af21c7c63d840f117e303a1f1c6c32062208c04b932c87bf0c4407688bb0c064c7c8ca85911d260264190840f0b2a081c6c49228860711b407e831101da22ec301834b05fe0bf417d82f9263e2c04ab48a1706060c8441f858518021f746d78bd107be583449d8c0f07c6189a49dc3ff127630bc16f8c04907f20fc4114303898e31ec20784b1181e05740af809701264f2400e8d3d0b0a0f7c1ce87dd187e0ee42d49651060534f636081970e7e372c41f4cc7ac66336c215842d198e4d3c8018e3103ca40da66dce2920d207948174cc79c063d040f28f32981f569c833473f8e7e1b0a580c59116012c4683490a303ce40ba580c6c116221b0436184cf0a6655ca49dc3ff185e30145808ca292071b1c646886a8e7f0e9c39f83ae917f0e8c0ae815f073a0b6a41fc6c11d1e1b0a3fdc7fb085610b40af8f6a8ff743a40af842f1eb91f163e287fb1c3a20fc0ef8e190856387a41fce150856383a3fdc1eb03ca3f847ef842b1fb51f167fc87c5117e078471b47c5a08a4104215903c8f33128c71d473f808e) (q (ReplayFast.packedGroup 6 0x208c818804502ba057c037811924d24e24681830d0d320e5c223853323a5043e040809103fe043c040822f136a180c07688ee84f3230c839422f821e11b4101c31108fd043e0408091021e07fe500819f8dae55a2087c08103b6280404089b51a8a03b4048810f019e067c0ff8093012e2f4c9928d691ac24d9c6ee89f883ff03b481886b70d723004a9a841f17a627e41b78cc70f89076e040846d117628020cfc9971312067c4cd411382261c7a0e7c0912ad107360f78ff68397011c1bd41c99eda079c79c41a1898a227c2c98529045e148c1b885250476111cae78213252d044e1c485790225067e4ca8ddd12350246048808114010246236831101224c7c04088bb1d26043e6e380cf9a9226d4501890913fd024607680cf021e0244067810f08da0cb42638203065a164434b8209033e31a2087c099019e11b4263810f03420f7438041a1868e471418884c528ee1fcc1ef81cd0b1207e40e78478821f033c23684c70eae07fc10381a10afa1c041a383111b76253c0879289117e28aa067c0ed013211b418880cf098e076c0e581c9041216440e78b010e01073e10a8600839307240e58311065a02240d0819f1286381469e81cf061a008c13c801d077202c411a85a90dd2243c30141db819e131c3ab87010d46054416b40cf8132033a089c6930ac5033e06791c5098e103c2368311075e15540fc91d91b1229da067c46d040e15f40ff819d033e06843ab84c706220d1c3cc80cf0e0213142388473108e053c28f81131a65033e2368757098e1c040ff838b1286081c1a3857d03420c4426280cf021e076c4a781610d32211cb399524819f07fc0d082070afa06743cc819f01121d5c17680ce87f3284c1fc89f687c312c449340fd998617e408086fe810303f4236808111ed0f46188957a87573b7407b8e2881fb03b41d5846d010203f41888097012605740af8bd316260d2a07ec0ed0c5e02041d580fd08da0c443138d870166032c06483d107c20fdc98f8a912ad2218c5e98163083a109c43a475f83ce1dd2317c08101fa11b4076831106960cc404c86271b0e02cc1fb88748b8b05740af93c917a50eae07e8aa901fa0eaa1e7c3cf08ed120e6f58bc488ff0cc41a543ab952e2dac5e24215842a534a0e7c32d103d05a606d80d90e3102562378160810311b40408211065e11fc0b488eb2ba611fc236808102d223ac18882110b9a08ec26380fd012a0404197825d0c46187c90b9251040e2d141d54169898e11b407e808108fe02541088311039e233c03b9217234a3a340b484799b76253a0e7c4c701fa1c0404084c708da03f423f809504ba040419782110622131436f8cc3039e1bfc0648a9108ea128c16b8e84839f131c23680fd010211fc04a87110dbe1314362810104220c448c38505083611d40a7918f23c61ca46f885ab039e0ffc14ccc051882328a0e7cd9d28561fe204ac101065e0844188922708f2156c481847b11d6173406580c90476120c0d984f30532073c04a894306190a66ae58839003609fc91082990619120e1089187038a120c0c4447b8e0211e4913832f062211ec0e7936304f609e46c9894888f70c44197922708f217142ad82110c5e323420d95cb1072053c23d45c584223bdc2e2462fa44e11e42ad890302020cbc1088311234a08ec06580c915221714ae588390366006c23d84a31a5d17161089187038a1414241cc7117a511fe236808102020cbc10880fd0622131c081847f02a2207c2c18483052e062c38086a328c63a1a241c08108fe11b4081821106220cbc40f80fd244e17144a4447b898a1b7c23d447f88da0204108832f01fa120c23f80d7155244bc26687f7152e2b846a394f888ff11b404080fd244e11fc30d91a50b8b02cc554893088ff120c07e847e890711b404081030202084418886f91156120c14b85f90e223a34258d36f04fd120e236808102060c4437c84c5020208441978e8501fa131c913848318f61b7c3cb8427096249a409c8a97070630c22c1c1d10b050a5e10883110b8909f612e82d682d31734380410380ae2e642d593e4812b09ec0e88922810305a41fb809501fa11b418884c7068e09f407680810df21024317808302be057414b80b3020623b2317c4090c560c4469b888119ca55a46e483ad02a2504c5a2408181da103c040839b02ba024c04b8bd3083a235a040c0ed068e0c44380808108673394ab4824182a210ca040c4c50d8a103c8188399113e164c2e78529045e18bc1f080cb1ab62f4c12080808cb7533449044278d8a109a317c40f12aa0f4411e416981da05a2117c523288907f61c4855108ed065e246927482d3025407e846d06220d1c11786f904fa065c55485cd02d2057404b809302be2f4c20e9325023208ec0d981fd09de13c43038ea482d317344358595016603240658a9102c2046c3af861f0b0215d419080230836196c1d4847708e60dac33a864923721a7424e830d2ad208b48d387450c5e05a43a78851194a4bc4551465b99ca0e2c1ca865b0262176c30987c519491d7e8188ce5075d065e236827d045e0d1c04a80fd06221d7c04b809302be05740cb8bd30b9a10746ce81190ff213ac11f419788da02541a3822f04fa1d7c0ae815f06220a5c41f8625046a065a41fca390152084c04b921b08da1be404a80fd062221ac90f830d12ce) (ReplayFast.packedGroup 6 0x22dc4a4845f17952526690845f136d0ae625c84cd2cca1fdc3fc85bd22d245245ce816d0d9e088415c48bd929212e46ee8b31277e4bc42a1832b117a267459783ff1156177c26694f92cc605b40b585bd0b6600d408f8b2302d22ea24a4c9b5097225249fb4a2d945a293c52684b71a4225c2636c46d178a218637a833110c12c8e59189af285e2e72634d4c523e1048e18e84b90fee1fe489e91692a2a44740bb812302d9039608f80e4987b1fe461dc30f299130d61fd866091870184461816a981f033c0114a7985f229e22dec5bd0ff12ede4b883ff14990e0e0a08382966326fc5988d2117c12e663fb87f910a2452496491591645093e25a8bb7099a1fdc3fc885122d2255412792c91b562e4a127cca1177506ee0dd824e84ff192c13f4b55817a02ec5994b3d87fe3012100c20119825052589cfad2126116c8624ae788fa316247fc3ff11fe13342d587f909d654ca563c1a52add17860b686cf01661782472c40911c92abe33e8ae2954712d45b78ca308fa4fea542cdc50d6129de6a18fc294df19f44ee4a2b862653124f7c40908bd21d65a78b410b7b0c3ca6241098652083468e870d28961c843fb87f91002179c33e85bd0f3a45a41a68875021205aa4b3c47d1819259642a87f92592592c5cb495597c24b245ce46bd86261af2109c21322f125261ff8bc292674fa45b847dfa7d22de2230c67d25921f7c2304659863e24ccb0d847d07f61962115c68b04551af633283772c761b0c35e82772725196625a8343294a529c32c87a6927719941bb963b0d7a1b0c13b85730d6119664288517279e1b6c33b86589137165c44d4931aa063e3a495c8d904c50de6257837892470c7446d48eb829225920f1c1e31c2a40840f48fe0915b004c007815683c722b40f181ef1c3d22b683081e11c991fb63f688ad03d607b472548ad9c7a07bc87047eda002407c0f88e1283a7074c16847998aae008a3cac78b0e251df62d18cfc8c770bc445642e384e6567c2c98d230aa21e52160d3ff00fa0ea2134c14105822bda0f9c8eb0045064e33a8bbe8247041c09180e4818724ac3cc40b7897e0c7c1a18c350f4e1ea43d6816d02d644f4428877d016e030cb008177277e4bc4083806104d217a42f3824904961c64006872b0e2a0ae431d87ed04e2064c171808703e5248636782e122cd246e094812f0039240e32b88a322fe570a445c8471115060e0c181850f3923ee0d3801c877f55ac1df939a91df179443d48ed8ae6062c1f148eb8666070c0c38e088fdf12fc3f7930c8d1b12ac2224325864a2bda1a0c31b068113de27b92908be71bdc2f9868c91b7228c17192ea8dff489cae98cc30dfd08fe11f875c91af27bc1d848c9a10a39e41e390a09187041c40548bf8272110a3f0c0bd0fc122de5db89b2915712dc3a791690eb221443fc884f277e481c26648758652512c3d186770cf61f42435c21700390c963b18857064908fe8b49149047d20fe57b8b3c843f0cc410f95fa906f1bd498f4835842e1dda413c30105e60a923e8c2710fa1207ea01801c81bb03743fb42eb863e4d64a8d82b905d61b3a27fc4ff061609f23f9c31f063a2a323f8c9f327d22d8a3f7c4110f991f162fa91ec840b070c102479990a244f4b008889027254da3bbc33324191abe2fa86ae8eeb517451a4757898a251a365cd5b003908feb1e816d023602cc15286cb047d10a61ff842922b11c7e34b889c8dd31be48cd41ab896e2a6209ac667026a06aa35dcae708e11abe2ba86348c9b505c4d3462f817a03144d64587a7ee2dda2c1c6bb1405158e7088e008a3f22dc542451d807a4af2040d271010113f663d8d4889630a6c636449b8626324223fc397106911ee37d95b288f30cb468441f783ee30f2234c31d14dd10ce03780ee87c31ad46bb43dfa65e2b1a14ac33305290f7619987f086d301d490b43478a3a0da2176c51326650ba62ce882685cb0c74a8242a983da0b9214bc1ed268909f61898776845f07b417441ff86360c645c941db86360c7c18e8a4e839f2f5c50141a1820e03920cfc4b914e5055615485ab2841044e4f989f70bca26ca087c5e518bd03f6a2e89a6819f0ee4b114081a46e21b2037c46d062201bc197834b08da01bc06780810df21fba067c46d00de131c067815101fa043c23d8701098a20dc351827c821f05442c1832f02aa283c6468587242e469207ec06f08da033c26380fd0e020404197831102aa1a5c743846881fb0204236806f019e05441978311098a20dc35193631a8a35249ef827b099a03f44a484eb0ff1033e037808108da131c0ed80cf0e02040419782110b0e330c08784150226059424e918f152201e423941138b0e1c446618101065e084418881130b9e2abc0cf95d30c9a1bfa0cfd1831a1e09fc357847082270cbc1088311234a21ac24d95d2821f35a46a88ae113f213f44e340cf83b611b403784c70e02040419782110622161c14b87110bf24da474683e104710246742842680df0204500806f08da0c44067834b062e02040488a03119222741fb86752421033e040846d00de1bf4500409188da0f44037c46d01020c4403780ed0c0626d404888ef263e073a048c06f0122131c067819f0e01033e263806f0e0201bc301810f0102044c067406f88da22ec040810f098a024421983310d8a105418881a11326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221e7f48887157d1fc641c8c7b03b115de2638fb9026a11b41978587025a58dc0b087f1082a536c333865f031215dcaeb8265129a239467d4577829e03a42bb821704c515de20a814f1072076467d8555091a15dc59484cc8fe3058409c812d2c6e04d43f8898d130626541918ac302e91fc62638fb9026a11b419795fb0b0e05840a783090fe2575c13283010c464d6c2ca47f1898e3ee409a846d065e57ec2c38161029e330c0749585042e09dc3ff86230c3e06241d88ebb2b59161e2c3807b02c1161e09689990236161cb1487f100ee05ac3a7913d10a22c244448a968fe316541fb8d028b0f04cc07796371236085c50d830b99b2562cacc8c3080f722b4ac282f904ea01ea184cd0d03b20c042fa87fe826b131c7dc846d026a0ccc263812d05471c041a5413588da131c7dc95fb026a046c171830b0612369c151413584e6493c199939f262e0584ae295851d76250c0a88cc3162e161c32f8a230269161ea8f91cb075a18ac1d442e384e6493c41a891a825b3414236812d0266234c0ac812f02520b8c2638fb9066e0d2c2c384c5129e2df441c903126421fc47548399072a0e2c4708d3b0a46221443586df015a13f467a8caf07e52df623682e31a0a04b4099812f02b20cdc2638fb90696161c4a784c511a62e645db84768b0f234c26380ef16fa161c81893212b1211f47598b771a4233222c3c4c710722e64691852728fa0ea424a847d07ee161c7594b99a91a2202096c16108da341417184c71f720cdc4698d0f025a01ec4a7814f17320764af5903080f722b40ab95852a2e01ec9584d0f85c6341446984c71f720cdc6879031110220e4a4648d391a6340a5ccc33717320d2a681d12f13324fdc55f491d8df257ea171c4c704e6493c7dc86c5106a246c68195c5262e4e7c23682e30cbe03a428283370d8a250c48e826485c70b8c2738273249e1b1441a891b262e3aec9cf951f23960eb2687d5eb0b26348c27d88ab29853436ac28d0d054920d60b288349437132c3fb885116124b245708a1a9a1b547c00781d88fff525413384ef2a3e330c3ff4d09866609cc995924f247607449cf93172b8a190404489431a4934162638d03878205ea4c3c98719fb51744fa4347868e46f428e46b18d621afa675c09702c1331e7e2910d08ae441a3e8d1490d9e1b341a6879d0a2e165c3e84a3f930a4fa451f4cc18d220a525e5c46906852df625a8b7c9733253c5cc851b1795324641c954f18f7157c23b4b99866e1b7c34c8b98929f17ec34f894e98db446c2fe4bcb8a0a253a5dbc6df11c21fc23bbd0651c4a07c484542a384e61ddc04482a297531bd43ef43ab875642525d0c48f272d2e6646c9494839b42d40e68e34971f0994130854f11b12d7618082f3126f567ca5848d3a3fa234c4cb48e5891a559a357c4090d5e039c472893690d721acae54ac786022b1c46c4949861e187c9bb8265060208642aa959f004524ee8568d53218922f62be8589004504d6b0181351a0922ae18082770a0a098a425c6c50e011fc6acf8ea8879f0f3c23947df861e57ea3c2c21722f11dd665c83ff14051ac627984ef0d6118b62c8820881fb03f40774167841a0c9c8ac8843109621343ce87850e4a09b411394ed02d503f60b3824f0c5a01bc20580fc8dab4fe4a0b462d80de1dd20d4c3bd035250aa0b3c6d5049e059c236806f078218b43ef899d13da12e4a80875d22d24fa45b247df878218b403789ed097254043ae916927d22b0c5ae462d9b9a01bc19384b90c5a1f7c3f8894913f11fc606f88bd26b91f7e25c858302ee1d748b48ac30fbe2822316c62d19491b560b3824f0daa01bc4f684b92a0200943ae91690fe11b56127846d02ce22ac6e686d5064e12e449d8965158605da49dc4b9004a24ec50148ab849e22ec6e6862d0dab328c01289f88c5b12e45618d6d1401142e455816a82cf11b41278a971502059c45d81ab0dfa4b4c2c58409113a193c33a850b0d9a18b442185dd10a21b5454c4167954a01bc45d816694f32acc597898482cf293c0d58a8f146a29e44c2832902cd293e5278a9896634fec25b8ab4965f50bc51f4b299ac61fe2593d42f152910a62148ab0964b16343614b238c6618d42b980e694f306ac50693f6949f179454a4a4da38a1aea516c4b9284a4fac26591ad118526e6052801c92cb2c2c4ff493fabba269a49dcddd278523be421884d227a1c946988174916f16dc477419f833e3482377c32709724faca1284cb00c203843fc914922b2241a2d9c1b915d10ae6506897a849f2e3c11fcbc508da0c3c63682b9049e1bf464c893f00de10cc17c82fb062e58c449d823f2992259211fca4f17422bdc0a0823e849f28b445b82b9061e01bc21985b30dde56644d7824f172e255633294388b670cac25b847d0826592c6ee94250e1a48e4390931d0fee1fe42de85430cee1664051913d22d20d344dc89551b5616cc5bd4a4184e60dda516c8b7057212dc1878433176e13343fb87f910a24b24a628a40916f0ae45278be1097210cc4df83ff099a1fdc2de913d15ee2e8215cc2b9116e26744db8935165126761878a7906ed22de59382b9148a12e445b89498656377436c88bd8cea227245bc2b9126a26fa15cca2d117a12e459882b9133a2cbc5948c9507fe04cc59284cd11be2a945cc80ee857312e4a2e82b907ee) (ReplayFast.packedGroup 6 0xfec22f8b64818304b425c87f7227a0304077813b02e709cc19981c30e96493c1688bef003a04e410b822902e504ee57b8b48818304b4140807b01821fe48b487f7227a12e42118b41064605d40bb88d500c204ec40541a3825a01ec09984c7043e16c442587010e120c3c28580ef04ae4c5c41a82730e96493c0d142578bae2bdc3ae916922924fa412b45d7988e50bc4ee45b1898e17da10fc21f097213345c483ff1355142e2d886670bad087e2638f4d0ff245243fb913d025a12e4263850b0dce1d843aa821f02f51d5626387010fbe0f02373c50b0fee44f43fc812d097201ec09986af0646535c0ba46afa29245a49f4915913b517de3ef817a843f0c3c10f450b8bee04b403d850b169e0cdc3fc9149061e1b3496f86cf0c9e09dc2d595572816069401181c71155199e3628133082a13142d891cf0ca316ac02b8d968bef1fe48b487f7227a04b425c84c70bee0c3c3ef8651043e1c02328c7f922d217dc2eb87f7227a04b403d850b0b6203bc57b89a11b562cfa2fbc9a31b562d322d8c133061e253c2c385b12aae0a94b1081a504ee141464945b1866e199c32f85050046098c9bb85a9038a478a2c3cac70cbe209a285c4c70e021f7c5ab442989fa13320cfca3112ee067c53d4425ab32050411093ea8783456463a42eb88fa56645a1422196f211f45c0420b96a211f45a940c1866610a203dc07b0182269a0c2c83f16a5048e18e84b909964fb49f587f922d20d3409188c28183030403d897a8183030425c84cb0ff245a48a486730d9a193c0b5811b030a1fdc03d84c7100627a41978193104e2b8450a4185818201ec25c84cb0ff245a48a486cf0ce605ac08d816d04421b3432791590fee279c18787f525be57544ed40c180f625ec060820b0309068e0d1801c8417005c236418580f6281ca2e8185018212e403d8ddd158611b4197812d026a28544fa88890132163c99293bf2bf250240e285dd01ae207a0c2c07b01820bac14084b907820c749ac913d02ea05dc06b880f04161e740c2916b11850f060c989e485d751740c9833708fa1e3417586f10bee1dbc3578c4e85d727a40c9c30f1239039618e8f8f26b1030603d819305d609144fc84b9158627fc2db8877140654a428595f92c02030407242eb85d612e41e0831d004e4d6489e911d02721f042c386e7197a2bdc61b43c198b211f42c38c5a85d722ec4fd847d13f1064e1e084c70e021f7c21284c70e021f7c630831d004e4d64670885105d64bc40c98c4687830f0409a442598d6009c664847d19a90f0627384b913ba04b404c832311de095e8ac8a1080f7095c3d183c1097201ec26587f70ff222a443a8b732bfe41a212bc7a3078201ec12b84b909961fdc89e88a90ca203bc57b88750ff10f063d184b900f64fea185caf701dd0c2645d817a80f710945b8842500f61e8c25c93e911521d3c89e830b0b6231ac18783c1043e0c222d8d3f713b21d5c630430b8f46109403d85b119b203bc3aa830a8b63109403d87a311524fa43a78c61065e10a465d8ce9186110963d18425115216c432880ef08fa2da2328c8bb169d16c62d8828109722dbc1ff84cd0fee1fe489e9169229205ac366842f11a22de4b0088c32bf116c64548017169d10963d184b927ee0ffc3ac8017084a22ec55180ee884b1e8c3ac801709724fdc9f4874f293253cc28b85b110a244f41fd83ff09721dd449c8ca325e257e49df8651084a150c06c8b7b0f991d669f48759109e1d3c89e84b927ee22a43ff8ddb0bee4ecc60d8af718b51ffe42888a91bb64eac63195ed25e11e8e51a8a9708da005c59345f58d2e2efa2c3cdaf0d1e4bcca50850484af095c25c93fb16e110a60e195b4861312e49f493f70e9e0ffc89e8cd515ee311a151c2a316fd04b65008b7100f604cc214407b861204b4236807b16e212e4690857701de24cc65b874f0eae030c65d457788fa3292151c47d16ed01ee18782a300f504b6096807b010629f451e830f065e53ccac9864f01ae05740af8d09104e55da184c309025a27a418785770972132c3fc880122d205b48a492df0d9e09b413989ab04421e8c19189dc8aef0c244c14429aa92536a184c257097204b403d830908520c3cafe8323284a035c156832f060255da24ec169041d10a6197830f0972132c3fb93fb169209cc7c795e9171a1b141714309a7f62d5a12bc12d04ae29f2151c2732bf9095e51e93fb08522cc42598946826b131c759412d867611b2069c83901a6076203dc4c71f7204b4236832f054611b41978135098e3ee409695fb04ae01ec08d813302b215dc24e90311a6e187c47282652b9231bc1844577825a1aac077857710720c2c24a4577a06234dc30f8da711c90c26197891b231e085c25888810c3e55fa03dcfb92bf60cbc0b0807b029e4c9418494db0cce197c0c4857710d609944a488391ae915de1978cc301d256140d8821711c255f44404309861240c430f87ff2bb6099212bc46d098e3ee4afd832f026a04b42c393250aee04cc097815904ae21ac431849d907211dcae4950b09e652ca12bc1590266131c7dc8cf5110e01dc03c84772b92234c47285f51052095c1e7849d29052396131830116ba56fc31848d3ac6e0fdc31184cd04c6532c3fc48879236463c8f182170962520c3f882630c4620a430d8caf07e2221c4c383fb15e5)) (q (ReplayFast.packedGroup 6 0x44f442887250f4a4bc40b684cd07ee117c0d1801511760c2c4e942578bc2358a117c1ab02e612e411781ad27ed08be0d58173097206b4b3289fe835b0fdc22f84fc835705cc2368017045e06ac19881ad2b62163c04c820924320eb496884150eae1ba418141ad84ae06b40c88a20835b11b40b9822f0356005c0d686f913de0344a6f8e62835708bc00b830f0b1e0264104921907620fdc0d593f712f50c3e0b9830f156a260c25b8c9527ee2504545430f88da05cc1178257002e06b437e92d30c9e1b34426872527d251fc4b6422f952a05cc11784b501de50bc6d0830e845f348418789412cc905ce0b9822f16d1127689e832b2bf212743ce4173845e31040b9420b87f64fd20f9c20b03e5161e23e85b0899f0ecc06d871c85a33484605422f85a208bc65242d1845e11b44fc8a8f126a12e46908ca2845f08bc2f682d1285a4e9a117c5bd08da4b4c37e80170b16133c299864f06761b34424884d0fb61c9411780ef0c5e03449f492d30c9e1b3442687250dfa228c2c38972845f11f420990df2222407411784348c5f1bf443c45f7949e29122dec5bd0bda310425c80171a4230122f6c0170baf31044e345bd802e16f44c18c41285e296a2dec01708da16f462085d68b0f161c4e2847d018a505c4e689fb0e9e22ec38f8e81139e57fc4e045d794b6348425b84b514be22ec52b45bd988225ca2d8c1250b61161e4b98587138901de03b80d28b6312e48cb84ca8b0f12e436a450b94ba2a7c1bb8aa689a31a4c36044c98656509422b935c88c34c2c26683fb1351116e23e8cc8884b2a741bb8a5a87bb166c2f6878110490f0660393a719490dde27a964a86930cac1938bae861f51744bc42eb912e36aa14ac8550eba1fe414a84ca85cb09bcae08af685a3005c603420d82ca0832111c2e508ae088a152c38b02610a8e89e8851052b1d44b00426d863e2a6212bc01714a908a609b816325c9089ea31833311d60072110d533239d087e843909f08b63e7a106c4af09520edc1bc420b935a0fec5b341a58ff2069440041f3935a19845b341a58e4e13420d1c62f13ed067e2ae92d683272cf44e3418d9f3e425422a908682e7005c59a416788fa1322084d36b054d037646c85a881830504230401788da0c3c0608ec3061e0a0400b823f02ce083406e80c101fa12d4084899d06ee09b453c888d065256ec4c041098502005c07e810908fa059c06e80c1047e25f45508917126a2a72084c281002e03f425a84cb0ff245a40b380dd047e042451f4167946a0376236817308da037414080c1002e03f411f8167031a11f4187827306ee53dc46e8a08831b0c3c14080fd096a31a20b3c0dd01820a0400b80fd047e063423e8167133a53dc504959913ad059e140801701fa063423e830f01ba030411f81672ab20ddc0c7826d041a0c9c38a879d0eba1e0c57b94f5044e276a0b3c30f29ee059c502418d81ba0a0400b823f064e03f4a7793eb028204244ef40dd8502005c11f8327018203f425a844d01ba06343e0869102724fac0ba913d0f4e064c1a1820b295653620c9c30f106d063606e84c702f609cc14080c1002e03f4226830f06ee16f468e88dd0441037606e84c702f605ce43080c081bb131c0bd8281002e08fc19380c101fa11340b9899d01ba1094a7789a082e70a0400b80fd047e05ccacc89a12ae22d1a0b9c9ad004a2e2a096cc8726ce322a06ec44d05d60882060c0dd01820a0400b80fd032628d406ec281002e03f411f80c102662dc41938423096a53dc0c286cf28ba45642d589f506922842060c281002e03f425a844d0182562c51a93fb13050306140801701fa113411f8327018209cc06e94f7026a34749f587f9100204e48b4872702d6459408d89e9061e196a06ec44d054653bc4d540c1864e113403d813527d605044ee407b8aee53ba00bc4c71e9a01ec0d194d92ab206943328133104e030400b945d01ba0f743fa829503e6067c538818d2bed037626381a31006005c263807b0346536409680ef096a03040cf8ba902e61fdc3fc885122d21abc9648a3e802f131c03d81a329b204b407784b5018204cc518801711be2ea40b98a2f01ba29e20fcc9410999071e4f78ab08347030454b4193a8ba2a2c4f784b51306348455841859086213489e872502ea04ee89e81770306230a060c0c1098e200c03d80c1097204ec0b9c1330cca1334a1884fc8277131c7a687f9229201ec06094d90cca04cc09d8cc10ec21fd41e08b588277131c03d80c129b204b407787f7227a2bdc3fc81330d5e06145d4813b169504b60998aa50b2202640bd87e702c2005c237840f075d03062638f4d098e05ec0d18193065e0c3c0e380ef018204b425c807b026613341fb817310861b3432786cf2aae0a9441385ab034a09dc0c4863103f2098a0b9c133227a04ec0b98af71891071e263817b061e01ec060812d034612e409984cd07ee071c42186cd0d9e193c2d59557054a069413b818928a5071e0d18193025a01ec099813b2bc2073a060c0c1025a12e43fb87f9227a45a48a481c701de2bdc0b98c21025a068c03d8133061e064c09d86cd0c9e58ec9f489de838f0304263817b00f610543fc914922d21fdc09681a30266064c09d90830d9a193c42093e913ed04ee197830f10a244f45708889038e161a060c4b900f6030426683f71356) (q (ReplayFast.packedGroup 6 0x12e409a8d691412005c18980fd1586592c57b87f9298a277a089c24f0b0e2f32012c025152a1ba425a8167025a044c1ff84cd047f1fe48b4914902d605b408d80b30d9a4e1c36741678dd2044c0128167047e245c1d9c1351531059e089802502ce245c1278377148d059e25a83ff026a2a840b38a5e825b04d408980251bda245c64a8a4282271ba409a962d004a26044b8898526ce215c3d28855229237944bc964b12fa24241fb834e804b12e4089823f01fa00941fc8d6d08161d7489e876322d245243fb88572c960eccacc812d0992255421244c9881635b489e87f72c961d748b491490766566400b8313298a30da096c017062604d4613812d1482326a1d9c135193a332c099836b0bc2577a012c113047e009411f80fd002e12e41d98133099256646f293670bca215c04287630f4a04e4afc92dd01ae13d40d58cce89eb005c18989d31482068a264c3b3026612e409a84c928be2852264c1352cee27da1d9c017043a03f411f84b907664d9c2f2885510ae02143b187a5027e57e4b2580e110fa241a1d9c135141204d407e823f08fa223c377411389922f0c37483f909ea132408983bd07fe0cac12784b9099a4844a7c87170fee1fe406d80d90bbe44f4b0084590f9a0ecc28fd16902d60d3457644f5899204d408983f917c213d45e7813517c20ffc25c84cd0ff245a4b3185ab095e147a27ac24f07fe12e427a84cc89930fe46b684c90eba044c5b585ed07ee45241a745ed9ada55c489e87f702e610ccb258ca28993132409a8cb8899300941fcc9b50dd20bac1fc89fe844712e433985ed04450fe619384b926ce179445b8855010a0d3426442eb826a280a089c11307f20bac64a8bb085d712e409a8bbb05d62f821fcc345026a35b420580df0eba1d8c8a48857004a03bc5b58c9d17fa247c9ae93bf002a19dc33d85e70d9a1b3c32a8b87028d044e25c8113137659dc4d9411389721c241a289fb026a00541fc89f3022621c49b3808510aa1326264813f12190fe61a289fb064e0fe425c87092b3237944ed832d0d220d42384c13513ee59dc50943f9868a27ec39284b9026a131c384870707f2271c48a867325f20a8c36687a70c9e2114a5b899687f304d41fc88e28e4b04d450a8a111bca27d2384c1351bcd071e18d84b51e9e071cac546ff99ae11d2171c313106a0b8c1399317249e23ea375c4af045d17ee1ff83308a3f358c0b6849f12b9132e4f38c3518a50f464c0967712f10e0eb3b89e086af0d1407784b513d230d462a4135826a11b21a2c06f02e50cc61a284cc83f312d40fc41c7896a254469481c6826b05cc1ab810106ae04d40b983d1032601bc07784b505732f942664135826a0d5c1e8817306223b0c219893d034712d428f84cc826b04d40b98433096a0f4415c8382826b0d5c0b983111d8610cc25a806f05020f4465b84cb08fa0cc48c385fb026a0ffc26687f70ff244f48b48af7034630e22fdcd2703861baa198c17306220d5c761843309960cc41e88cb70e1212d403782810dfe17ec36f8725026a0ffc1c1c74b099904d609a89dd035a0e0a3a5c7f906ae59840b94725a8c623ac6ca8211062246949b48e8a899705cc1888357086612d426546ff84221bfa38ec433096a0c44265c93d09951c260b988f706ad1ba6219817286af05cc1ab89b506223b0c03780ef096a30d41278377047e0f445dc8bdf179a13f61ff84cd08b71fe48b481a2884b12d461a802516d653bc1fb845b08be326a1abc17306ae0c442128ec3004a2a5a212c06f01de12d41ab8c3507a213f45068a89099a1fe48b4914902da05ac36786cd0166046c2d5864f084a30ec52d442585024df421244fd96d635b41fb84fd15861b9e22f8ca286af0d5c50043d187a205ca134d5d71b21091e12382688dab2bdc61843fb87fe0fec54446af87d245e2146c281031e2d14a1e828c84d309bc1918268851b0a340b54693a5a2081a348d13d10a224c40bb8249277d19ae1278c41174d199e1278c41179d04ee5fb892318f1048e3fc916902d61fdc89e911d22920c7425c83790d9a048c217813a82470c741bc81228cc32b4c32dcc4115fd18be04a86c08bdb0a8c43945bd89fe3012087c10f18c516c6529930b14b513461bc84cc893b59dc6394461982a326c22f8c4119910de63fc87b110010d2613995c4861f043c5d2430b8dbe11d2181c2df298d0836106837884ff15e4268425789e6222a110c31d0691084e1278b90802b087400a40fd850203f20f9c11704fd06ae064821283530e446df4173802a11b40b981a9146a12e461a81ab109a1c9432641ab8d9a193c96989aa835300540d58b5a82e700540d58221097205cc23087f922d236ac0d44173802a11b40b981ab044212e400b89a516c62ccc46283ff004a598c26685ad0fee1fe48b4914902da05ac36680b9016a046c08e864f0506447c223849d243207cc37a8c1c844328cc4b78ca11475068e1b5816b02da046c05981a3286214ac110422f88be0dac1fb822f099906ae0d5817306d612e40fc84af045f1fe48b4914904ad06ae0b984af002a25bc6d0836b08be03bc1fb8409096a133451d88ff165100561178015035612e41818aa927ed0c0e117801519f908be0b989ef045d068ea1895df082e19aa00ac173035612e4236822f25a62274327867528ba53cc3668843109a) (ReplayFast.packedGroup 6 0x68e00a8cb283270e6c12041858dbe033c4234173863a0d0c3d49149078104d6710906701f239a2096c0f71da9048e00a906920d6418c7a092f7085a46d2080c4c5061503f615b92f081c300544fe40c1802a3172050c0151525007e00a801e80f70054616406f94de2852012c4bd1b05005e65a8015802a005c012810108d90056060806f004a05cc37484b5002a0c44b3c807b052a07d44b3897313de061200ac0c1002a1ba403d80e10c1201bc32c80a081c31ba425a806f01c21fdc1a8964b138a1bac4e440e180de01ec374802510a24b244e0825112e5030607080c100de00940b986e9062212d407e8abb03ea1fe409185b081fb1ba425a80e1004a05cc188806f026a273c60b8abb07fe58aa070c06f002a1ba407080fd025a19645f8412d81c203f464a86e9096a030403783ff1b7a133411f8be881fb038437484b5018201bc4e189cb2c3659dc1fb845f138903860378135139e2fd44548a5e818301bc012807b096e038407e89c91816030416883ff05722cda070c22300f601bc0c980e1053236f45f540e180f601bcb0d89c2818327245f68dbd181502860378bea80f704d4604806f80de093c01281730dd212d423e807b0142030407083112cf22aec3fc84cd07ee0ffc37340e1849e01bc03d80a10dd212d40128173042204b42e680e1063e256c5d583790db21774266867506420fdc31989531d4a16342b9857f0d720f8c2e5802305de08f420f8d1881c30384127412d81821ba423e84b501c20c7c6de8379099a06b465140e182462b9c37440c18dd211f40b98025018207d4091812c81831ba425a817301820c7c4ad83790bba13341fb861d01c2162c75240e182462812060c12301c1028603d86e9096a05cc0378025014211b418881f5157659e43fc83fb09990286037807b0dd212d40b9802501420c440fa967907a1028601280c10c12093c037807b0dd212d4122858b13c60c7c4ad945917561b642ee83f70a86113c31885ab0d9e54a442183bf0f9a02841ee40c180f61ba425a80c1063e0de421440c18706132a03dc07b0182048e25786e9096a08ba060c24f0dd211f409a8ca680f71ba425a817300de009409a80c1186a048c03d8311157659e43fc85031939048e37484b5026a2f5c19840c18dd212d40b9806f004a1c2406084b5026a0094122807b039e1334091898481830c44b3c406f8346093c01281730dd20c4403780c1034a2aec3fc81f8834b00940b9831100de1ba425a81f5030a260a060c24f0dd211f40b9802503ea2a7a037c6e9096a05cc0378025026a3364060845f15760fdcb1541a385d61ba40d181a5038e116c0fc41c78dd212d41ab831f14020de455484cc834b27bc06041a38dd212d417581a3077a06940e3824918e6118418f83f709a1092637484b509f9071e37484b5034a068c12481f8834b04d463b8ce10bf628520d1c4b50346071c0d280c1826a030450a42eb849e15dc37442958e3a0092127c22308d909260d289e88447009438e817284170e3c23b41c7893a3152089c77925c503860b9843306ee2792060c135068a03bc25a8c35193d01ee09a89eb026a566c62b820b02d9009603d8a4500f6009400a81730866038408980c1038e24b454b41c7877a18241118a72818303040b98433096a01bc00a8609026a06140e38c990dfa1af464a8a6314a64b2442a8e4120e5071e64a822314e1044e03d897a818305cc219806f002a18240968113077a071c49684b5044629d4b258ddd0ff24b240604223865212d48b293cf1e9e19643d486770cf6113c4ad94070bce059a0e3c173153e142c0e38a7d187a592a089c4b502261fdc3fc880110a21c9c9649165030a030464c8c3514c503060608a2b14c1061661a8a8a825b10cc25a897d2c960ddc6ee87f912e64b2418994c512e9044e465964b1505038603d83b2818329441bb8a7480f701ec25c80250c1205cc21980e10226093c060832b2b32061409691692292232c26683f7069e2ee45c988a9193255b2060c173097204d40608c35177624b45f1411381c205cc219807b097200941938d6d0816037c3ae876310ae044c9ae86db0cf619dc2f394ef089e1e7c0b3d14922d205b436686cf069a059a089cb6b07ee117c6b6875d2292102c09a8c9f146e044a070c1730866009409a84c701c226fcacc89bd049226ba070c07b004a27bc070418589720a52070c07b05d6088c0b98433064e566421184b9030a1b3432780e1138a0d644e940e1864e12e41a8818301c1088e012807b05d628040b984330846088c43b80e0844710ccacc89d3044632644f040e1864e12e41a8913d10a20a8cb0095f90db61b6468e8721145a04fc07085e90bce19dc3fc85bb0a3e13b2124cc9902f504b625c87f70ff22144151818322921b6c36c87210d9a19ec33b85970caa1f3a089c40b026a34a462b40c1826a22a45d7407b804a030403d812d049222a4335817308660c44acc811306aa2e5a124c6e90b0e093a096c1350ccd01ee060802529de03f420594ef1ada1d748b4812d02e601ec2194167816a145c5bd407b81be4d7433a8d6d0eba452403d88f90d9904b609a8c8b11524fa46338b7900de24b466c40fd88fa1ba2060c0c1049e31044db40c193f203f40b9832b0866592c060847d0fee1fe4a1293eb28961c3409e867b0cee09241bb87d081fb)))) (q (q (ReplayFast.packedGroup 6 0x5d40b6813f027a027401a800d120e1c643898025041e1e2c38a879f0c7a0a0c13841b986f6146c0dc420386e2126a0fac3372761073679881e7102d06e63e2822e82e30c443bd93070a4615ca092c6fd0345038e07180c7824a06b400b80c701c2068c37e81cf2ae20282092c01703ea0282071c0c70dea068a063c0e1017e0c44abd80c701c6007c18883232cf21914175845b05f20bec18b8125097e05c433a8969037212246af80b3009605b42dd81b2837317342848325044603ba071c311263e1004b3c83fa818f0c4498f8203018e0ecc1fc943f17aa19143ae81b907fd031e10180c706160de4a1f8bd50c8a1d740dc844e818f080c00f864501c6031c1c18351287e0ca43ae81b989d636ca063c01705f60be41228311263e007c092830302e2123c2468969018e2934ad840c781de031c1df40e381c60c4498f8245003e06e49ab946726e607320dcc1b9048a007c3de838305be409a092c31101c2007c149812506ae0e0cb3c864504de084a149c31101c20f041ee96790c8a0f44137c2fb067e2caa092c311263e228c16a81250cae1d3c3a985ab227a1e3c1ac96790912063c149826f076650fc200435991461d3c89e8379287e0c8e47b8322867f16ac2e680e1003e0ca416a83dd17aa0f8a194c38317aa0d62181c2fb05f20c4405f8329048a007c0b889690a0e03bc06383bf067e4f2c18143bf817e1634592882b0c9e5554a988dd70b5646641df45078cea0bf420a87dd0a1212246af80b3009605b40d9874f2a6221442ee940f09661b720b8c6c102e21634476449b8dbe146c282416f8d9a1b3c32785ab0a0e214c08d816f09350b56451917f0fa5069617982f1065e12fc195913d10a205d4afc813901ae0b54aa993768323038c0d2819103f1178e03c8f82852b0a540bc847c852b342c0b98c6484f7054434e827b24d20a522f0c5b301410aee15d8eaa8b7754c43a785dd10a21b722dbc0af06190d3e05e8433069d16ce06f81ac8b630cdc282892a8b0f41942bfc4551f3115de10b9403016209848c091830ef915ce69188ce8a3f13cc4b0450ba6323fb207eca27163e03f45864503a15e183485844fd961e195c56c44f589ea16dc2da8ab889eb31fc2df8abc86ef0ddca2e8358886702ec062843289df23c4028914c89db58240d39550890b10b424244d194723552263c04724f105de263817682ab0c4ca5294a70c9e05520bbc4bf02ed133646b85928993173c26444cb8b460fc2264c36d249512d625a8c7e898f12fca3a44b9a19643541e38e7e896f0e5403e93fe896b320c2f28bb0861f1e24ac0410f861e043c5d744af9d4e2bc2163d0bd058e42d224ec467170612a20bbc5b502ed121e27795b6860f478463642f5959e310457540438086250c11dc30705ea015c2d5823b26710c1618280890541068600f80e082ef50ec1ad9529108600d489e818302ea06840bb4485a33e4bda240c5970c71005600a8cf888fb005447e446d802a30aa05fc015017d118600a87b688b700545254403802a100a227c015192d10ce00a89f0885300542404425802a1212202c0150809102e00a8486880300545cd43ff802a30921fdc01518850fe600a8c4487c7005464243dd802a2a6a1e8c01517910f0600a8cc4877f005454343b3802a29a21c1c01514b10de600a8aac86ef005459c4359802a2fea1abc01518210d4600a8c12869f00545b04345802a2e1219fc01514490cc600a8b18864f00542004325802a2ed2191c01517b50c2e00a8cde85d700545ee42e5865612fc34a88550eba4bc40ba8675117d0b46480845503da3532036c06d29150ae64e68a0713ea240c50842b789b60ec214cc6bf0e050a562ed8bd084a3029451c424f8dee466a124c6a30dfd091e34f954c845f062446c826683ab1b1c364802281ff03fc1eb85790b22161409081d50e76162c117899307ae1bcca3589d4847f06e40a08f8c845f04841eb8989136626ec4d789710b6a0c8c0bc8921136106ee32689ec81ff03fc0dd83d70af216442c2812103aa1cec0bc80ed0b1616445608d9917462eb476083fd1db60e949164223a91e36aa07fc0ff03760f5c2bc85910b0a04840ea822302f203b450e8d992935088e07f81bb07ae15e42c8858502420754076817901be16cc76040ff8b0a162c111812107ae03fc5ca422387ae30ba07fc73b07ae308c53283fd0b6a03fa0ffc0bb017a2ae20ddc585024203b42c281210b161bcc0dd8b0b1dcd06ee1eb85790b22161409081d50de61cec11181bb03fe0e9413c41ff87ae1bcc85083fd03fd088e37990ad098602cc111845d19ba123c0ae839d08e63eb4849845501dd088e059858502421bcc1d280ed0c4d06ee2c281210b1616441eb873b0376088c57c95471591088e65081ff83fe25620ddc2230e7616440dd80bd15e506ee39d85911322161409085912876213c39391651311048637981210375088e39d858b0b222be405e899683770cdc9af41218d0e4f4a08ec52915e9038e00a8b02818f19f419382e5048e0c9204fd41f28e64e6419f87a70f52194c32a85ad0b6a1e1c0c1916902d6047409082830f3a027c06387370e161dfc68980e30bc606ea0fcc01516d9073e00a8cb0838f005463e41ad802a2f02051c4bb063e4d64a2e913d10a25804afc92f1277e19ec22c87cd01460f720d2c0151805) (ReplayFast.packedGroup 6 0x2c42cf849f28060cdc9bb80530a6a0384912837b03e605642218c3f0cea260c15f829e83e711140b086190272260c101829e8373005407083c90a6a014c9128089265e02ac042810106f601fc00e8419031f4f9c25441018ac201fc1f483d307ca1e1407083b3003902160428609011214d402983df002a02ac13a83930ac20e5c03f81b903e648941e484dd046205840c7934b026e08a408883b51f0604042fe418f872e05841c992250792137412d807f026210e40c78f83020215da118c0890a6a014c1ef808f002a02ac0e1827504b606e40f983c9244a0e4c26e8179010a182403f81b702723e0c2328a91031e15dc37989c70407278c15e89dc83e7005407041b9811214d4029932f072e023c00a80850c120f7c05581c304ea096c12a937f09620584998825b04aa0e4c03f80e1244a13740dc8f83152215dc8bc820306f506e603f80cd031e00842328156810b0214044853500a60f7c997801504ea096c12a8561072e01fc0dc84b102c203840c78465239506e612d8255011e070c00a808900a64cbc29a81b504620c340f980e1031f4cbc91283c9253a497c2544085811214d402983df265e023c00a80ab038609d412d82550bba0e4c2b0839700fe06dc0c780e113fe48941e48179119a244441091cb083612a41df813902b20a741c8837b037258844c1864f010a0a7c4f5828f13bd0efe20d816108ea12c433a89cd057f27a415f89dc853f038417289ce853b014c1b5853507be023c00a80ab04ea096c12a839300fe45e407089ff003a2444410839118e2107c14e85da84eb0e4c12c40ab802a014c1c983df01da097405582598c6227fc119d22b07ba140a055c56125ae02ac9a583e501da094c12c80150112014c99785350ac20e5c06383bf092e0a7c13a81b50466112a13ac27509624f221dfc3e507a60224254841b191a486425881608767472c1e48d5a86b32e849ce83f108ea0ed45e342c98ac201fc7a940c788ca11ac6cb40ab818e10e4055808900a60054095829fa65e01fc00e80ad01c20f2425440c7872e05840448053265e1584055807f06b20b22055c0150956038200ac08900a60e4c29a8397002a1654055837b018e0a7a1c1c23317b1031e997856100fe0d641c18161087a04c405691cb2486109c1e480c702f50e0e0ac82c909560de6071817a859311149a682c886b3105496b429f815614d4029837b01124cbc2b08397072600542ca807f2432007c1e4829f0593478c21d429f9b0a4b5a14dc25905924712055c0890a6a014c9978397072600542ca807f0536486400f9225079202ac8f184a88157022402983930a6a15841cb80150536486400f92250792165424f80ab1ab64b5a055c053265e15841cb8393002a165403f801d01560a6c90c829f0962096407643119c4e38ac3078e2e853f16540b0846525ad0a6e0448053265e0dac29a8561072e0e4c04780150b2a0f7c0ce829f004202ac05681370536123c24b8ba10b9a171c64682330b86190c20d864b061a1afc2f1958d04b2068c8e282130d360a6214dc3930b2a158403f829b062211ac0b043119b2e12a439484ad062205ea14fc3970726165403f80e885370e4c96b8594802b014c03f8015014a1c4400e40158112014c9978393011e077429a8561072e01fc1ef83ab07660f4400a829b06f20a7c1bd429b802a0ecc0448053265e0e5c14d836b053f058426880a924850a6e0448053265e0e4c76d83b31f3e01841cb8e27002a023c1d583df07a207749a5929d053615bc409881523ca0b6421292db089a115c7a393bb213d0a6e0298393011e0e5c1d983bf07be0f4430483dd1b0e0d649bf801f07be4cbc04480cd014e05840bc829b053e12c412d86e505324a348e2435980a60f7c04483930a6a0e5c1d983bf07a20f7430483c0802b023c029932f011215841cb839307560f7c1e883b3077e077403f848d09320d6430480152696472c226929b084a1fa440a83792132427c29e926e86f30de407b838287bb48ac3078611216d0f4676f8e2b01ee425a1e4c56100fe22ca1e0d34b07aa0f9c03f81b517a608c411681611d3208a4ac6825b1aae05ea00ac08900a64cbc2b0839700fe0f7c0b08131087210fc21e80a90952472c94d842709821afc00a43bf9b36504ca3743b3811e014c29a8561072e0e4c1d581dd00fe0f7c1d98e271c560de41bd842308161fa440a856f0c12183c3088e2f1c5a167411a85d486f30fa41bc8e2c8767023c029932f01120e5c1c983ab03ba0f7c1d990971db601640ac8f4725b61cc416c91e5102a102c212856f084610bc226934b28de42741f383d524564cc440343b3811e014c29a8561072e0e4c1d581dd00fe0f7c07b8edf02b23a6c017838306f6108c20587e50fd61fa43a18735102a022c2b780050c22049c58a8ee087070fa477083798c220d662b7881323ca4d24212412da0ce04b471042719c7209c46fd8e5286af120c500435183fa4fc219fcbc50bca32ea19ec4cd07610ca61e490c8864b17d436b4323999a195c60c406f80de27ea181c62525150bae2e480e703aa5032149c58f29cd0a0e56580e684e303dc07a8df284df12e473d83c51cf9088e0568a488427123cb21420f89820cf209fcb55133d02768ee886e806b009c006c4bd063a550c44883432a2a529ca5287a70f5216b489e818322d2)) (q (ReplayFast.packedGroup 6 0x3f9439891e5058a102a164cfeb00c63834063807d005e3fb41cc8fe90592397c9ff844d084a1fac39a808d02b703dc0ad42c981f202340fdc73123ca109422693fe818f018c706802f1fda0e54014c0291fcd00be0318e0d1b5a031c40a802f059d031e16482db00c607ec1b58565173e35742b6856f0a22143c7f98fef29760f6c06383d307ca3fa440393310a150b6e03185650a8214f47ec8ff50412476a017c0631c1a00bc21342cf8fd20b640318e0d1fd60b3c7ec842501161134968805f1fcd0b3e0318e0d00ba022a164c1fb077a018c7068fe5059e0b6c01985130f2646441b241fb80c638342b281fb1fca0eb41648d4f1fb10b26031856504120b2441c42db80c636c2167c56500c60eb429e83911fe907ee0318e0d0aca07ec6b78f2300523f9c1c98fe905b63f6475383f5059e0b6428788151fde15bc30492cf0a150b6e0318e0d03f600a47f383931fd214c42b28fe3041207c48ed8ff50a7a0b6c2b6856f0a1e182428592cf1fdd0b6e0318e0d03e23fac0148fe707263fa4409881523ca0b64205808d084603e41bd804d1cbd07ee0318e0d0aca3fcc28881fb1fce0e4c03e8fe3041207c41678fd920fa034a167c0631c1a150421c856c83f7018c0148e0c80c7018c1cb8fe707463fb429f82cf03f63faa162c42d084d018e7f282cf1fd60df47f3806303f70ffc167837e82b70da4758406382b63f941be83a71fce3fac2a4854d1fea3f6403881fb0d0a508c0af815d077e0ccc1628f2300c649ec21682db19490df61ce8fed1fd6057c2308f2286c7102c8ce8362859f056c22680631fd23fac1678fe7073a0e5c2f18fed1fca3fc428584610a7617fc7918e5f00123e041e68738859f4c6c7f5415b9fd60e941cd83a11fda3f9c7f284611e460b3c7f583a51fda0e847f2839b1fce14fc2308f2302b63e04198c42500d20fa2167cfeb08aa056c7c040bf81ee4512014cfeb07be00a40ee83e7080100a67f580291f02115420040298662056402f8feb1e4600bc045873123ca02fc0148ff3085e102a05fc05f1e4600bc045872b23de0e047f5402987be020c6e280bf1fca00a41be83af0d6a1cac30282cf2bc6113420042cf855a0b3c1ee43e38c821ad41f1840a866302fc7f2839f0662136c7fb43819f0211541c0440f8426124a198cfeb080211547c083df01063fb47f1820903e2476c1988fd9081e10e640a82d907ea109e0ac8f22881f491c7f986b31fed100602f8feb07020ffe3e391e508490fee29f83f9884a0fa6811838687bf0f7c7f540bf9fd60f7c1be808306be0eb47f580bf0d6a0fa205fc37d01060d7c1d68551075202fc206803300be3fac1fc81dd253e022c7f987310c8247941fd842908460f821fdcfeb089a11543568f81059e544a1fcc37d01060d7c1d68feb24fa0fa67f982b388564a0c3dd91e5081502fe1be808306be0eb4019805f1fd60acc3da87bb0f7e47bc8f28735251e022c0438ff503ba154405f83e91d923fcc215840a87d30df4041835f075a3fac8f7928f1fea07741d4805f0c423fc42a2838707cf11547c091db112502fe2c586b7017d0ace1be808306be0eb47f592831fe60acc35a83df88da3fd2159c37d01060d7c1d68feb25063fcc1d483df03ba0acc2928feb0b2649f427d8ff508a64a3c3e391e508520f8e211866887bf3fac9418ff306fa020c1af83ad075200cc02f808b0e5647bc9478ff507be103c7fb83bd06ca0d8c28c84230f663fba1efc58f06610f769228fd8878315c419343bf8a8a15347f88e971fb10ace3158ff6836b0acc0da43b39d764ba44a591b6870703d407c8df686a727d42df89aa85ef1b0c36082f70c690c260098021083a0922182d22508b90bde3208798857f155c01442b385661d6c88b42bd8c9e453427e42bb82ca058c43742b388aa114c7ea40a3804e028a0e6c54103990a7e18984ec84931314124411d8aaa047212bc50104ad0a762338646851f0bdc1824247898a091a13ace9d23a109560078352846b255c2d7423183aa1a82106c20d0611086e10d82310cfe3aba118c2b30575086e58d8ed0841b1bcc34780ff0d81080e20a8dc124d2052c10641f3817e03820e1c6890e8106e624a845508a63eaa0dad0ff21f63f0423b845701dd037e2a88a0a815f3e7424a8457212102ae1c883ae811f0eb41d784071add021651080df158900562b0853500a60f7c997808907260054047825900fe02ac0709225079202148e281a906f606e42cf802323960eec42e869d015e197c9f78383036906e60dc84a8835348948e5810100460ed46ad801d04361abc067410190ba1a748dd93ef076e335a047c0850ac2023c30085610a6a023c00a80e10792014c912839309ba0214080408f8352005407083c90a6a014c9128089265e0e4c04291c50156023c2b0807f036e0ed42ce85a5281e472c20e929b08ca2f4c90c84790e360cd43018821137a31841ab93cd135506a600a80e1079214d40299225265e0e4c26e80850ac201fc1bd81a9281e06e620a91ca83531804080c6f70c0d021605580150112014c99783930a6a0214080837b035221b420b80e1244a0f2426e861b0f5506a60448053002a02ac0428101035208d406841a9802a14d4029808901560214080837b011e070c2b0839700fe06dc0dc82170162167c8e5802303e606a428d41f3842e) (q (ReplayFast.packedGroup 6 0x7e21a7c0ed0b663b9a0e7c6cf09021b32071c17b01c6073ca1781f886133b8c07b909c860301e48f140ad815a02948e042ff8a5a4b32165c41d09250866379833b059507ce06083a708c6136437d84c10952022417f41a982a207cc0bc824f04321bec0d44219a8b60c220d4c4c102a211d420e82d708ee18246728333177e13842ed8161072e0a540d441d395b2310458741a9a18642cc85490810a723d42074c4c102a216042c781fd0c4a187c074847727de0b5c23a8ce50836236464940e98c3e18940a881fd0b1e160434e83e10046033c0748493093e10742d4944710de0c0417d82f30432058449b948503a503a6312861f019e03042c786fb07160e541ce80e902c2136448d911b112a134411e8595134e32a443340e782a203040d48db502f20c24073863085ff136406083a7056e14dc94d815f051e176a073c15101ce07ce04b84c7056d039e0a882d70f661a74352818b01ce4ef4489900b06ed06a60a882d70d4a1a7431d96590352093c0f980c106a20d3c13995b529860bfc30385a309b2057c94d83ae86a3130420a84ab281e181a1a7c1a902a20b5cb2c81f30bb60d440d4824f02f203046ec834e86a31a9412784c108c6181c26c940e869f05440d481f30e0a0c241a782d70d4a59641a884c1055a5914249848f093e128420e822902c221bc1f2882309fa0f8a1f2c5810c4a187c0678230869f1304672834f2c8a11dc247849f094255e4114816086a306a4184815106a2013e0278cea86a32d140a880c106a24e3c2e581b309e248f21bbc2b701da23c40f9844d02be0a541ab83359e123bcc78384851d450c260d4858f0132081c0d481f30e0a03042c78099056e0ebc15cc015041107ce38f86fb02f506a60a881f306ee130415c81790e0658e434b86d707120e2c301913908ea22942c880990942128c15b84c71ade14c407681a885732c04120838925121a8c1bb83d709ce243c19a830903e613040a88db519ca229404c84db01da138426380492496165415c437787ca0834273890f06ed0f960f981510e021c1c34b86d701c644e445285910132246410441f383e605e48cd860303e603b426087651dce430466885f7021e12d45858221112109662ca825887c7018c8598f51055241ba1efc16502c600721eed50707962d6a19fc33f196d0c8e6858c650dda0c8a1edc42f23a90efe86783a3218d027e18e809f13150e06195817685ef33dc17b437f817a02ec5ad41958a2a06521bec63118fd08062c68b230c6e1724078820086ef176c23e80e101da1784771434f99ca1aea0dcccef1b1a03e468840af837202ba1a2d1e70acd0ca63b387690ed50c3625692f485cf346c54742dba42e478c1f942cf8e0642b2165ca9716e2009c63042c587620b141f742c988e21adc1d742c5a36e167c2bd41138d02152c089883a85871b5465640a398be32ac5b780a319710ad6260883919f6124a137c5b70951094e25c832904dd08be34b8151195d088e7aa9085215a118485a41c78866034411b41afabce524a0d0c2ef255d06467d684552125049629685d0818310340d082230182038c0e392d3035e064400440c1881a06841178409081a038406881250b1e07740e382530c9e52dc060834f0c4618a43788e751ce639c400b85970a76143c2b48811063e0ddca9c86530f4e060c4024253881a049406081c704a61bc4aca8016838f08bc20680e10812049406083452492071a14dc59710090496206812504a708bc20480d1081a03841a78e78846f1bf473c422f881a038c111c40d02f507ee21d915a82b7025c04985c48287476c3f84105a29a585434640c789ee17bc49240bf809a3ada02dc4b1026d00ce25584152712088c254402f82d653f43a7864f10a24f1435f402d8ef21faa014c6df116900260318e0d00123e047f1802f041200b415682b11fb220e4014402d80c638347f1802f1fda07c47f580091f02016c016808b0e561cc430291e51e6210947ec844d08aa4b447f3402d80c638347f1802f1fda3fac0048f8100b6000c01680331cbe3f94043844d08aa3f9c1c98fe9017e102c211946f1fde143c30881cd25a23f6205fc05b010e11440f887e30fd61d1c39a879b0286023405f82e6810f1d34212402f9fc6018c70680091f02016c7f5802f1fea1ce423682b51fce10941ca83990fc61fac7f28fe90c0a1d1c39a80331ae2257c0a280871fb23c8c08280f901ee01fc72f8eb1009226e2017c0631c1a3f8c01781e51fb207742a88feb00123c940638395073220e46728fe51fd20b2c01982b31fe61494320927d045e19a42118363077a0f1c72f926302c1031e03180291c1900be0318e0d005200247c080631c1a016c7f583951fca00cc159808b1fe61cc429291e507c500260318e0d00523fac0318e0d018e3f940178fed07323fa403e80330012397c07c815b03f6021a0adc2c903ba018c70680591d6200bc7f6855300ba3f64a4480c71fca0e647f480091cbe03e41e3807d01c2056c8f191b682b703844bc815102f227ecaa189e080130b240ee8feb00c638340638fe5005e3fb41cc8fe900660b3c162840b0fca46c43a183670a323fbc0ad855300fa018c70680331fd62e7c6ae8087000a016402e8eb11fb20a6c004948928463c8c161825325860384186828102f208dc18a42c5858a3faa167cfeb018e) (ReplayFast.packedGroup 6 0x168418a81a704520c5ca0a8b5f066e1b846c780b12a6a0072058c009090e113400c80b123b248d4a8993050246208c6288ad8821305e41bc82b5049a0cbc08f80ad0e061b140d385ab264a095c1818317066a076c8c6835b01da17ac23381d102be0264084435b815a174c2d0918d090e006424f817906f20ad4126832f023e1c0c2738281034e02c491a835b23b20e0423195d905f20bbca58809906ae37e476a8ec10ee23b921c0c3a9074e0264982435b86f20ad4126832f023e02b48a7826683b7006464681db17a50cd605682b5034e0c0c9928a910b5621bc0e84317856a0de4150c26f05410c0e097954129f60a9c2e983b507650a861bc8a91003a0e2c239426f849a05948b841a786f20ad4126832f023e02b40bc852b0e061b14181926b0bb6496433493250626106c2448159029e0a840d38bd3003a231c6c7826e860705e41bc82b5049a0cbc08f80ad0e061b1429582031b9a48fa15ac2b502f2312c0bc82b513c616ac45842eb9896278c1fe8c5e856b0a0c2d584928507047c54b424786f205741ce8472844711f40ae83ae83b7091c07641d182c2046c1ad411f844605e42d581d103b60a0c17280b586560de4a94835b0d9e22c443d80b50172210c62c913d0fde060c08f95f90b36133a141c32b294d076e0e8820d02f216ac2498c6283a3088c10680ad02f216ac1418ab314fe32845978a8d294e0c5c23481db02a223d450781d119190a0e0bc8a730b560c7ca53422382f216ac106810d8d9e213c393810d13c5063e367884f0e4e04344bb838113d50436a9c9581130902b6056815d021a18941ce840e8287262c50c8adb159e08d4568410d828602b40af810d031605e40c78099074e088c1b082830a5614bc15382eb055a06a433a832307c50a0e30d83610616026404b85ab00ae057c0c581d505064e3c15a80230b3e4a6c0d482ebaa9e208c0e942b582be062c2ed8093013205e41bc844d083609ec40484a92a9e19d48f18823064609944cc808506690a0e1b08099012e057c0c58379056a106c404869d05050ad60c58de30cd20422141c7b30d520a9c3248d732999088e056815f021a088a0c7c3510d8614ac17b418b882a11ea0a1d3f3021b02b40ae815f0b560de4023852d07e60cbc1a8862500ae0414a37837b072e17341e9809908ee352c17587b30abe0a9c41184fd206e41bc7d482b107c504161cb8480815b10cc0c5852d0b560de40828625072a0c0c2c7841d065e084c23e8471015a51bc9a5837b029e05448dc814319860a9c070859513160b544ca41058866062c29685ab06f20ebcaf8838b03aa0ad418580570506063c1bd84150952478c2cf810d0b2a008c15c810502c211d4099869d028602ec24a4105882a0de40ac81510722041467d851b265a125215cc2b9040d12567538998831f0de400884c708ca063a15ac433031614b40bc8379083a0cbc10983f5015a51bc9a5837b02c2330c0a88209056a3a9c24a8271133112561098209056a3a9c2d58a6d15d2124e18e94a68867062c1bc83510866107419780ad0b1618bc39f418b8762162c1bc83b10c4a0fd40c58cdd0bf2361a0c5c3b10b1e0de41d8862507ea27b42ba83a90926062c24a849b82a21a741074495907209e44cc449381a22322244c3792ac5027e04f896c87073fa41c18e60833342547a381991f3d120e73b909d01f238c2056c05123e9005e056801685970b2c00b42198432005a0f9c1f3002d06a60d4801681d303a400b40e781ce005a15bc2b7002d0c361868016858b0b1400b42b5856a005a127c24f002d1206b228016881f103c00b43b38766005a063c0c7002d0c16182801688fb124c00b447ba01a005a082c105002d0af615e801686070c0c00b43c98792005a047c08f002d11e669f801688d746dc00b445da5d2005a22dc68d002d11463b280168427084c00b444f89de005a107c20f002d112e264801681ff03fc00b41218242005a172c2e5002d11262f98016888b11ec00b44438e76005a220c45d002d10f62218016887334ac00b44339182005a213c8cd002d108e44c8016883b112400b440d9b0a005a1ebc3d7002d10264198016880f23c400b4403a29a005a200d63f002d0ffeb3d801687eb4a2c00b43f3a44a005a1f4d24b002d0f9e8e0801686f3130400b43778956005a1b0c6f7002d0d56261801686a31bec00b417982f2005a1a7c407002d0d2e3798016865f137400b432d89b6005a185c4d9002d0bce26b801685a3135400b42af89a6005a126c4ad002d07d60fa801681e3005c2ad84ad01e2132c0114237a5ae4b441324201802e12ac22041f9a3ce15b20f0ccf306c2476c168406d80da485a0e3ca1f07fa289a0d6c2630bc609820d2c211272245d20d1c92f002d00ce00b84c1006505ee862846d2125038e0f580088143028404640e18012217c0ef81eb1c2d005e00b80e081772d1444a83b081431cbc3ea840280f740a40f08e22803f4dcc8e29467075d005e0d181ad06f2038c0bd801f014201ec0fc93b306aa005c0d295b8803f038c0bd86fd035a0cbc1bc82ad06a202ec1a582f3038e08dcb1492172b96038c2c6817b0dfa0de400f80c1105608020d6c0a101da16cc77380e3049a03b42d9817b0df206b44bf807b06a254041578ed4849b038c0bd832d069e1bf437c81ad06a20934185435186f2))))) (q (q (q (ReplayFast.packedGroup 6 0x10d433487d90a5618fc14d8f6e824f3cac3278287054e066c10e80d1027e3962091c8e7074e0cb47ba4119807a041c0a2874905561d0c38787c70a3a13a40bf8387202607dc87d40d5800a41e2053c15d008201cc0af8463023202642ac8379065e4a6ca0786df01521e5c3038d0102b60be41304083812202640ae837908ee11f42078557091e127c6e986df14720e9c1f286b7107901b61fb80f501220fbc6e1400580da00141ce815f089a048a036c15f02ba00141cd809100da3d0c04c82bb01060e7483d4083871201cc22684250fca1f8c3a18ec70c0a1d1c8d9808320123ed40838f31209a1fc40fb82ad21e24a8c144842f0002049a041c44d084a1f8c3a386050736143c053860b0c22020c7d98f312091029e22684250fd220543f187470ade159c0f3853b2052020e039844d0fe20ab404194271f35020e76b8e9720fd01b6002839b01220aec04b839d071201cc0af809902ba113404180a70a2610943f287e923623b1c40a935301aa01b409d836726021fec7f481f71e6d04ee22684250fd220549a987e510320004001803902763c6479b8087055a1fc209dc5130c220f142b384e30b82087472b812b819a0344054845c80db113421287e52362144c7b48f3d1e5e3c7441687f103ee396c1568f7b00da10ac750836700c2000c04340d58a2607b49a3803f23be15bc1de821d0b7203447b4882d1cb5029e226815d01320e7404b839b0122020c0af8f4a810710b4242803d08521f948d8874306ce143429085191fa204ac80f4005813205740af844d012e020c1d3832d014e03542168485007a10a43f291b10e860d9c2868521000a3ef480a812b82564b12002c03d085a10a43f291b106ce148428684df0fc647bc3a18485070e001403492c31f0e04ae14081b281ab3de422684250fc647bc7b2853f070e01a478b40a781060e9c19690ef01060e9c196844d084a1f8c8f790e502ba113429f838700d23eda041c15d059621bc23e84a3093e123c23b817906f215441d2832f0d6e0f9404182410e05020e04b8099074a05e40ae847708fa123c1bc832f0d6e02542e584a30aa20b2c437849f07ca49f404883eb0836057c0c58c9124420354370808304a2029cabb8a01027604ac536413b9daa400c173408382be05e4041825315f605cc09d8d0b03a105ce0bc82eb0ff63132095c17318c1020e041823d228e2804004812b18a2077c59d903283a3294c5478a710522298a098cd7b277d04ae27a81ff1ce504262ec8ade812b0424af58109012a4c9400c8379026204740e8855112d6035409583ce83a30474098837908e21c0c1094185a0ca38948158771212104760988109264a00640488379030a11dc238815d029e106c33482a7023a0de4238841b04260ea49a591f71742485c0648ebb0afa16c40d389ff043227a20d3c3ab06ae3b64772846d1bf1061636293250aa2164c452812b8132053c09583a88263042400c809106f204c41b0832f0426124423883e1108e209c66941318212025400c932501220de42ba83cf03aa05740a783a9025611c495984a30426106c0fd861f0046209c2d4412b86f2119c1f082a7269609bc8fb4109812a0064097809106f2057c0ac847d081e11dc247849f0946106c2a89221079e0ea4293818504620dec48d94472c522e8204ac01902a2090420780e90e05006620e809506c20064082810908060e5420484810aa205444504109803204140ac8395090104161bc818b080e056409988e924d1006600c8aab0315006600c815d0209006600c8531087e1054111837706f205840a7814b021202248fb805302ca12a41c483b90046197c15c81b28213105400c843f02c20de40a8820919f63a9c21f816102a2107404a83610c9e2ba4019c46929490066201841504460a942018159082a088c1bc92690aba04ac0af844f081a101c1bb801902ca0dc40ea803325360ee4054802304f6165415c82010fe2125204ac09502b212041bc92690266057c20e8091071604c408483b106e206143814109872a23a42034095883a1054048840308f614c41b98095072a1024240855102a22a440c288a0812b105423d8223072e0254201841508f614c4111838903aa0e2c1cb837306f210f454881650876478c0548595140102c66408ca1196d024615a81a72b9e0242056cb71225a3182048c1790122069c29785230a5a0ec40af82a7023e0a0c2268009024631440b98bf281230ad40bc8379049a0cbc08f80ad0e0602446dd80b10dca042406581d125660dbc23541d199860ad4065800f002600442e381a7023e02b42ac886d0c022f44437836f05e209d419e4109856a0de4126832f1b761b140d3810910da106c20f82a082130ad41bc824d065e36ec36292b308e211dc6ad841b03b62a42058c2b502f20de4126832f023e02b438180911b761b140d381f52bb203b417c81ab17a232340848d5b01622f4c548820a82130ad41bc849f07a64acc4048553076102c604882b5019605e41bc824d065e047c05687031b76576417d82ef08d6014c11c409182120ad405685d3231a0ed42d080b1056a0de4126832f04ae003c0bc811f015a1c0c580831503a21b84021809083a3121c0fa91d903a1095e0228d9b24320b120e8c4872a264c144118b06816305e41bc82b5049a0cbc08f80ad0e061b141da8d5b1602) (ReplayFast.packedGroup 6 0x2c0ae809900060e5c23e841b094611dc24083a30596011c0af844d121601c464883a1003a0ab4b1c80910136456c1538067008214fc21287e323de0e1c0008069010e0aa47f48f8b1f1218442888016810f3c4c14b8f1e8083113401f8f771e5a0a1c603403f80823e1c034803e80830a140208fd3010710bc606406780ce3f1c7b69019008301a4083804080cf019c7958f7303da01b61438ad880cf14fc01c8f851f9a00ec14b403980d2042a005c0050006057404c83970746057c226803920823d647d790cd21b2324408380690a7e0ab4005403982ba02640018397059621bc04d800508fa128c1d1847706be057c2268039077e410c7ad8fb11216324408380691ffe0ab4020d2a302fe00ec418403982ba02640018397000a11f420d84a308ee12040af8039207e3d5c4858c911ff658e48ad82a721a210bc1458c0c807305742268f99005b01a41fd4005805a15340358005089a0fe2016c039000a000c0ae83970746057c22683a1012200b47de8fbf0a82079c28781f9084900b61d1844d00ce0ac40168f61007f041c043402d9e6200b4212403980060e5c8324017885e0d14214400580060e5c0ae815f000a4334226839708fe3eec3af8f5e800b000c0ae844d00d615341d180051f5e3f1c0f383a1070e02447e187c91f92205428786110ad5001600183a30a9a01ac0af844d20d20e1c15881b70f8e1f2c1558779028a4b8c08381c8800705740028017065a00e40018fcf056241a2001c017065a000c002905c8073005c1968003000a417400b832d000a05747e780670302005c06a800502ba057c226839b074a0b2c437809b00723d647af8f6d0a9a0e1c93b8f30807300f4479401780060354002815d02be113404880170072440c8298f671f8629dc020851900ce52fc1e580a88073025c00b809100060354002815d02be113403680a700723dc47e5911300ce14641e280a88073057c0ae800501aa0244041844d02be057400280d50006024400b809700da029c04c8067007e00e430481270c1a0e747b7911508ee02a428680de807f019c2a38181077a0f2c1e2825114723dbc781809b007a041c125870f0ee6070201cc44d02be001406a80030122005c04b806d014e019c2a380930132033c01c824d1ba60b6c123803e819f151c12581c10fae0c9a01cc0670072094474f8f030a3202a201cc0390a1a148428c85131e06406c88780ed0b964c9c9b5403980ce02a472c8e9f007203b41b2824522e502a601e810725560d92053cf3920b2416c01e85190c1a0f141b287b910361f540a38405043a04ac1f7837f1ccd01b600b809100060354002815f014e3ce482c806d20b5029e00b800502ba029c86e82b11f95029e0ae8005012203540af808305623d6403690da81073c6c7e4806d807a146430683c507820d92020d053220a3d9c7e18a771df6019c2a38107049608940a24017813205741bc8017073a153c23b840f019e1b7c35b83ce802f010400b809101aa0014036830b220e44541e28c7f0c224442036c06d02ba005c020809100060354002809902f2113404182d7014e1b4c0548113078a0462089d05921b6443c7e490bb00ce079c1588112814f0b5c0918c81078e029a091c2d7023329dc61840a785d611a44ac408386f20cbc01485570dbe17f48c186c92442596494d80ce80530de424f849127de168c2398029065d0106048815d049a11741f784a7094a4fbc02094bf0256029c041406d8006001404c815d00d902a6588906929c22b72036c8f5162241a4a708ade807f3b2c7758e9f1df63c0c780803d078a15040f382ec802f0574048800301aa001400b861f0c123e8483490a3205e144c0e64017881e0e7431b400381aa00140af818b013205740bc80711922054c04b82bb10de000c74b880d0ab6005c04880cf073a00fc2f884270c6e06a41a886750d3a008c0f984a501520edc1e589ed212a04640fb806d06464d441bf8e6e80db3a440368f06823308f41ee403f83160de401f820d03861a5c19286bf230219c201fc55b055a062c08c820f233646048dc885b203a444486f9119007e0a5a08cc18b0e06139c2ed84311949033e1209639081e0e9c30f883c802f02640ae8c91000a05e419683a5032603045ba82ce8007057c0ae80991922054c437809b05760ab406a8005089a000c7b890dd1f9600f40838017073611dc87c855f00d2046200bc44d012244148898519078a0d943da8747028a01840348f0521f2005c1ce81228007057404c8c9105760354002815f00060e742b0839b0122049c067869716ea0c9411783510d7e4fbc1f58c0518fe07dc09d83c51ede436c142901a819f057404c8c9100060e741cd8b0102be062c0bc80cf041e06a4381413b9fd23d9c14290d2824f4404307860d221d033e0af815d013232440a9886f00060e6c04880cf0ac20e740c5869d0046049c044828f0bb614da093c15d013232440018463073602440af815310de339410b8333073a00141bc826f04ce048e05283cb04660df2001c15d013232440af815310de0aec15680d5000a062c226847708fa58e433a855f0d3a10447d08003219a3d6403485450217041c005d261070d000e04d800300d24222001c2ad02323d7c2a283870f861f1c8d88ec70556051400580030216048c7958521268e0d9c1de81271ee6)) (q (ReplayFast.packedGroup 6 0x1e9caa2867b0cee145c428889b0db501868968a3c80a30d0c3d3913d288604f4aa184bd009e104c666404f86861ea48a491690e4e1e9caa294a527d205b436781830916145c05c81690b3220742e0404b800603ba01bc04b0b1e030404c83b1057200da025c04b13320154028804f13da01840258b2d22921b3c2d586cd0c9e45a40dd831f069a56644ee80b702da26f4059833304224c9c11e8ae119524c244e689630519012e02a804b00a1018602a80510096260a028c06100a20154027808514062bdc50083d713a9021600180c1130a25b41aa8427087225c44be831b11b6260c4b9858b089252b4a4b405180aa44f43d38051130a25b4213897113060d041eb897480a30144030c35106c22852028c0c1042601543ae913d0f4e013c4f6805100c228241bb8d6280c30d54213843900c20f5c5034051897a1d7420980511402193c2224061932a26dc1a089d680ab05e44f14051a2d245243cf816d07861b42027c17913c6108c0278985063a2854a878444809f2804025cce7088900de0608292803309341f8400fa79e3662005c2d12539001653389d1131e0b7c4e1400381820de40bc80050b1615d42c780190006108c1fa80e91402003c0008c6100160de40968135242e0da41c583ce801f26645748a292b021e9c584913d097e030c042944c80070014001858f0b162c1a001c0c1000a163c000800f07520e2c00180d3006e0d8413c4037818200142c78001001e0ea41c5800301a600dc048804b04f2187c07082650b964c8490e932680970304002858f0002003c1d4838b0006034c01b85750b0202440bc833904f2187c070953b0b964c849928313003a33fca418c0e80070304000800f07520e2c0bc80050b1600642c785750b02024407480690936124400181d704f200142c780c1000215d404881790b160064074849b0b0201a4248800301da361c4c940378182000400783a9071605e4002858b0032163c2ba858101220de40088cc3009633ac02784d1025e176c028827b01d201a4248800303ae038427e8f0f204a3f5c74a910b1c9e43cc030803680a3162c2c780c101a603844cc84fd04e22ba41ae8a6c80970304000800f19860ea41c58179000a162c00c858f0b0202440a8815901a6014402a804b01c101562ca89ed04a627a417089dc80a3330c028804b0b2a2662028ccc300aa034402885db24b20a7a028c2a7057a039c1848e30801f00142ba858103aa03040bc858b0032163c0008091072a0dec9a58095001e013402884c702a2034c05d8011198603842ed82bd019e0374073c995131a263c16e898a81bb09c41c18f7d15b1033e1bc836106162664081849c8177163c2ba85810b1603041bc84712566106c00180e101da069c4cc4005800203041bc83af076200140b0815108ca11bc05d80dd019e014c1048cfb1d4e2c1c1a886c081bb03041d7846507620de4298853506e211141538209052a33ec0f18b06819f0de4060817907e60dec1978351003102ee0608001075e1194af883b106f250241b68a9103aa09ba002c0c100020ebc1c595f1076202440bc815901760064002849f0426106c23183610352033c1b68ba10006485c8e28357043630c2067c0c107624d2c10480d31d4e12bc57d8b2114522b943f08998817711e46b78444800b000406083b100a205641d7838b2be202441bc817900320014126836d03aa09bc00e891b02c64a741ac82b90176034c75381d2800b05641bc8475000203041d88179003201441d7838b2be24d2c1bd84f12542033c127800501ba181c58e8205160e03040488637061600041d8817900324d2c1d787ed2b564a6c3cb823d0b2a0d4a06ec0c1012218c206ac1ff240100161278091000a039c35340cf8182024450b83610c6d02c668b80f501f237fa054cd352395029e05381790151029e053817905d5029e63f89ed1502029cac087a922d205b407a954301de083405840a981522a544ff886905d502a61fe809b05d5029e1fe87f31502320c25f94a71af6183436d409b93da27fc187897a810f06340774083882e190422d40718a9e4a1a036c3b5076e008c1c7801c80d30de41974067849a1564183404186f2070c1da8bf8807f0fc41da85fc807342f485a860b218100b605780ee80170b846184005866622e4ada81368007008c0c480dc8003057c0ae809900060e5c240847d0596106c002800b00020e844378091002e00b4809904f08fe3d7c648803b055a58e414b915b21f500b604c800302ba0e5c24083a1059621bc04880170002002c002847d08360e8c0af844d005a3244156963922b60a9c01c8f2907b6405a01cc0391ec243f4142808280730aa40f6806d1ec500b68288f351fba46cc7668424802f3aec9a580c906190006226815f02ba000c1cb83a3000a002c000802d002e11dc1d08091081e00e482c8f9320ae414c28780690a7e18441c387c9102a159a01cc0391f2a0cc426f84e50a8a417c9179061084a0a24217882e807314fc21287e30fd247bc40a838700d23e448078f96805b3ce478a802d1e75005e000800b000a057404c8003072e11f420d848f09020e8c165847702be113415688f50c761a941d0886f0122026c01c93170cde019c00b8f3b1e423cfc0f684fc807314d475d934b01920d6200bc63b055a4c5c337803f0a7e0aa401c8f7e8003) (q (ReplayFast.packedGroup 6 0x18e1a787fd049a1b04034805f872236448e6405d8a82017492d856c80b31594022c34f0761001e2b28025075e0d3c003832d1c6a41cc0f8812280770cb471a4007804a15941d7832d000e58e410680250aca0ebc1a783ad02f21b0436186750176476c8188ae908d205e457480e90215001e0128565075e0d3c1d6800700a62d14196803b261e1b0a01dc03b004a15941d7834f024500ee01285650eee00942b283ad075e001c1ff8b45065a03bc01d81f1215a03bc0128453008a41c409991db02c10116012903080770094714845508a6381c71991db2061001e0778565004a002402280071d4e07bc712845508a6381c8ed8e32800f00240128565075a0ebc031821d0076389401880eb0eda0b64046808b000e016473580bf1db100ee02280ef004a159422a845300be381c71991db1c2e01940ca80eb0076380c047964f1c410196035853f00c9017e018805f0e6603aa031c0250aca0ebc1a780d101aa011e1968e78808b00942b283af069e38a484481ef0062017c045872d1d8e03ac10e80d101aa39ba012c09d008a0fdc04c82bb010600f41cb815d000203bc0578025214641a458881ed1216018a012c15d02be026402283f7013a020c01e8397000203bc6be80af0576021c01282ad0102018c485804681030aa42bf81be808f00940438099000203bc041804507ee027401e839702ba02bc0f0882301ce2d1475d88b905c500960438099000203bc041804507ee027401e839702ba02bc0f08003008e025c04982bb02be02044118b451d7614d41f9812906d6039c07e94bf23c61c441f893b9006e0d5416880250d5503f65e98265070a34b4aaa40e78006026402283f7013a020c01e804713fe2c2c0768ed503ce3b02043c099008a0fdc04e8083007a0e5c0ae800101ce03ba041c08700062c14023c397008e01141fb809d01fa0aec04140fd86ee0c2c8fa82c681070274022815d000203bc05780030106428c85686110c1e0b4485280fd214d020e04e804502ba000407780af02be064416880e70c22183c08384551f4e3e942ab852d0b3a008c118808307a6072a083c003211a423c07ec52d0b3a155c11883d30249021e02283f7013a00f404e804507ee0e9c000815d079a4b4416b8108808b05740af809d010e01141cd800101de35f419690ad021a1184073d08b08aa3e8a043c3a1072e05740008086813b041c1ce83a5013a05740c6409d82ba0e8c07380fd074a0264226839d02be02bc09085850a4651f428f8ad506aa04a46e9826f013904a600180a6824304340c680af0006037c053842d077a0934200845109320fb44a5800900760d8a086d07508aa3e6a07ec3a301fa041e00080ee81fb000c053839d013241e48348003077a05747d080af020e49f41a390a881cf0e740af800101de05746be403d87620e9c0af800101ce00f47a08f4b03ce4b4479940e780024b44588403d8762057c09481dd0762057c02283a701ce41ec01e842d06c6102c1e283c70fca42bc73891b112960d9c290800881cf000423081e725a240a2022d09520ee425c2308f46804b039c00080ef02be1b0c0868b0510462c44022932d0a6619941ff8129004a090c2ae8190804b05e400080ef13fe048407e8c1f14d600945ce40fd85c203f453d4129a0c641ac2308f40821b05e436180e70cea0004077815f021a2bbc5718a2710ca05046028f171f9e3e8c331809708c2042c1828f9a821b00040778b11032200040738397079903f611f8bac81cf1b042ec8c468103553c41c855f015d00fe1d88b45075e20e40018081012200fc1198c0510463104586403f81020244185834b075e000c2ac80fd01ce4b2c01f40e78696020407e83af0ab2024418582d107622d14073823b07aa04340ea879125361afa086c34b0006460207ec3b1000646041bd40e7875e156423483b1168a20e40018595007e27fc75380e681030c2c168834b07620ebc00180fd2302000c41c85e3010215645a2837b007e178c2ac80031f06180c2fe962903420852040c52d28de02048c681a1034903f607783b1168a0ebc41c80fd0b5604a40bc810c825316ac02b83b10a5a0dec1e9879128de2d141d78839000606e42ca84831046002401b822900f204a4336831101f2066408a81568253301416a8b0c81fb000c1198c05104603f45578b1e824f01f40ab412382f228a4578899910d22bea08cd5812a722aca089c7f30685042e0bc8003144e2c7c3768aee81d3039caa28af281cf27b44b68177133503766728839044e4cac97340cf8ce204a448d842104dd031e0c890ac818713ccafa40c1863a09b205dc34f074235bc0b040b78c060d5c19f8dfd1dda3c343b88ece810b057425b8acc809716d43f940379b2e0dea001c0370b160d4406080030096013e1e686c0809700dc1a880c1088a14c42c582f6801f003c2c1403780c2012c54b84bd009e0d541b08439084e108c01b808519122ee4a7b950116ca1d7489e91690f4e05ac451811b17fe0c4c9c18afb24ae30a41a480c6810b013c213804b006e02f40b6874f227a53d45e2404f809e01860bc8c6080a3236c547404f809600dc0308051279e0c741a187a7227a510c22c813d2a8612f4304804e80a3018418e804b006e0304304954500a2117c64f4061809600dc3048ab509760c7c45380612a724f3c10e94a7294a) (ReplayFast.packedGroup 6 0x39142298e428017008c1a7800b004a0ea2005c34f0046010c1a7800b0a6a077475d801f007a00b45a2805301120e8c2a88555004209f413982d325fe0bf401840218046000c0bc800b011214d402981dd1d760dac016801f069e00f45a28579012a00dc2aa85510a9e0e8c0108b8f0b2a334403790be8043008c0bc834f001614d4044805303ba3aec1b5801f007a2d142bc8095006e008419c403f9a2e02c472a80f71be900de077855106aa227c17e8d5f015e1cf401b401f805a0dac00581dd1d762d140298535049a0d3c04481790006008c1ea822d007e00941d7801f05fa00c419c83550886047419784a901de037c2108115015d00c61a780031a3e180c0188dc50aaa0b5c0a4814d17a5007e1a7802303ba002c29a8003007e00941d78b4500a60114301801f006209cc6e28cbe808b0d542218ea8803f00fc0ee834f003e008c0058535000600941d7802d168a0a040298603006237142bc80b6807f002c0ee8ebb045a14d40168b45049a0d3c0448003004609f402295cb24a2575c13383af0a0a00fa022c34f00460084021c025075d008619b82fd001602240ee8b451d7609f401681ab0502014c29a824d069e000c01183a3007e2414548826501de404466d8185004211b483881e5207100fe01f80ef150a02ba01fc06901be11da016c36b0016077475d8b4500a614d41a7808900461c4407682e3042200941d78077007e005c8b7804304be00c46e281fd0059010e0b08d6b00b500fe1a780ed001602240ee8ebb168a1c44171802500ee008c1d78003191a02442a78dc50af203bc8c4914f1275002e0128023049a0d3c005806901de00fc07081dd23b60024b08858703d6389422a8e06807f008c1a7800b049a01a4015c93b01dd008671284531c65002e011802b069e002c00183a90a4e077469180e0801700ac0ee800300460d3c1d4852701be0dbc0d184430af23004070803f11b2008403880f104ba096c021962907b258e40054043a8660324113826901a5002e077834f03ba00ac60080e100460ea429381a306de15e400180df007e0084078823b04b6097446c81d5015e575c0a48421001500fe0ee856329c600b2010c1dd064206bc01183a90a4e075400180df11b24cfc04882d1006e1084010801b044e0f62015c023004a00aa01dc00318bd00ae1a783ae8047008c01d856103ba01141cb802b000600fc7534023808a0db40ee83970056000c01f803b069e093401183b51d4e010c1f8404583ba00ac001803f007601142b08822808b00ac0ee8003007e0d3c1d8800128d100fe2a9839507ce0fa41da8c01260900ae015803b008a2202015c179072a154c01f803b069e0934015802322360164021c09125a100ae1ca839d069e00acb1493fe80570d3c2c285250a4616041ca819708ba374c2008043073a0edc28680cd089a0ef401580092b121d1403d842b233e0d92021c1dd25a220e438186a319e100fe01d834f049a077406580c9007e010c2a98c8d08ba374c88d8401094e129460080230b020164968807f107233949a8824902e21c0a02cc39d01c1010e01d8043008b000496888228087011401fc39700760e54126834f019603241b683d5007e4b44753403f86f257c41c581d50d9500f61268023191a595a01dc1dd00760d3c1268553072a14a401183b52236252c235403b869e00ec1cb803c80770d3c1d88015802a40c2018c023064206c2003c565004a001c01f803b00860ec402c806d00123a9c28a803100d6017402f406b93da023439682d91d8e2054035406d968a014c75d853526964c3c18983f3026610349018419273e049c0b0406b8a2a00c42b680eb0a82087406280d11cc9016602c80250aca010c1d8803b007e001c0bc80031072005415683d7001207bc018806b0c1e1844036818f13d901b607b83fd038e44ec57e406ba0ce4d14154909d1ade3d1a02cc0250aca010c1d8803b007e001c0bc800313fe31fc02c805f107200541eb800902fe07bc5778a27046a2c7a02cc00300b200ea02fd02d01ee03e476086e31cc901660f48b0480870cb42b28025000e0e4c021803b2076353c84240578b564e0444180570951010e41c92d1056e2dd201dc0250006001c01f804300b2159401d83b080b315941c98e270622184417f8e2c8087009401f80030086029c71340438006009471480070aca0e4c711851308c2380c02185670a7a15047198e1710721a5c968404390264794212840b089a10ac9688e31269e3a9c582403f804a016412680070aca0d3c1b7836d007e017c1bc8389071602441928daf264a0754021883900da0074818929b09520fc406486bf08ca193c2ec898d29e62ada02fc565004a001c02c836d007e0d3c3fe8443077a000c968903100d619d42ae91cd033e042c00d93b90102017c1688e352142361c050405f83aa093402f84a92306018a040c0570c22362a035d2d105020d3c01287fd0d821afc32e808105a201ac6bf8da319da1dc46b2406b869e0db402f838d0ab2018c0354081804a33bc6d28d670ee23602035c24d019e201c0b0406387a60f54180825880bf09340ea91cb0046006c1da9120807f009402c836d06de15941a787fd000e00fc41c807f0ac20f2499791cb049a040434b8d40807f40c41a781790ffa018c17a803f11ea017c35f82d70ce201f4032c4fb2395)))) (q (q (ReplayFast.packedGroup 6 0x169c135800f1dcd002601680ef074a0e642c8803b008a41cc71a8f550012424c0409084808b4c842e58313273e00f635a893a807700141d2815701f62b5c313402d800a0e946c495170c4d009e014806d000a000c013803b147644b4001831f063200b201dc31d000a44b40394035808e39b2013c003000a01ec18e8027008900c64348004804f01ec1a78031049a11040278005097e360c1de831d043a0cec034802700de21fc0ba8139006a01c41998d59141e002c04340358dda150ca8d8679039d00c60018005063a0112014c179007605e45398005285e328403580292ae201845d28b4f006203bcacc805b1836014c62c4031800a12fc195800105ca02d462c85ab18822fac6d788ef00161b34574864f1d6900a60028ca100d60d3c631800d049a0cbc1a58c60804f44f43d395390075006eaa2800582f2278c00180050135006600185a30bf9001602a8005004e269a002c08b001a114401a86c5049a00640148d5b191e36ec1b68003001a00a401a80550676006400d86c5049a356c5808c8f0d32002c190834f043a27fc0009325076222f4002809e8053006400d803513f6110c3888983274a01d200dc00d0032006c228803508860d3c362824d0dbe1b94018803d005227ec7c180af001a000c00d8f8302c60d3c126805c805300340018d5b029600a202ec115281e4a741d388bd010900f600680350d8a110c00c84510dbe1b94018834f089619a401e889f0ab20e9c1d7805d174211c44fd8083195205740da408382ba548a02ec00d02c600d4362824d07a6365c6ad8111022a045c4fd81b5124e4b04654403180064ad420f94ff0bb50066001803508860d3c00c803101060fbc22591eb0b560ba402e92b48107003401a845100621b9436f8019069e032c064801d10de54d41d4808d25a208440d64031801a000c01a86c5011209bc00c8443069e21bc01883b10106007404785891331020e1a78083019602441f7408980320d3c24f8dd308d6173c06580c9011100660068451006a0db41b78019012a024c2f5808f1bbd0256006801906de0db401a86c504de0226047801c8033003401a80190d8a19441b68035011200642d5844309460176696805c8113000c00c85c70c0215640768088812736ec9dc401986de0db41a78019011e00745e980a50619023e01a808f03ea0232047c00d000600d422180930062260c22886e11b7627ec03a8999042207141314019801a0dbc1b68451069e00d436f80190a0213e4a05803d01920074046c035088654d44fd898300eb015401a844306ae550a00cc34f00ea02341808079242e0062046c00d000601d401a836f08a21b942ac8601042236dc5e9407580ea0226006803508a21b941b78443069e06ac5e9886f001a000c1d78089113e180410881bc80eb0d3c03a921723c6006203ac00d006a114436f953500ea02bc4fd405d940e0b544e6403580ba0154501800313fe25ec17289fb2b3200d202ecdb912f60d3c001800d140627fc02e84bf00aa24544da808d1af64bc433a8bbf13aa546c500808f1b5e4c34005874f02de264a047c21101223754992841b1742002c064899317660072046c05500060c7c49f89fe80bb25ec50189f900aa27ec2eb805d2b3201544ea833304e6039202ec00300b9009e00189ff004e25ea032c17900c9022e1a7845e8113000c566408780062c12041c34f04a9005e1ff8016810307ac194407f869e1ff203dc003152901de126911a80e7000c5b74071800630ba037c003178501b60018cb680d705e46254069800624e2032c003053100360bc800c809f000c65c4023a79e2a62006c00d12f60034539802306f203bc259804f063e54e49e795450f4e1ea43d7867b0cee214436d85df001a0de407784b3091a125c0b38d630f42104c547404f86aa003454c402380062a54006c02306aa00341108379000603bc0278965289e44f43d3913b0232043a02fc15d0155013e0278023001a0de407784b3091a125cab88ba500b256045de8d630f51013e0118355001a000c027405d99a204c2027ccd1277e2164393805c804700340118355044212cc2c1914280470d54631400d86aa008c0018cb906aa008c631802306aa280c1bc8355004603bcac087a70f5244f48b48af7001a4fa45b9400d843a0032011c04f0f4e008c02ed58113c5013e1bc80ef0046566419584b3227a2144a278175277e4bc406b813900ba2752011c32b06f203bc259804f2b021e9c8a293cf227a0a8c33a817502720b441578b13198e008c07b8e4880bb177433a82d1226e4b44589405988260cacac095450f4e1ea48a2834d1af644f43e6916901b603649df817502da177c09e80b90f29013e027837901de016462c805bab32306ca178c4118c22d3c27f8bea80b30de402780ef2b32306ca178ca118c22d3c6258053845635640058ae8809f000c62f800306aa123424b804f1946358c3d48118809f0de40779599048a0de40018355196e30bc0518c410b790116aa28c7e8087001c85a4037800e425a018c34f002900b653583d71565008e000809900460e6c1cb839d009e2c1a011c0ef073601cc1cb839d0006008c1e680a7198d008e032800a80434a6c8e64015801613cc0ee80c3075e0cf41b780151d4e09341e492d110724cbc0804015801613cc0ee833d018600541d7401f9c8e) (q (ReplayFast.packedGroup 5 0xe5400985790b2236248e5816100921134082801581ba1a0a009c00102ba0e740778129043d0046030803f08ae382c756802b1cb9001e007834b061600240148027002605740ac83b1075e01f400a8011000e01fc1b6801907be006c25286c91252015c35f401b80423e0c0314019822a006a003c15d075e0ec400c86e30572001c035401d915e050a00cc30b02ba05640088015075e0ec41a5801d024e058c08a801906f658bc358401d861605740ac8011002a0ebc03e83b10696052400e81650046127c250801b00ba017c35f4023875e01f40a4801d02ca0ec4054801988b6016c3278018802300541d7807d07620d2c0088373009a0dbc1ba91cb09f215741dd8cc300ca011c494803c80370a74210864300c9006600c802d003600ec0258e888033454c0894015875e0d2c23780650c9e05440194013801e00240148027004a0ec41d78013057200b40b0811b098e0d2c00a80ef005e01fc00c802300ca03749a7865d1d4e1982011c6750d1611a401184bd228a0d0c01a9128805f046c6b786bf0cea4f3c5f38a8c803303bc1a5807f0016001657f8b09144212fc002401580de04a40058b09144212fc01740138012009401b83af05720ec2007c00900324284126812880130d3c004801307420e7c1c9832d05e601a4021800f296e18b415f934b086e0112009c00907420e7c1c9832d004e01a46d48043001e00e4a5b862d040e20ac9a5855f11060172004c32d0012004c01280430d260eb2002c0590009000e001801480e302b400240678006019a006c00d059101be00681c280db0034101406b87a2001201fc03f000901a6081800480c35814002405d801a10ea02dc003001a1eaa02bc00d0b85015600693fc80a71654002404faae20012023cce300090116006940e807b0034403403b817a001201ac0f5000900b61fe8004805703cc0024021801a12a200cc00d065d004e013800900260cb41798001075a00ac0028003001a52dc1c5846304fe08340818da900ae008400c803880570024196804280270cb43604009865a0e64004801308ee2c4c0774013801a00242bc8585074a0e6407f85910aca0cb417983f70052009c35a9653002605840168231005658e401d80d1006a52bc71a80e301a900ee5e587ad0e46185430b85dd0b56511a016c00d093e11cc015c0c701dd00262bc83a501fe16441968029004e00240a8814f08d2076413c80e88027341c6f08dd1056637ba007d0ad02f638d2004c02902b20e6419682f301de002401e844680130014081800d000a0cec07785790b0a07541cc80ff0b2200240098cc3115a00ac33a93b9030e476c16684a9281e) (ReplayFast.packedGroup 3 0x54d42c2857903aa01b408f80010b2205640a881d9002201dc1f78ebd0c26038433040118b220dbc1ca8a9100aa005c005865b054e2b4a006c1290012003c00380110d6e004c006839500fa00540a893fe802b002400780070022003403e83950d6e1ae4009859127fe20e42268682801b00a419d8009001e001c008815906961adc35c80130af216441d480152c72053c006841503b24d2c4428fe9054e251400e401581de002400780070d6e004c00f9095210e11b484f40118d721adc0948011043e11dc07740118026006400a953500f200440774015872a004c2c893ff089a041400a8cc300a5005600a81608033))) (q (ReplayFast.packedGroup 2 0x260028c81005200c4003ca97000b00a40138009001e0d2c00386b70d7200342c88585002203bc009813902ba0564a1882c106de0304002800b002a09dcab2401582fa014452a401381de15e400980af00ce4b4416b82370bb22e54619804f14c9004e1ca80ae802315e408f8011008211dc1ca845c8023) (q (ReplayFast.packedGroup 1 0x117c004834f0052001cac087a7227a1ea48a49169063a0cec0028071194a228c0b6816b180e02cc08d83130d9a0554327819d273e2c1c16180010005) (ReplayFast.packedGroup 0 0x9069e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35198 : (runProg 6 (evenMask 217) (s35198,get4 s35198 0) p35198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h62 h64 h72 h76 h79 h80 h88 h92 h100 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R Z7517 u92 92),(R u1 Z3 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z2051 u36 36) u39 39),(R (R Z5626 u39 39) u103 103),(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R Z2836 u103 103),(R Z6747 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z139,(R Z4028 u72 72),(R (R Z7649 u24 24) u88 88),Z139⟩,⟨Z1307,(R (R (R Z5277 u39 39) u79 79) u103 103),Z1307,Z1307⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R (R Z5793 u39 39) u60 60) u103 103),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3022 u60 60),(R (R Z6991 u64 64) u92 92),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4492,(R Z7797 u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R (R Z5391 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z6016,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3311 u126 126),(R Z7152 u108 108),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4780 u72 72) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1787 u36 36) u39 39),Z5498,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u100 Z2666 100),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3524,(R (R Z7308 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,Z7554,(R u65 Z28 65)⟩,⟨Z1105,(R (R (R Z5200 u39 39) u79 79) u103 103),Z1105,Z1105⟩,⟨Z2133,(R Z5660 u60 60),Z2133,Z2133⟩,⟨Z2872,(R (R (R Z6818 u24 24) u88 88) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z201 1),(R Z4234 u79 79),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u1 Z201 1)⟩,⟨(R Z1354 u92 92),(R Z5297 u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,Z7048,Z3043,Z3043⟩⟩,⟨⟨(R u14 Z476 14),Z4608,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1564 29),(R Z5416 u60 60),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),(R Z6100 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3331,Z7202,Z3331,Z3331⟩⟩,⟨⟨Z922,(R Z4801 u72 72),Z922,Z922⟩,⟨(R u100 Z1857 100),Z5531,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2714 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3595,(R (R (R Z7336 u24 24) u88 88) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R (R Z7581 u92 92) u108 108),(R u65 Z62 65)⟩,⟨Z1146,(R Z5223 u79 79),Z1146,Z1146⟩,⟨(R Z2183 u108 108),Z5698,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4318,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u14 Z264 14)⟩,⟨Z1386,Z5329,Z1386,Z1386⟩,⟨(R u109 Z2409 109),Z5842,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7095 u24 24) u88 88),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z531,(R (R (R Z4639 u39 39) u60 60) u103 103),Z531,Z531⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z5446 u39 39) u103 103),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2579 49),(R Z6232 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3399,(R (R (R Z7227 u24 24) u88 88) u92 92),Z3399,Z3399⟩⟩,⟨⟨Z962,(R Z4826 u72 72),Z962,Z962⟩,⟨Z1931,(R (R Z5561 u39 39) u103 103),Z1931,Z1931⟩,⟨Z2757,Z6538,Z2757,Z2757⟩,⟨Z3642,Z7367,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3988 u72 72),Z7620,(R u1 Z99 1)⟩,⟨(R Z1195 u88 88),(R Z5247 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2212,(R (R (R Z5729 u39 39) u60 60) u103 103),Z2212,Z2212⟩,⟨Z2986,Z6956,Z2986,Z2986⟩⟩,⟨⟨Z314,Z4402,(R Z7718 u92 92),Z314⟩,⟨Z1418,Z5358,Z1418,Z1418⟩,⟨(R u49 Z2492 49),(R Z5870 u60 60),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3244,(R (R Z7113 u24 24) u88 88),Z3244,Z3244⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4700 u60 60),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1733 u36 36),Z5476,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2617 113),Z6368,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,Z7259,Z3464,Z3464⟩⟩,⟨⟨Z992,(R Z4850 u72 72),Z992,Z992⟩,⟨Z1965,Z5583,Z1965,Z1965⟩,⟨Z2792,(R (R Z6650 u64 64) u108 108),Z2792,Z2792⟩,⟨Z3724,Z7498,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3771,Z7526,(R u1 Z11 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4888 u72 72),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u100 Z2068 100),(R (R Z5631 u39 39) u103 103),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2840,Z6770,Z2840,Z2840⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4038 u60 60) u72 72),(R (R (R Z7653 u24 24) u88 88) u108 108),(R Z164 u36 36)⟩,⟨Z1323,(R Z5281 u79 79),Z1323,Z1323⟩,⟨(R u45 Z2303 45),(R Z5799 u60 60),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3028,Z7011,Z3028,Z3028⟩⟩,⟨⟨(R u1 Z414 1),(R Z4504 u60 60),(R Z7814 u64 64),(R u1 Z414 1)⟩,⟨(R u93 Z1497 93),(R (R Z5396 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R Z6028 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3316 u126 126),Z7160,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4785 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1799 100),(R Z5503 u60 60),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2670 100),(R (R Z6460 u24 24) u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩,⟨Z3540,Z7315,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R (R Z7568 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z5205 u60 60) u79 79),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2146,(R Z5677 u60 60),Z2146,Z2146⟩,⟨Z2880,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4242 u60 60) u79 79),(R (R (R Z7670 u24 24) u88 88) u108 108),(R u65 Z227 65)⟩,⟨Z1358,(R Z5302 u79 79),Z1358,Z1358⟩,⟨(R u109 Z2328 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3047,(R (R Z7056 u24 24) u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4622 u39 39) u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1568 29),Z5424,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),Z6182,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3341,Z7206,Z3341,Z3341⟩⟩,⟨⟨Z927,(R Z4809 u72 72),Z927,Z927⟩,⟨(R (R u100 Z1866 100) u108 108),Z5536,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2731,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2731,Z2731⟩,⟨Z3615,(R (R Z7340 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,Z7589,(R u65 Z66 65)⟩,⟨Z1164,(R Z5229 u79 79),Z1164,Z1164⟩,⟨Z2187,(R Z5706 u60 60),Z2187,Z2187⟩,⟨(R u113 Z2934 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z283,Z4335,(R Z7689 u92 92),Z283⟩,⟨Z1403,Z5336,Z1403,Z1403⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z5847 u60 60),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7099,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4648 u39 39) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u80 Z1648 80),(R Z5451 u60 60),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2589 49),(R (R Z6248 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3424,(R (R (R Z7231 u24 24) u88 88) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z970,(R Z4831 u72 72),Z970,Z970⟩,⟨Z1940,Z5567,Z1940,Z1940⟩,⟨Z2772,Z6548,Z2772,Z2772⟩,⟨Z3649,(R Z7378 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3998 u72 72),(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),(R u1 Z103 1)⟩,⟨(R Z1199 u88 88),(R Z5253 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2232,Z5739,Z2232,Z2232⟩,⟨(R Z2993 u126 126),(R (R (R Z6971 u24 24) u88 88) u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4422,Z7745,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z5365 u39 39) u103 103),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u49 Z2498 49),Z5978,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3259,(R Z7120 u92 92),Z3259,Z3259⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z4726 u60 60),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1737,(R (R Z5481 u39 39) u103 103),Z1737,Z1737⟩,⟨(R Z2650 u60 60),(R Z6408 u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3489,Z7267,Z3489,Z3489⟩⟩,⟨⟨Z999,(R (R Z4856 u60 60) u72 72),Z999,Z999⟩,⟨Z1969,Z5599,Z1969,Z1969⟩,⟨Z2805,Z6668,Z2805,Z2805⟩,⟨Z3730,(R (R Z7504 u24 24) u88 88),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R Z7530 u64 64),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R (R Z4898 u60 60) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2083,(R Z5644 u60 60),Z2083,Z2083⟩,⟨Z2852,(R Z6799 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z175 76),(R Z4046 u72 72),(R (R Z7658 u24 24) u88 88),(R u76 Z175 76)⟩,⟨(R Z1330 u30 30),(R (R (R Z5286 u39 39) u79 79) u103 103),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2315 109),(R Z5804 u60 60),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3032,(R Z7019 u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4523 u39 39) u103 103),(R (R Z7822 u64 64) u108 108),(R u65 Z441 65)⟩,⟨(R u93 Z1528 93),Z5403,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),(R (R Z6056 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7172 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z894,(R Z4790 u72 72),Z894,Z894⟩,⟨(R Z1817 u103 103),Z5516,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u100 Z2674 100),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3575,Z7324,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3845,(R (R Z7572 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1138,(R Z5211 u79 79),Z1138,Z1138⟩,⟨Z2156,(R (R (R Z5684 u39 39) u60 60) u103 103),Z2156,Z2156⟩,⟨(R Z2889 u88 88),(R (R Z6826 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z244,Z4262,(R (R Z7674 u24 24) u88 88),Z244⟩,⟨Z1368,(R (R Z5307 u60 60) u79 79),Z1368,Z1368⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z5828 u39 39) u103 103),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3051,(R (R Z7083 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4627 u39 39) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1583 93),Z5430,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2556 113),(R Z6190 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3355,Z7213,Z3355,Z3355⟩⟩,⟨⟨Z932,(R Z4815 u72 72),Z932,Z932⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z5551 u39 39) u103 103),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u62 Z2743 62),(R Z6500 u92 92),(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3619,(R Z7347 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,Z7599,(R u65 Z70 65)⟩,⟨(R Z1173 u24 24),(R Z5236 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2196,Z5720,Z2196,Z2196⟩,⟨(R u62 Z2952 62),(R (R Z6889 u24 24) u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4341,(R Z7702 u92 92),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1407 u92 92),Z5343,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2469,(R Z5854 u60 60),Z2469,Z2469⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),Z7105,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨(R u76 Z548 76),Z4660,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5457,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z6260,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3452,(R (R Z7235 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z980,(R Z4838 u72 72),Z980,Z980⟩,⟨Z1954,Z5572,Z1954,Z1954⟩,⟨(R Z2781 u126 126),(R Z6566 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3670,Z7383,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4013 u72 72),(R (R (R Z7641 u24 24) u88 88) u92 92),(R u65 Z117 65)⟩,⟨Z1278,(R Z5259 u79 79),Z1278,Z1278⟩,⟨(R Z2236 u108 108),(R Z5744 u60 60),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2997 u126 126),(R (R Z6976 u24 24) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4450,Z7760,(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1485 93),(R Z5370 u60 60),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),(R Z5986 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3295,(R (R Z7127 u64 64) u92 92),Z3295,Z3295⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4770 u72 72) u79 79),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u100 Z1752 100),(R (R (R Z5485 u39 39) u60 60) u103 103),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2654 u36 36) u60 60),Z6416,(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩,⟨Z3498,(R Z7274 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z1009,(R Z4871 u72 72),Z1009,Z1009⟩,⟨Z1974,Z5604,Z1974,Z1974⟩,⟨Z2817,(R (R Z6719 u24 24) u88 88),Z2817,Z2817⟩,⟨Z3739,(R (R Z7508 u24 24) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R Z7546 u108 108),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R Z5195 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),(R Z5651 u60 60),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,Z6808,Z2867,Z2867⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R (R Z4222 u39 39) u79 79) u103 103),(R (R Z7662 u24 24) u88 88),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1343,(R (R (R Z5291 u39 39) u79 79) u103 103),Z1343,Z1343⟩,⟨(R u109 Z2319 109),Z5810,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3037,Z7040,Z3037,Z3037⟩⟩,⟨⟨Z455,Z4593,(R (R Z7831 u64 64) u108 108),Z455⟩,⟨(R u29 Z1554 29),(R Z5409 u60 60),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),Z6072,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3325,Z7180,Z3325,Z3325⟩⟩,⟨⟨Z907,(R (R Z4796 u60 60) u72 72),Z907,Z907⟩,⟨(R u100 Z1850 100),Z5526,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2687 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3586,(R (R (R Z7332 u24 24) u88 88) u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3856,(R (R Z7576 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),(R Z5217 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2171,(R Z5690 u60 60),Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R Z6831 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z258 14),Z4298,(R (R Z7679 u24 24) u88 88),(R u14 Z258 14)⟩,⟨Z1376,Z5318,Z1376,Z1376⟩,⟨(R u45 Z2386 45),(R (R Z5834 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3089,(R Z7088 u108 108),Z3089,Z3089⟩⟩,⟨⟨Z512,(R (R Z4633 u39 39) u103 103),Z512,Z512⟩,⟨(R Z1604 u79 79),Z5438,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2575,Z6212,Z2575,Z2575⟩,⟨Z3385,(R Z7220 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z941,(R Z4820 u72 72),Z941,Z941⟩,⟨(R u109 Z1917 109),(R Z5556 u60 60),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2750,(R Z6516 u92 92),Z2750,Z2750⟩,⟨Z3635,Z7362,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R Z7613 u108 108),(R u1 Z89 1)⟩,⟨Z1191,(R Z5242 u79 79),Z1191,Z1191⟩,⟨Z2205,(R (R Z5725 u39 39) u103 103),Z2205,Z2205⟩,⟨(R Z2970 u60 60),(R Z6910 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z302,Z4366,(R (R Z7712 u92 92) u108 108),Z302⟩,⟨(R Z1411 u92 92),(R Z5349 u60 60),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u80 Z2477 80),(R Z5861 u60 60),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7109 u24 24) u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4680,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5463,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),Z6286,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3458,(R (R Z7241 u92 92) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z986,(R Z4844 u72 72),Z986,Z986⟩,⟨Z1961,Z5577,Z1961,Z1961⟩,⟨(R Z2785 u126 126),Z6596,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3707,(R (R Z7489 u24 24) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),(R Z5263 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2240 u108 108),(R (R Z5789 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3012,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z366,(R Z4459 u60 60),(R Z7778 u108 108),Z366⟩,⟨(R u93 Z1489 93),Z5386,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R Z6004 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3299,Z7141,Z3299,Z3299⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4775 u72 72) u79 79),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1756,Z5493,Z1756,Z1756⟩,⟨(R u100 Z2662 100),Z6436,(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3506,(R Z7282 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1019,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1019,Z1019⟩,⟨Z2044,Z5619,Z2044,Z2044⟩,⟨Z2828,(R (R Z6736 u24 24) u88 88),Z2828,Z2828⟩,⟨Z3759,(R Z7512 u92 92),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R Z7519 u92 92),(R u1 Z5 1)⟩,⟨(R Z1038 u88 88),(R (R (R Z4882 u39 39) u72 72) u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2052 u36 36) u39 39),(R (R Z5627 u39 39) u103 103),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R Z2837 u103 103),(R (R Z6752 u24 24) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z141,(R Z4030 u72 72),(R (R Z7650 u24 24) u88 88),Z141⟩,⟨Z1317,(R Z5278 u79 79),Z1317,Z1317⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R Z5795 u39 39) u103 103),(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨(R Z3023 u60 60),(R Z6994 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4494,(R Z7798 u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1494 93),(R (R Z5392 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),Z6020,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3312 u126 126),(R Z7153 u108 108),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4781 u60 60) u72 72) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1788 u36 36) u39 39),Z5499,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2667,(R (R Z6454 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3527,Z7310,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z7555,(R u65 Z29 65)⟩,⟨Z1114,(R Z5202 u79 79),Z1114,Z1114⟩,⟨Z2136,(R (R Z5672 u39 39) u103 103),Z2136,Z2136⟩,⟨Z2874,(R (R Z6819 u24 24) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z207 1),(R Z4235 u79 79),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u1 Z207 1)⟩,⟨(R Z1355 u92 92),(R Z5298 u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z5819 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3044,Z7050,Z3044,Z3044⟩⟩,⟨⟨(R u14 Z477 14),(R Z4611 u60 60),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1565 29),Z5419,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R (R Z6122 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3335,(R (R Z7203 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z923,(R Z4802 u72 72),Z923,Z923⟩,⟨(R u100 Z1860 100),Z5533,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2719 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3596,(R (R Z7337 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R Z7582 u92 92),(R u65 Z63 65)⟩,⟨(R Z1147 u88 88),(R Z5226 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2184 u108 108),(R Z5699 u60 60),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2927 113),Z6848,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4326,(R (R Z7685 u24 24) u88 88),(R u14 Z265 14)⟩,⟨Z1400,Z5331,Z1400,Z1400⟩,⟨(R u109 Z2411 109),Z5843,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7096 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4640 u39 39) u60 60) u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z5447,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2586 49),Z6240,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3413,(R (R Z7228 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z967,(R Z4827 u72 72),Z967,Z967⟩,⟨Z1934,(R (R Z5562 u39 39) u103 103),Z1934,Z1934⟩,⟨Z2763,Z6540,Z2763,Z2763⟩,⟨Z3644,(R Z7370 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3990 u72 72),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u1 Z100 1)⟩,⟨(R Z1196 u88 88),(R Z5249 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2229,(R (R Z5731 u39 39) u103 103),Z2229,Z2229⟩,⟨Z2987,(R Z6958 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z317,Z4404,(R Z7734 u108 108),Z317⟩,⟨Z1424,Z5359,Z1424,Z1424⟩,⟨(R u49 Z2495 49),Z5954,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3245,(R (R Z7115 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4706,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1734 u36 36),Z5477,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2626,Z6396,Z2626,Z2626⟩,⟨Z3465,Z7262,Z3465,Z3465⟩⟩,⟨⟨Z993,(R (R (R Z4851 u39 39) u72 72) u103 103),Z993,Z993⟩,⟨Z1966,(R Z5585 u60 60),Z1966,Z1966⟩,⟨Z2794,(R (R Z6652 u64 64) u108 108),Z2794,Z2794⟩,⟨Z3725,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3773,Z7527,(R u1 Z15 1)⟩,⟨Z1042,(R (R Z4891 u60 60) u72 72),Z1042,Z1042⟩,⟨Z2070,Z5634,Z2070,Z2070⟩,⟨Z2841,Z6771,Z2841,Z2841⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4039 u60 60) u72 72),(R (R Z7654 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨Z1327,(R (R Z5282 u60 60) u79 79),Z1327,Z1327⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z5801,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3029,Z7014,Z3029,Z3029⟩⟩,⟨⟨(R u1 Z420 1),Z4510,(R Z7816 u64 64),(R u1 Z420 1)⟩,⟨(R u93 Z1498 93),Z5397,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),Z6030,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R Z7162 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4786 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1800 100),Z5505,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2671 100),(R (R Z6462 u24 24) u88 88),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3559,Z7317,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R (R Z7569 u24 24) u88 88),Z35⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5207 u79 79),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2150,(R (R Z5681 u39 39) u103 103),Z2150,Z2150⟩,⟨Z2883,(R (R Z6823 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z232 65),(R Z4250 u79 79),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u65 Z232 65)⟩,⟨(R Z1359 u92 92),(R Z5303 u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2356 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3048,(R Z7057 u92 92),Z3048,Z3048⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4623 u39 39) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1569 29),Z5425,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),Z6184,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3351,(R Z7208 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z929,(R (R Z4810 u60 60) u72 72),Z929,Z929⟩,⟨(R u100 Z1867 100),Z5537,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2734,(R Z6494 u92 92),Z2734,Z2734⟩,⟨Z3616,(R (R Z7341 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R Z7590 u108 108),(R u65 Z67 65)⟩,⟨Z1167,(R Z5230 u79 79),Z1167,Z1167⟩,⟨(R Z2188 u108 108),(R (R Z5717 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2939 113),Z6869,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z292,Z4336,(R Z7692 u92 92),Z292⟩,⟨Z1404,(R Z5337 u60 60),Z1404,Z1404⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5849,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z7100 u108 108),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4650,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5453,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2590 49),(R Z6250 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3427,(R (R Z7232 u24 24) u88 88),Z3427,Z3427⟩⟩,⟨⟨Z971,(R Z4834 u72 72),Z971,Z971⟩,⟨Z1943,Z5568,Z1943,Z1943⟩,⟨Z2773,Z6556,Z2773,Z2773⟩,⟨Z3651,(R Z7379 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4000 u72 72),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u1 Z104 1)⟩,⟨Z1200,(R Z5254 u79 79),Z1200,Z1200⟩,⟨Z2233,(R Z5740 u60 60),Z2233,Z2233⟩,⟨(R Z2994 u126 126),(R (R Z6973 u24 24) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4426,(R Z7747 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1474 29),Z5366,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2502 49),Z5980,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3260,(R (R Z7121 u92 92) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R Z4728 u60 60),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1749 100),(R (R Z5482 u39 39) u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2651 u36 36),Z6410,(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3493,Z7269,Z3493,Z3493⟩⟩,⟨⟨Z1003,(R Z4858 u72 72),Z1003,Z1003⟩,⟨Z1971,(R (R Z5600 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2809,Z6680,Z2809,Z2809⟩,⟨Z3732,(R (R (R Z7505 u24 24) u88 88) u108 108),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R Z7532 u108 108),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R Z4900 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2084 45),Z5646,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6801,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4202 u79 79),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1332 u30 30),(R (R (R Z5287 u39 39) u79 79) u103 103),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u109 Z2316 109),Z5806,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3033,(R (R Z7021 u64 64) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u65 Z446 65),(R Z4542 u60 60),(R Z7823 u108 108),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),(R Z5405 u60 60),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),Z6062,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,Z7174,Z3321,Z3321⟩⟩,⟨⟨Z898,(R (R (R Z4791 u39 39) u72 72) u103 103),Z898,Z898⟩,⟨(R u100 Z1845 100),Z5523,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2676,(R (R Z6470 u24 24) u88 88),Z2676,Z2676⟩,⟨Z3581,(R Z7325 u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R (R Z7573 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1139,(R Z5213 u79 79),Z1139,Z1139⟩,⟨(R Z2157 u46 46),(R (R Z5686 u39 39) u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2890 u88 88),(R (R Z6827 u24 24) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z247,(R (R Z4282 u39 39) u103 103),(R (R Z7675 u24 24) u88 88),Z247⟩,⟨Z1369,(R Z5309 u79 79),Z1369,Z1369⟩,⟨Z2382,(R (R (R Z5829 u39 39) u60 60) u103 103),Z2382,Z2382⟩,⟨Z3079,(R Z7084 u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4628 u39 39) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1590 93),Z5434,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),(R Z6192 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3357,(R (R Z7215 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z933,(R Z4817 u72 72),Z933,Z933⟩,⟨(R Z1894 u39 39),Z5553,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 Z2745 62),(R (R Z6506 u92 92) u108 108),(R u62 Z2745 62),(R u62 Z2745 62)⟩,⟨Z3620,Z7354,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R Z7605 u108 108),(R u65 Z71 65)⟩,⟨Z1186,(R Z5238 u79 79),Z1186,Z1186⟩,⟨Z2197,Z5721,Z2197,Z2197⟩,⟨(R u62 Z2953 62),(R Z6890 u92 92),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4350,(R (R Z7705 u92 92) u108 108),(R Z298 u78 78)⟩,⟨(R Z1408 u92 92),(R (R Z5344 u39 39) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u80 Z2470 80),Z5856,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3211,(R Z7106 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z554,(R Z4662 u60 60),Z554,Z554⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6268 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3454,(R (R Z7236 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z983,(R Z4840 u72 72),Z983,Z983⟩,⟨Z1956,Z5573,Z1956,Z1956⟩,⟨(R Z2782 u126 126),(R Z6568 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3672,Z7385,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4015 u72 72),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5260 u39 39) u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2237 u108 108),(R Z5747 u60 60),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2998 u126 126),(R (R Z6977 u24 24) u88 88),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z354,Z4452,(R Z7767 u64 64),Z354⟩,⟨(R u93 Z1486 93),(R (R Z5382 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),(R Z5988 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3296,Z7134,Z3296,Z3296⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4771 u72 72) u79 79),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u100 Z1753 100),(R (R Z5487 u39 39) u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2659,(R Z6422 u108 108),Z2659,Z2659⟩,⟨Z3500,(R Z7275 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4872 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1975,(R Z5605 u60 60),Z1975,Z1975⟩,⟨Z2818,(R Z6720 u92 92),Z2818,Z2818⟩,⟨Z3741,(R (R Z7509 u24 24) u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R Z7547 u108 108),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R Z5196 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2121 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,Z6809,Z2868,Z2868⟩⟩,⟨⟨Z194,(R (R (R Z4223 u39 39) u79 79) u103 103),(R (R Z7663 u24 24) u88 88),Z194⟩,⟨Z1350,(R Z5293 u79 79),Z1350,Z1350⟩,⟨(R u109 Z2320 109),(R Z5811 u60 60),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3038,(R (R Z7041 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z459,Z4596,Z459,Z459⟩,⟨(R u29 Z1555 29),Z5411,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R Z6074 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3326,(R Z7181 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z908,(R Z4798 u72 72),Z908,Z908⟩,⟨(R u100 Z1851 100),Z5527,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2693 49),(R (R Z6478 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3587,(R (R Z7333 u24 24) u88 88),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3857,(R (R (R Z7577 u24 24) u64 64) u88 88),(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),(R Z5218 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2179,Z5693,Z2179,Z2179⟩,⟨(R u49 Z2908 49),(R (R Z6832 u92 92) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4310,(R (R Z7680 u24 24) u88 88),(R u14 Z261 14)⟩,⟨Z1380,Z5322,Z1380,Z1380⟩,⟨(R u45 Z2394 45),(R (R (R Z5836 u39 39) u60 60) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3099 u108 108),Z7089,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z524,(R (R Z4635 u39 39) u103 103),Z524,Z524⟩,⟨Z1606,Z5439,Z1606,Z1606⟩,⟨(R u49 Z2576 49),Z6216,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3392,Z7221,Z3392,Z3392⟩⟩,⟨⟨Z955,(R Z4822 u72 72),Z955,Z955⟩,⟨(R Z1920 u103 103),Z5558,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 Z2751 62),(R Z6528 u92 92),(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3637,(R Z7363 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3942 u39 39) u103 103),(R Z7614 u108 108),(R u1 Z90 1)⟩,⟨Z1192,(R Z5243 u79 79),Z1192,Z1192⟩,⟨Z2209,(R (R Z5726 u39 39) u103 103),Z2209,Z2209⟩,⟨Z2975,Z6912,Z2975,Z2975⟩⟩,⟨⟨Z305,Z4370,(R (R Z7713 u92 92) u108 108),Z305⟩,⟨Z1412,Z5351,Z1412,Z1412⟩,⟨(R u80 Z2481 80),(R Z5863 u60 60),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7110 u24 24) u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4682 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5473 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z6288,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3460,(R Z7242 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z988,(R Z4845 u72 72),Z988,Z988⟩,⟨Z1962,(R Z5578 u60 60),Z1962,Z1962⟩,⟨(R Z2786 u126 126),(R Z6632 u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3710,Z7491,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z7646 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R Z5264 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,(R (R Z5790 u39 39) u103 103),Z2241,Z2241⟩,⟨Z3016,(R Z6982 u92 92),Z3016,Z3016⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4466,(R Z7779 u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1490 93),(R Z5387 u60 60),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),Z6006,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3307,(R Z7145 u108 108),Z3307,Z3307⟩⟩,⟨⟨(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80),(R (R (R (R Z4776 u39 39) u72 72) u79 79) u103 103),(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80)⟩,⟨Z1763,Z5494,Z1763,Z1763⟩,⟨Z2663,Z6444,Z2663,Z2663⟩,⟨Z3509,Z7284,Z3509,Z3509⟩⟩,⟨⟨Z1025,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1025,Z1025⟩,⟨Z2045,Z5620,Z2045,Z2045⟩,⟨Z2831,(R Z6737 u92 92),Z2831,Z2831⟩,⟨Z3761,(R Z7513 u92 92),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R (R Z7521 u64 64) u92 92),(R u1 Z9 1)⟩,⟨(R Z1039 u92 92),(R Z4885 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2056 u36 36),(R (R Z5628 u39 39) u103 103),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z2838 u103 103),Z6766,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z147,(R Z4032 u72 72),(R (R (R Z7651 u24 24) u64 64) u88 88),Z147⟩,⟨Z1321,(R Z5279 u79 79),Z1321,Z1321⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),Z5797,(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,⟨(R Z3024 u60 60),(R Z7000 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z406,(R Z4502 u60 60),(R Z7799 u108 108),Z406⟩,⟨(R u93 Z1495 93),(R (R Z5393 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z6024,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3313 u126 126),(R Z7154 u108 108),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4783 u72 72) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5500 u60 60),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2668 100),(R (R Z6456 u24 24) u88 88),(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3531,(R Z7313 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R Z7565 u64 64),(R u65 Z30 65)⟩,⟨(R (R Z1116 u24 24) u30 30),(R Z5203 u79 79),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2139,Z5675,Z2139,Z2139⟩,⟨Z2877,(R (R Z6820 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z221 65),(R Z4236 u79 79),(R (R (R Z7668 u24 24) u88 88) u108 108),(R u65 Z221 65)⟩,⟨(R Z1356 u92 92),(R Z5299 u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2325 109),(R (R (R Z5820 u39 39) u60 60) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3045,Z7054,Z3045,Z3045⟩⟩,⟨⟨(R u14 Z478 14),(R Z4612 u60 60),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1566 29),Z5422,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3337,(R Z7204 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z924,(R Z4804 u72 72),Z924,Z924⟩,⟨(R u100 Z1863 100),(R (R Z5534 u39 39) u103 103),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2720 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3613,(R (R Z7338 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R Z7585 u92 92),(R u65 Z64 65)⟩,⟨Z1148,(R (R (R Z5227 u39 39) u79 79) u103 103),Z1148,Z1148⟩,⟨(R Z2185 u108 108),Z5701,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2928 113),(R Z6856 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4333,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u14 Z267 14)⟩,⟨Z1401,(R (R Z5332 u39 39) u103 103),Z1401,Z1401⟩,⟨(R u109 Z2420 109),(R Z5844 u60 60),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7097,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4646 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z5449,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2587 49),Z6244,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3417,(R (R Z7229 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z968,(R Z4829 u72 72),Z968,Z968⟩,⟨Z1936,(R (R (R Z5563 u39 39) u60 60) u103 103),Z1936,Z1936⟩,⟨Z2764,(R Z6542 u108 108),Z2764,Z2764⟩,⟨Z3645,(R Z7376 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3992 u72 72),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u1 Z101 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z5250 u39 39) u79 79) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2230,(R Z5735 u60 60),Z2230,Z2230⟩,⟨Z2988,(R (R Z6959 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨(R Z323 u39 39),(R Z4411 u60 60),(R Z7740 u64 64),(R Z323 u39 39)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5360 u60 60),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u49 Z2496 49),Z5958,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3246,(R (R Z7116 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4708,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1735 u36 36),(R Z5478 u60 60),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2628,(R (R Z6402 u24 24) u88 88),Z2628,Z2628⟩,⟨Z3467,(R Z7264 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z997,(R Z4852 u72 72),Z997,Z997⟩,⟨Z1967,Z5592,Z1967,Z1967⟩,⟨Z2796,Z6660,Z2796,Z2796⟩,⟨Z3726,(R (R Z7502 u24 24) u88 88),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,Z7528,(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R (R Z4895 u60 60) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z2073 100),(R Z5635 u60 60),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2843,(R (R Z6794 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4040 u60 60) u72 72),(R (R Z7655 u24 24) u88 88),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1328 u30 30),(R Z5284 u79 79),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2313 109),Z5802,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3030,(R Z7015 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u65 Z434 65),Z4519,(R Z7817 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1499 93),Z5399,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,Z6036,Z2522,Z2522⟩,⟨Z3318,Z7168,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4787 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1801 100),(R Z5507 u60 60),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2672,(R (R Z6464 u24 24) u88 88),Z2672,Z2672⟩,⟨Z3564,(R (R Z7320 u24 24) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R (R Z7570 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1127,(R Z5208 u79 79),Z1127,Z1127⟩,⟨Z2151,(R (R Z5682 u39 39) u103 103),Z2151,Z2151⟩,⟨Z2887,(R (R Z6824 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z233 65),Z4254,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u65 Z233 65)⟩,⟨Z1360,(R (R Z5304 u60 60) u79 79),Z1360,Z1360⟩,⟨(R u109 Z2357 109),(R (R (R Z5825 u39 39) u60 60) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3049,Z7060,Z3049,Z3049⟩⟩,⟨⟨Z495,(R (R Z4624 u39 39) u103 103),Z495,Z495⟩,⟨(R u93 Z1580 93),Z5426,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3352,Z7209,Z3352,Z3352⟩⟩,⟨⟨Z930,(R Z4812 u72 72),Z930,Z930⟩,⟨(R (R u100 Z1868 100) u108 108),Z5538,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u62 Z2736 62),(R Z6496 u92 92),(R u62 Z2736 62),(R u62 Z2736 62)⟩,⟨Z3617,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7592,(R u65 Z68 65)⟩,⟨(R Z1169 u24 24),(R Z5231 u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2189,Z5718,Z2189,Z2189⟩,⟨Z2942,Z6871,Z2942,Z2942⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4338 u39 39) u103 103),(R (R Z7698 u92 92) u108 108),(R (R Z294 u72 72) u78 78)⟩,⟨Z1405,Z5339,Z1405,Z1405⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5851 u60 60),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z7101,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4652,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1659,Z5455,Z1659,Z1659⟩,⟨(R u49 Z2591 49),(R Z6252 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3430,(R (R Z7233 u24 24) u88 88),Z3430,Z3430⟩⟩,⟨⟨Z972,(R (R Z4835 u60 60) u72 72),Z972,Z972⟩,⟨(R Z1948 u46 46),(R Z5569 u60 60),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2776,Z6560,Z2776,Z2776⟩,⟨Z3665,(R Z7380 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4002 u72 72),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u65 Z115 65)⟩,⟨Z1254,(R (R Z5255 u60 60) u79 79),Z1254,Z1254⟩,⟨Z2234,Z5742,Z2234,Z2234⟩,⟨(R Z2995 u126 126),(R (R Z6974 u24 24) u88 88),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4438 u39 39) u103 103),(R Z7749 u108 108),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z5368,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R u49 Z2505 49),(R (R Z5982 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3261,(R Z7124 u92 92),Z3261,Z3261⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R Z4768 u72 72) u79 79),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1750 100),(R (R Z5483 u39 39) u103 103),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6412,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩,⟨Z3495,(R Z7272 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z1004,(R (R (R Z4868 u39 39) u72 72) u103 103),Z1004,Z1004⟩,⟨Z1972,Z5601,Z1972,Z1972⟩,⟨(R Z2810 u39 39),(R Z6688 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3733,(R (R Z7506 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,Z7533,(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R (R Z4902 u60 60) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2110 109),(R Z5647 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6803,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4206 u79 79),(R (R (R Z7660 u24 24) u88 88) u108 108),(R u76 Z181 76)⟩,⟨Z1341,(R (R (R Z5288 u39 39) u79 79) u103 103),Z1341,Z1341⟩,⟨(R u109 Z2317 109),Z5807,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3034,(R Z7035 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4591 u39 39) u103 103),(R (R Z7826 u64 64) u108 108),(R u65 Z447 65)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5407,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u49 Z2526 49),Z6064,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3323,Z7175,Z3323,Z3323⟩⟩,⟨⟨Z905,(R Z4792 u72 72),Z905,Z905⟩,⟨(R u100 Z1847 100),(R (R Z5524 u39 39) u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2681,(R (R Z6472 u24 24) u88 88),Z2681,Z2681⟩,⟨Z3582,Z7326,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3850,(R (R Z7574 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z1140,(R (R (R Z5214 u39 39) u79 79) u103 103),Z1140,Z1140⟩,⟨(R Z2159 u46 46),Z5688,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2891 u88 88),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u14 Z249 14),Z4288,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u14 Z249 14)⟩,⟨Z1370,(R (R Z5311 u60 60) u79 79),Z1370,Z1370⟩,⟨(R u45 Z2383 45),(R (R Z5831 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3080,Z7085,Z3080,Z3080⟩⟩,⟨⟨Z505,(R (R Z4631 u39 39) u103 103),Z505,Z505⟩,⟨(R u93 Z1592 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),Z6196,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3359,Z7218,Z3359,Z3359⟩⟩,⟨⟨Z934,(R (R (R Z4818 u39 39) u72 72) u103 103),Z934,Z934⟩,⟨(R u109 Z1905 109),Z5554,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2748 62),(R (R Z6508 u92 92) u108 108),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3632,Z7357,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,Z3882,(R Z7611 u64 64),Z87⟩,⟨Z1187,(R (R (R Z5239 u39 39) u79 79) u103 103),Z1187,Z1187⟩,⟨Z2198,(R Z5722 u60 60),Z2198,Z2198⟩,⟨(R u62 Z2964 62),Z6899,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4357 u60 60),(R Z7707 u92 92),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1409 u92 92),Z5345,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u80 Z2471 80),(R Z5857 u60 60),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7107 u24 24) u88 88) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z558,(R Z4663 u60 60),Z558,Z558⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z6272,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3455,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z984,(R (R (R Z4841 u39 39) u72 72) u103 103),Z984,Z984⟩,⟨Z1957,(R Z5574 u60 60),Z1957,Z1957⟩,⟨Z2783,(R Z6576 u108 108),Z2783,Z2783⟩,⟨Z3691,Z7395,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4016 u72 72),(R (R Z7643 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),(R Z5261 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2238 u108 108),Z5749,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2999,(R (R Z6978 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z357,Z4454,(R Z7775 u64 64),Z357⟩,⟨(R u93 Z1487 93),Z5383,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),Z5996,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3297,(R Z7138 u108 108),Z3297,Z3297⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4772 u72 72) u79 79),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u100 Z1754 100),Z5489,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2660 100),(R Z6424 u108 108),(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3503,(R (R Z7277 u64 64) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z1012 u24 24),(R (R Z4873 u60 60) u72 72),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1976,Z5607,Z1976,Z1976⟩,⟨Z2820,Z6729,Z2820,Z2820⟩,⟨Z3756,(R (R Z7510 u24 24) u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R (R Z7551 u64 64) u108 108),(R u65 Z26 65)⟩,⟨Z1095,(R Z5197 u79 79),Z1095,Z1095⟩,⟨(R u109 Z2122 109),Z5658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,(R Z6811 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4224 u39 39) u79 79) u103 103),(R (R Z7664 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z1351,(R Z5294 u79 79),Z1351,Z1351⟩,⟨(R u109 Z2321 109),Z5813,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3041,Z7044,Z3041,Z3041⟩⟩,⟨⟨(R u14 Z465 14),Z4597,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1556 29),(R Z5412 u60 60),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R Z6076 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3327,Z7183,Z3327,Z3327⟩⟩,⟨⟨Z920,(R Z4799 u72 72),Z920,Z920⟩,⟨(R u100 Z1854 100),Z5528,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2708 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3589,(R (R Z7334 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z7578 u92 92),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),(R (R Z5219 u60 60) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2180,Z5694,Z2180,Z2180⟩,⟨(R u49 Z2913 49),(R Z6834 u92 92),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u14 Z262 14),Z4313,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u14 Z262 14)⟩,⟨Z1381,Z5323,Z1381,Z1381⟩,⟨(R u45 Z2395 45),Z5839,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7091,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z525,(R (R Z4636 u39 39) u103 103),Z525,Z525⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),Z5443,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u49 Z2577 49),Z6224,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3393,Z7222,Z3393,Z3393⟩⟩,⟨⟨Z959,(R (R Z4823 u60 60) u72 72),Z959,Z959⟩,⟨Z1924,(R (R Z5559 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u62 Z2752 62),(R (R Z6532 u64 64) u92 92),(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3639,Z7364,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3963 u60 60),(R (R Z7617 u64 64) u108 108),(R u1 Z91 1)⟩,⟨Z1193,(R (R Z5244 u60 60) u79 79),Z1193,Z1193⟩,⟨Z2210,(R (R Z5727 u39 39) u103 103),Z2210,Z2210⟩,⟨Z2976,Z6924,Z2976,Z2976⟩⟩,⟨⟨Z306,Z4387,(R (R Z7714 u92 92) u108 108),Z306⟩,⟨Z1414,Z5354,Z1414,Z1414⟩,⟨(R Z2482 u108 108),Z5865,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3237 u61 61),(R (R (R Z7111 u24 24) u88 88) u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4684 u60 60),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5474,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3462,Z7249,Z3462,Z3462⟩⟩,⟨⟨Z989,(R (R Z4846 u60 60) u72 72),Z989,Z989⟩,⟨Z1963,Z5580,Z1963,Z1963⟩,⟨Z2787,(R Z6636 u108 108),Z2787,Z2787⟩,⟨Z3718,Z7492,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4021 u72 72),(R (R Z7647 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),(R (R Z5265 u60 60) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2243,(R (R Z5791 u39 39) u103 103),Z2243,Z2243⟩,⟨Z3018,(R Z6984 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z375 u16 16),Z4470,Z7784,(R Z375 u16 16)⟩,⟨(R u93 Z1491 93),Z5389,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),Z6008,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3308,Z7150,Z3308,Z3308⟩⟩,⟨⟨Z830,(R (R Z4777 u72 72) u79 79),Z830,Z830⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨(R u100 Z2664 100),(R Z6448 u64 64),(R u100 Z2664 100),(R u100 Z2664 100)⟩,⟨Z3512,(R Z7291 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z1031,(R (R (R Z4878 u39 39) u72 72) u103 103),Z1031,Z1031⟩,⟨Z2046,Z5621,Z2046,Z2046⟩,⟨(R Z2834 u103 103),Z6744,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3762,(R (R Z7515 u92 92) u108 108),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3769,Z7525,(R u1 Z10 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4886 u60 60) u72 72),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u100 Z2067 100),(R (R (R Z5629 u39 39) u60 60) u103 103),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2839 u103 103),(R (R Z6767 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z4036 u72 72),(R (R Z7652 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨Z1322,(R Z5280 u79 79),Z1322,Z1322⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),Z5798,(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,⟨Z3026,(R Z7009 u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u1 Z408 1),(R Z4503 u60 60),(R (R Z7802 u64 64) u108 108),(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),(R (R (R Z5394 u39 39) u60 60) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),(R Z6026 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3314 u126 126),(R Z7155 u108 108),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4784 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1791 u39 39),Z5502,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2669,(R (R Z6458 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3536,Z7314,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R (R (R Z7567 u24 24) u88 88) u92 92),(R u65 Z31 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z5204 u79 79),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2145,Z5676,Z2145,Z2145⟩,⟨Z2878,(R (R Z6821 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4241 u60 60) u79 79),(R (R (R Z7669 u24 24) u88 88) u108 108),(R u65 Z226 65)⟩,⟨(R Z1357 u92 92),(R (R Z5300 u60 60) u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3046,Z7055,Z3046,Z3046⟩⟩,⟨⟨(R Z483 u12 12),Z4618,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1567 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),Z6138,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3339,Z7205,Z3339,Z3339⟩⟩,⟨⟨Z926,(R (R (R Z4805 u39 39) u72 72) u103 103),Z926,Z926⟩,⟨(R (R u100 Z1865 100) u108 108),Z5535,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u113 Z2726 113),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3614,(R (R Z7339 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R (R Z7587 u64 64) u92 92),(R u65 Z65 65)⟩,⟨Z1161,(R Z5228 u79 79),Z1161,Z1161⟩,⟨(R Z2186 u108 108),(R Z5702 u60 60),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2933 113),Z6861,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z270,Z4334,(R Z7688 u92 92),Z270⟩,⟨Z1402,Z5335,Z1402,Z1402⟩,⟨Z2435,Z5846,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7098,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z538,(R (R Z4647 u39 39) u103 103),Z538,Z538⟩,⟨(R u80 Z1642 80),Z5450,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2588 49),(R (R Z6246 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3422,(R (R Z7230 u24 24) u88 88),Z3422,Z3422⟩⟩,⟨⟨Z969,(R (R (R Z4830 u39 39) u72 72) u103 103),Z969,Z969⟩,⟨Z1937,(R (R Z5565 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2770,(R Z6544 u108 108),Z2770,Z2770⟩,⟨Z3647,(R Z7377 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3994 u72 72),(R (R (R Z7635 u24 24) u88 88) u92 92),(R u1 Z102 1)⟩,⟨(R Z1198 u88 88),(R Z5252 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2231,Z5737,Z2231,Z2231⟩,⟨Z2992,(R Z6964 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4418,(R Z7741 u108 108),(R (R Z347 u72 72) u79 79)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5362,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u49 Z2497 49),Z5964,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3258,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4718,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1736 u36 36),Z5480,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R Z6404 u24 24) u88 88),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,⟨Z3488,(R Z7265 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z998,(R Z4855 u72 72),Z998,Z998⟩,⟨Z1968,Z5593,Z1968,Z1968⟩,⟨Z2802,Z6664,Z2802,Z2802⟩,⟨Z3729,(R (R Z7503 u24 24) u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,Z7529,(R u65 Z19 65)⟩,⟨Z1065,(R Z4897 u72 72),Z1065,Z1065⟩,⟨(R (R Z2080 u72 72) u103 103),Z5643,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2846,Z6796,Z2846,Z2846⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),(R Z4045 u72 72),(R (R Z7656 u24 24) u88 88),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1329 u30 30),(R (R (R Z5285 u39 39) u79 79) u103 103),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 Z2314 109),Z5803,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3031,(R Z7017 u108 108),Z3031,Z3031⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4522 u39 39) u103 103),(R Z7818 u108 108),(R u65 Z440 65)⟩,⟨(R u93 Z1527 93),(R Z5400 u60 60),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R (R Z6054 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,(R Z7171 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z883,(R Z4788 u72 72),Z883,Z883⟩,⟨Z1811,(R (R Z5513 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u100 Z2673 100),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3566,Z7323,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3843,(R (R (R Z7571 u24 24) u88 88) u108 108),(R u1 Z37 1)⟩,⟨Z1128,(R Z5210 u79 79),Z1128,Z1128⟩,⟨Z2152,(R (R Z5683 u39 39) u103 103),Z2152,Z2152⟩,⟨(R Z2888 u88 88),(R (R Z6825 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),Z4261,(R (R Z7673 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1362,(R Z5306 u79 79),Z1362,Z1362⟩,⟨(R u109 Z2360 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3050,Z7066,Z3050,Z3050⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4625 u39 39) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1581 93),Z5427,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3353,Z7210,Z3353,Z3353⟩⟩,⟨⟨Z931,(R Z4814 u72 72),Z931,Z931⟩,⟨(R (R u100 Z1869 100) u108 108),Z5541,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u62 Z2742 62),(R Z6498 u92 92),(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3618,(R (R Z7346 u92 92) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R Z7598 u108 108),(R u65 Z69 65)⟩,⟨(R Z1171 u24 24),(R Z5234 u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2192,Z5719,Z2192,Z2192⟩,⟨Z2946,(R Z6882 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4340 u39 39) u103 103),(R Z7699 u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨Z1406,Z5341,Z1406,Z1406⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5853,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z7103,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z547 76),Z4656,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5456 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6256,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3451,(R (R Z7234 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z979,(R Z4837 u72 72),Z979,Z979⟩,⟨Z1953,Z5571,Z1953,Z1953⟩,⟨Z2779,Z6564,Z2779,Z2779⟩,⟨Z3668,(R (R Z7382 u64 64) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4006 u72 72),(R (R (R Z7640 u24 24) u88 88) u92 92),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),(R Z5257 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,Z5743,Z2235,Z2235⟩,⟨Z2996,(R (R (R Z6975 u24 24) u88 88) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4440 u39 39) u103 103),(R Z7758 u64 64),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1484 93),Z5369,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),(R (R Z5984 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,(R Z7126 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R Z4769 u72 72) u79 79),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u100 Z1751 100),(R (R Z5484 u39 39) u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2653 u36 36) u60 60),Z6414,(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩,⟨Z3496,(R Z7273 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z1005,(R Z4869 u72 72),Z1005,Z1005⟩,⟨Z1973,Z5603,Z1973,Z1973⟩,⟨Z2815,(R Z6706 u64 64),Z2815,Z2815⟩,⟨Z3735,(R (R Z7507 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,Z7536,(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R Z5194 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2115 109),Z5649,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6806 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4220 u79 79),(R (R Z7661 u24 24) u88 88),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1342,(R (R (R (R Z5289 u39 39) u60 60) u79 79) u103 103),Z1342,Z1342⟩,⟨(R u109 Z2318 109),(R Z5808 u60 60),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3035,Z7039,Z3035,Z3035⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4592 u39 39) u103 103),(R Z7830 u108 108),(R u65 Z452 65)⟩,⟨Z1553,Z5408,Z1553,Z1553⟩,⟨(R u49 Z2527 49),Z6070,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3324,(R (R Z7176 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z906,(R Z4795 u72 72),Z906,Z906⟩,⟨(R u100 Z1848 100),Z5525,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2682 49),(R (R Z6474 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3585,Z7327,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R (R Z7575 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1141,(R Z5216 u79 79),Z1141,Z1141⟩,⟨Z2170,Z5689,Z2170,Z2170⟩,⟨(R Z2892 u88 88),(R Z6829 u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u14 Z256 14),Z4292,(R (R Z7678 u24 24) u88 88),(R u14 Z256 14)⟩,⟨Z1374,Z5315,Z1374,Z1374⟩,⟨(R u45 Z2385 45),(R (R (R Z5832 u39 39) u60 60) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3083,Z7086,Z3083,Z3083⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4632 u39 39) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1594 93),Z5436,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2574,(R Z6208 u108 108),Z2574,Z2574⟩,⟨Z3372,Z7219,Z3372,Z3372⟩⟩,⟨⟨Z936,(R Z4819 u72 72),Z936,Z936⟩,⟨(R u109 Z1906 109),Z5555,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2749 62),(R Z6512 u92 92),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3633,(R Z7361 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7612 u108 108),Z88⟩,⟨Z1190,(R Z5241 u79 79),Z1190,Z1190⟩,⟨Z2199,Z5724,Z2199,Z2199⟩,⟨(R u62 Z2965 62),(R (R Z6905 u24 24) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z300,(R Z4358 u60 60),(R (R Z7711 u64 64) u92 92),Z300⟩,⟨(R Z1410 u92 92),Z5347,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u80 Z2476 80),Z5859,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7108 u24 24) u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4664 u60 60),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5461 u60 60),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),Z6284,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3456,(R Z7239 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z985,(R Z4842 u72 72),Z985,Z985⟩,⟨Z1960,Z5576,Z1960,Z1960⟩,⟨(R Z2784 u126 126),Z6580,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3696,(R Z7396 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4017 u39 39) u72 72) u103 103),(R (R Z7644 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),(R Z5262 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2239 u108 108),(R Z5751 u60 60),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3011,(R (R Z6979 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z360,(R Z4458 u60 60),(R Z7776 u108 108),Z360⟩,⟨(R u93 Z1488 93),Z5385,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z5998,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3298,Z7139,Z3298,Z3298⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4773 u72 72) u79 79),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1755,(R Z5491 u60 60),Z1755,Z1755⟩,⟨Z2661,Z6428,Z2661,Z2661⟩,⟨Z3505,Z7280,Z3505,Z3505⟩⟩,⟨⟨Z1018,(R Z4875 u72 72),Z1018,Z1018⟩,⟨Z2030,(R (R Z5617 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2822,Z6734,Z2822,Z2822⟩,⟨Z3758,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,Z7552,(R u65 Z27 65)⟩,⟨Z1102,(R Z5199 u79 79),Z1102,Z1102⟩,⟨(R u109 Z2128 109),Z5659,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2871,Z6815,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z200 1),(R Z4233 u79 79),(R (R Z7665 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1353,(R (R Z5295 u60 60) u79 79),Z1353,Z1353⟩,⟨(R u109 Z2322 109),(R Z5815 u60 60),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,(R Z7046 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u14 Z466 14),Z4605,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1557 29),Z5414,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),Z6092,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3328,Z7185,Z3328,Z3328⟩⟩,⟨⟨Z921,(R Z4800 u72 72),Z921,Z921⟩,⟨(R u100 Z1856 100),(R Z5529 u60 60),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2713 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3591,(R (R Z7335 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7579 u92 92),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),(R Z5221 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2182,Z5697,Z2182,Z2182⟩,⟨(R Z2916 u61 61),(R Z6836 u92 92),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z263,Z4314,(R (R Z7683 u24 24) u88 88),Z263⟩,⟨Z1382,(R Z5324 u60 60),Z1382,Z1382⟩,⟨(R u45 Z2398 45),(R Z5840 u60 60),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7093,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z530,(R (R (R Z4638 u39 39) u60 60) u103 103),Z530,Z530⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z5445,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2578 49),Z6228,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3395,Z7224,Z3395,Z3395⟩⟩,⟨⟨Z960,(R Z4825 u72 72),Z960,Z960⟩,⟨Z1928,(R (R Z5560 u39 39) u103 103),Z1928,Z1928⟩,⟨(R u62 Z2754 62),Z6536,(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3641,Z7365,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3986 u72 72),Z7619,(R u1 Z92 1)⟩,⟨Z1194,(R Z5246 u79 79),Z1194,Z1194⟩,⟨Z2211,(R (R Z5728 u39 39) u103 103),Z2211,Z2211⟩,⟨Z2982,(R (R Z6947 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z308,(R (R Z4391 u39 39) u103 103),(R (R (R Z7717 u64 64) u92 92) u108 108),Z308⟩,⟨Z1415,(R (R Z5355 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u49 Z2490 49),(R Z5867 u60 60),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3242,(R (R Z7112 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4690,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1712,Z5475,Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,(R Z7258 u108 108),Z3463,Z3463⟩⟩,⟨⟨Z991,(R Z4848 u72 72),Z991,Z991⟩,⟨Z1964,(R Z5581 u60 60),Z1964,Z1964⟩,⟨Z2789,(R Z6648 u108 108),Z2789,Z2789⟩,⟨Z3722,(R Z7494 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4024 u72 72),(R (R Z7648 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1304,(R Z5267 u79 79),Z1304,Z1304⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z5792 u39 39) u103 103),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R Z3020 u60 60),(R Z6987 u92 92),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4490,Z7794,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1492 93),(R (R Z5390 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),Z6012,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3309,(R Z7151 u64 64),Z3309,Z3309⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4779 u72 72) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z5496 u60 60),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2665,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2665,Z2665⟩,⟨Z3517,Z7307,Z3517,Z3517⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z4879 u39 39) u72 72) u103 103),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2050,(R Z5622 u60 60),Z2050,Z2050⟩,⟨Z2835,Z6746,Z2835,Z2835⟩,⟨Z3763,(R Z7516 u92 92),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35198 ok35198)
