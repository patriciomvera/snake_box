import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s20660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130534357749841932) (lf 57349) (lf 57349)) (node (lf 11363716799950764670996) (lf 7305793440084505690132) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 8389402717) (lf 3178801)) (node (node (lf 1006739467) (lf 1130512369261789222) (lf 1006739467) (lf 1006739467)) (node (lf 1564851) (lf 101166210482214) (lf 1564851) (lf 1564851)) (lf 1958119) (lf 3391869)) (node (node (lf 819742003734659206) (lf 138005219033168) (lf 819742003734659206) (lf 819742003734659206)) (lf 12027736550504451858438) (lf 68727597867061) (lf 1638472)) (node (node (lf 101716168335525) (lf 1107960283043332104) (lf 101716168335525) (lf 101716168335525)) (lf 14430134419) (lf 2056427) (lf 139649520484396))) (node (node (node (lf 2483134469) (lf 1062934733740933134) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 972859988790083606) (lf 1499191) (lf 1499191)) (lf 15101321431) (lf 3178821)) (node (node (lf 13758472325) (lf 118757658394672) (lf 13758472325) (lf 13758472325)) (node (lf 12953559221) (lf 107757508788272) (lf 12953559221) (lf 12953559221)) (lf 136354878750920) (lf 1294366)) (node (node (lf 1269899) (lf 666607514862911496) (lf 1269899) (lf 1269899)) (lf 44535120437257) (lf 66528440148023) (lf 6420223629252828135454)) (node (node (lf 15772016811) (lf 8707754992490189996044) (lf 15772016811) (lf 15772016811)) (lf 103367511432038939215151126) (lf 17114833089) (lf 109964048269376))) (node (node (node (lf 1543577607) (lf 1071941933398343700) (lf 1543577607) (lf 1543577607)) (node (lf 7010591510958326464662) (lf 101166076002340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 942183) (lf 3391829)) (node (node (lf 1171593) (lf 130854233006190) (lf 1171593) (lf 1171593)) (node (lf 8523341855) (lf 972886383511928902) (lf 8523341855) (lf 8523341855)) (lf 13429720636300764741676) (lf 109962706092076)) (node (node (lf 10773348927599102173188) (lf 7305649318299359805448) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 128656552321162) (lf 135805995245751) (lf 7895981175048344272936)) (node (node (lf 1062952877763625100) (lf 9076536752677232869390) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 794713) (lf 3219847) (lf 738675560167014408))) (node (node (node (lf 11208417415) (lf 90170355744804) (lf 11208417415) (lf 11208417415)) (node (lf 1116994424628740264) (lf 8707755005684329529380) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1941733) (lf 3195245)) (node (node (lf 98966046916740) (lf 1130533262130511942) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926223011888) (lf 972886377069412422) (lf 175926223011888) (lf 175926223011888)) (lf 140203773452463) (lf 139649654702126)) (node (node (lf 10847144912193109417990) (lf 101164197216264) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1062970472097415308) (lf 2040055) (lf 9150548923247225389096)) (node (node (lf 35737416622125) (lf 8781325800401094754324) (lf 35737416622125) (lf 35737416622125)) (lf 1810643) (lf 3424537) (lf 698136016963354636)))) (node (node (node (node (lf 1106053) (lf 738675560569667598) (lf 1106053) (lf 1106053)) (node (lf 103916265447589) (lf 891794095449096212) (lf 103916265447589) (lf 103916265447589)) (lf 15101305037) (lf 3391797)) (node (node (lf 13624270987) (lf 1062940781927301158) (lf 13624270987) (lf 13624270987)) (node (lf 1466539) (lf 7969876236634862157862) (lf 1466539) (lf 1466539)) (lf 16577847527) (lf 3539325)) (node (node (lf 963870386419851398) (lf 1071975466825269336) (lf 963870386419851398) (lf 963870386419851398)) (lf 117661167575174) (lf 136905641320629) (lf 138552156323916)) (node (node (lf 12416524455) (lf 666609716033650700) (lf 12416524455) (lf 12416524455)) (lf 5973254165) (lf 16980549869) (lf 105564793733166))) (node (node (node (lf 10000343173) (lf 747682760227078164) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578646) (lf 8707745990788493377558) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 17114587295) (lf 3342661)) (node (node (lf 1171471) (lf 134150821412912) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 1062958370958917680) (lf 16980091061) (lf 16980091061)) (lf 136354878521512) (lf 94569274638376)) (node (node (lf 10551960982613777399822) (lf 666607517010395144) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 13490512069) (lf 113039213253971786519461942) (lf 95668115193886)) (node (node (lf 59926672416805) (lf 6051198666989325418510) (lf 59926672416805) (lf 59926672416805)) (lf 135804116164759) (lf 16980582625) (lf 112163608428616))) (node (node (node (lf 2617368583) (lf 85222217875478) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651826838) (lf 972867685371478052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990885) (lf 3359067)) (node (node (lf 1543675923) (lf 891820488761327684) (lf 1543675923) (lf 1543675923)) (node (lf 12819292335) (lf 134152767570000) (lf 12819292335) (lf 12819292335)) (lf 139104127590605) (lf 136350985551916)) (node (node (lf 99517413499013) (lf 7305658325498614562824) (lf 99517413499013) (lf 99517413499013)) (lf 59928820162573) (lf 135805189939383) (lf 7527055300772736909352)) (node (node (lf 61026184060943) (lf 101164599869454) (lf 61026184060943) (lf 61026184060943)) (lf 8120901705) (lf 3547567) (lf 138001058430984))) (node (node (node (lf 1122313) (lf 1130512369127571492) (lf 1122313) (lf 1122313)) (node (lf 499763) (lf 972867685371740196) (lf 499763) (lf 499763)) (lf 16443613413) (lf 3211639)) (node (node (lf 3691241495) (lf 1130537660177088582) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 1107994367903793222) (lf 1613893) (lf 1613893)) (lf 139654017663150) (lf 138550545711156)) (node (node (lf 127005875314855) (lf 1098979473275912200) (lf 127005875314855) (lf 127005875314855)) (lf 7449747471) (lf 16712114393) (lf 7379481350381815316524)) (node (node (lf 1466419) (lf 7305649324896429572116) (lf 1466419) (lf 1466419)) (lf 1827027) (lf 3490079) (lf 738675560435449868)))) (node (node (node (node (lf 1204363) (lf 101165472792590) (lf 1204363) (lf 1204363)) (node (lf 134702591025301) (lf 8781623037976501747732) (lf 134702591025301) (lf 134702591025301)) (lf 794719) (lf 3424567)) (node (node (lf 1206988890263601156) (lf 1107976778201088038) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 2056363) (lf 1071947978161913894) (lf 2056363) (lf 2056363)) (lf 15503777959) (lf 3506559)) (node (node (lf 5972877321) (lf 1108015261108060268) (lf 5972877321) (lf 5972877321)) (lf 1646665) (lf 139104664461493) (lf 138552827412566)) (node (node (lf 11342749833) (lf 891789696731316236) (lf 11342749833) (lf 11342749833)) (lf 12544200349672228290580) (lf 2089087) (lf 9298077843139431333934))) (node (node (node (lf 11074117765) (lf 882790749048438804) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091735) (lf 1062931982679932950) (lf 105015777091735) (lf 105015777091735)) (lf 1585320401457348688) (lf 3260743)) (node (node (lf 10671480971) (lf 108864000450630) (lf 10671480971) (lf 10671480971)) (node (lf 4362592303) (lf 134148203872304) (lf 4362592303) (lf 4362592303)) (lf 16040960235) (lf 117659019165736)) (node (node (lf 1843359) (lf 828744803935240200) (lf 1843359) (lf 1843359)) (lf 119310502109321) (lf 140204444672243) (lf 8265105202209998159902)) (node (node (lf 130303739125925) (lf 738668407435853838) (lf 130303739125925) (lf 130303739125925)) (lf 9076770979996205891734) (lf 139654890193088) (lf 139651667968076))) (node (node (node (lf 4765048839) (lf 82468741013526) (lf 4765048839) (lf 4765048839)) (node (lf 136901614297269) (lf 972878685588357156) (lf 136901614297269) (lf 136901614297269)) (lf 133056612319460) (lf 3375457)) (node (node (lf 12013723795) (lf 972885282054144068) (lf 12013723795) (lf 12013723795)) (node (lf 17114325167) (lf 7969885260326791331908) (lf 17114325167) (lf 17114325167)) (lf 1135037413930598604) (lf 100067235512366)) (node (node (lf 1026919682631073957) (lf 101164196954120) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 130305886871693) (lf 9150697582724241866934) (lf 105564391079976)) (node (node (lf 131404458746023) (lf 891790796914212878) (lf 131404458746023) (lf 131404458746023)) (lf 136354006221000) (lf 3227913) (lf 1130512367248523272))) (node (node (node (lf 4899282953) (lf 1062939682415673380) (lf 4899282953) (lf 4899282953)) (node (lf 516123) (lf 1107975676206120996) (lf 516123) (lf 516123)) (lf 16443547813) (lf 3342711)) (node (node (lf 47832447049751) (lf 138003205521488) (lf 47832447049751) (lf 47832447049751)) (node (lf 112713432342661) (lf 1071975465952673872) (lf 112713432342661) (lf 112713432342661)) (lf 16577896691) (lf 138550679928886)) (node (node (lf 1035923583082487942) (lf 8707745983091911983112) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5436448841) (lf 2039993) (lf 105564659515436)) (node (node (lf 16308936883) (lf 828753600833699860) (lf 16308936883) (lf 16308936883)) (lf 1728715) (lf 3309861) (lf 138001058463756)))) (node (node (node (node (lf 1409359877) (lf 85221681266702) (lf 1409359877) (lf 1409359877)) (node (lf 9002857885867424759956) (lf 7969732112650693017622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6376054815) (lf 3408193)) (node (node (lf 11610988683) (lf 108862053597232) (lf 11610988683) (lf 11610988683)) (node (lf 8389140541) (lf 12348686384) (lf 8389140541) (lf 8389140541)) (lf 16711983305) (lf 95668115193886)) (node (node (lf 153937533648904) (lf 7231763262812585050120) (lf 153937533648904) (lf 153937533648904)) (lf 48933703852103) (lf 2023543) (lf 2064508)) (node (node (lf 11745468587) (lf 101164465651724) (lf 11745468587) (lf 11745468587)) (lf 48934106488855) (lf 17114783983) (lf 9298059832039456702516))) (node (node (node (lf 13221798021) (lf 137998642053140) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669463) (lf 828753601907441700) (lf 135802102669463) (lf 135802102669463)) (lf 1843421) (lf 3359055)) (node (node (lf 11745353871) (lf 118759605100632) (lf 11745353871) (lf 11745353871)) (node (lf 4228309023) (lf 972885284000301124) (lf 4228309023) (lf 4228309023)) (lf 15772246187) (lf 139649252048936)) (node (node (lf 29140078370853) (lf 8781325793804024987656) (lf 29140078370853) (lf 29140078370853)) (lf 630859) (lf 136905775440055) (lf 139648580960286)) (node (node (lf 1062952877763674276) (lf 738668409583337486) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510288983) (lf 138555109933248) (lf 698134917183275016))) (node (node (node (lf 13355786375) (lf 1062934734277804054) (lf 13355786375) (lf 13355786375)) (node (lf 136902151184565) (lf 882795692287361060) (lf 136902151184565) (lf 136902151184565)) (lf 7315693605) (lf 3514795)) (node (node (lf 434197) (lf 108862053679174) (lf 434197) (lf 434197)) (node (lf 1441187619047702576) (lf 1071964470836330564) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449960495) (lf 117659421818926)) (node (node (lf 1368103) (lf 972852292208689160) (lf 1368103) (lf 1368103)) (lf 990904631520952460) (lf 206716307161176) (lf 112161460944936)) (node (node (lf 1071952929991475342) (lf 8781623034677966864398) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 761939) (lf 3244301) (lf 1062934733338279944))) (node (node (node (lf 11342520453) (lf 101166211096614) (lf 11342520453) (lf 11342520453)) (node (lf 1548467) (lf 91264834207782) (lf 1548467) (lf 1548467)) (lf 7449927719) (lf 3539321)) (node (node (lf 100615985488007) (lf 138004682096720) (lf 100615985488007) (lf 100615985488007)) (lf 1026932878649892996) (lf 16309182643) (lf 1572928)) (node (node (lf 26940786663461) (lf 972852292208951304) (lf 26940786663461) (lf 26940786663461)) (lf 1513262256791060552) (lf 1040507) (lf 9298077842039919706156)) (node (node (lf 1089971177462849682) (lf 882806691967041556) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1663131) (lf 3260711) (lf 137998105182220))))) (node (node (node (node (node (lf 90117) (lf 1098963530625744908) (lf 90117) (lf 90117)) (node (lf 101716973740197) (lf 882786896194338836) (lf 101716973740197) (lf 101716973740197)) (lf 761933) (lf 3211569)) (node (node (lf 9597722763) (lf 91269867634726) (lf 9597722763) (lf 9597722763)) (node (lf 1564843) (lf 972878685722574886) (lf 1564843) (lf 1564843)) (lf 2023655) (lf 3416479)) (node (node (lf 963857191810515078) (lf 1062968269717995608) (lf 963857191810515078) (lf 963857191810515078)) (lf 127008023060679) (lf 8121131061) (lf 136352864600136)) (node (node (lf 92919941079177) (lf 8707836055084459556872) (lf 92919941079177) (lf 92919941079177)) (lf 16309182611) (lf 2072701) (lf 7527082325669036064814))) (node (node (node (lf 4630618117) (lf 1071941932995690510) (lf 4630618117) (lf 4630618117)) (node (lf 65424633159703) (lf 101165136740374) (lf 65424633159703) (lf 65424633159703)) (lf 17114603743) (lf 3195205)) (node (node (lf 13758734477) (lf 129752774836272) (lf 13758734477) (lf 13758734477)) (node (lf 12953559213) (lf 972885277557686320) (lf 12953559213) (lf 12953559213)) (lf 136354878750888) (lf 136350046027806)) (node (node (lf 1302559) (lf 828743704423596040) (lf 1302559) (lf 1302559)) (lf 48933166948361) (lf 69826975260759) (lf 7379454321087469649950)) (node (node (lf 1053937981860438154) (lf 972854491232206860) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 135804653084887) (lf 17114800353) (lf 136352327729216))) (node (node (node (lf 2617319431) (lf 1130537656821645332) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651925158) (lf 882795691481890852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1594336947366314084) (lf 3424597)) (node (node (lf 1155209) (lf 138004682702958) (lf 1155209) (lf 1155209)) (node (lf 12953575607) (lf 118759604551760) (lf 12953575607) (lf 12953575607)) (lf 139104127639757) (lf 112161729380396)) (node (node (lf 99517413531813) (lf 738665111048454152) (lf 99517413531813) (lf 99517413531813)) (lf 1679437) (lf 140204310323415) (lf 94569274638376)) (node (node (lf 1433647) (lf 747675608838094862) (lf 1433647) (lf 1433647)) (lf 729161) (lf 3293443) (lf 747682759421771784))) (node (node (node (lf 13355901063) (lf 101166076878884) (lf 13355901063) (lf 13355901063)) (node (lf 1116998273120780456) (lf 8781541981979301953572) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 2007269) (lf 3244397)) (node (node (lf 12080816260) (lf 1071965573368102982) (lf 12080816260) (lf 12080816260)) (node (lf 12953559225) (lf 1062958370958999622) (lf 12953559225) (lf 12953559225)) (lf 139654017663206) (lf 112162266251316)) (node (node (lf 100617059377319) (lf 972878683709308936) (lf 100617059377319) (lf 100617059377319)) (lf 5436432455) (lf 16712130777) (lf 9371909852132142661672)) (node (node (lf 35737416622121) (lf 738671705970737172) (lf 35737416622121) (lf 35737416622121)) (lf 1810635) (lf 3359007) (lf 698139315498287116)))) (node (node (node (node (lf 1138821) (lf 1130493675953225742) (lf 1138821) (lf 1138821)) (node (lf 103916265447573) (lf 972858889278717972) (lf 103916265447573) (lf 103916265447573)) (lf 16980386013) (lf 3522869)) (node (node (lf 13624500363) (lf 1071947981182058534) (lf 13624500363) (lf 13624500363)) (node (lf 1466523) (lf 891803991053746214) (lf 1466523) (lf 1466523)) (lf 16040911047) (lf 3359103)) (node (node (lf 7896026205551422750854) (lf 1130534364192292972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 126457260597382) (lf 139104664576181) (lf 139651667968076)) (node (node (lf 11342766217) (lf 7305649320498383061004) (lf 11342766217) (lf 11342766217)) (lf 7852466197) (lf 16980484317) (lf 109962840309806))) (node (node (node (lf 11074084997) (lf 85222083657748) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957927) (lf 891795194960723990) (lf 101717107957927) (lf 101717107957927)) (lf 1843297) (lf 3162439)) (node (node (lf 25840603750411) (lf 135250333057072) (lf 25840603750411) (lf 25840603750411)) (node (lf 16980091053) (lf 118753162035248) (lf 16980091053) (lf 16980091053)) (lf 136354744303784) (lf 98967321215016)) (node (node (lf 10671546511) (lf 8781316786604770230280) (lf 10671546511) (lf 10671546511)) (lf 14564270279) (lf 113038991888536552793096246) (lf 8264961087021922041886)) (node (node (lf 59926672416781) (lf 6051207674188580175886) (lf 59926672416781) (lf 59926672416781)) (lf 9076798002144061571270) (lf 16980582593) (lf 117661435084876))) (node (node (node (lf 4764852231) (lf 101165472858134) (lf 4764852231) (lf 4764852231)) (node (lf 9076653868811560468630) (lf 1098968476816900132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925351) (lf 3391835)) (node (node (lf 10134659219) (lf 1130512371275055172) (lf 10134659219) (lf 10134659219)) (node (lf 12819292319) (lf 1062968271664152664) (lf 12819292319) (lf 12819292319)) (lf 139104127590573) (lf 138550008840236)) (node (node (lf 125906229502117) (lf 747672310303211528) (lf 125906229502117) (lf 125906229502117)) (lf 59928551661581) (lf 9372063017957968363734) (lf 7895990182247599030312)) (node (node (lf 61026049777679) (lf 7305793436785970806798) (lf 61026049777679) (lf 61026049777679)) (lf 123709622509769) (lf 3383707) (lf 882790748243132424))) (node (node (node (lf 2751537159) (lf 90170356006948) (lf 2751537159) (lf 2751537159)) (node (lf 499739) (lf 1062939679261327396) (lf 499739) (lf 499739)) (lf 15906676933) (lf 3252619)) (node (node (lf 5838725143) (lf 1107994370387132486) (lf 5838725143) (lf 5838725143)) (node (lf 5167980613) (lf 8707836089169320017990) (lf 5167980613) (lf 5167980613)) (lf 139654017630382) (lf 139650057355316)) (node (node (lf 100617059360903) (lf 7305793433487435923464) (lf 100617059360903) (lf 100617059360903)) (lf 7449665551) (lf 16712114361) (lf 7527055302971760164908)) (node (node (lf 3691421747) (lf 738671708118220820) (lf 3691421747) (lf 3691421747)) (lf 1827019) (lf 3178789) (lf 747682759690207244)))) (node (node (node (node (lf 80273610948740) (lf 882790748645785614) (lf 80273610948740) (lf 80273610948740)) (node (lf 134702322458773) (lf 738672805482364950) (lf 134702322458773) (lf 134702322458773)) (lf 8523620447) (lf 3391803)) (node (node (lf 1207006482449645572) (lf 12349300784) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9224227824150015983770) (lf 1098969576328790054) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16711999689) (lf 3539327)) (node (node (lf 5972860937) (lf 1099009161364930670) (lf 5972860937) (lf 5972860937)) (lf 44535120453701) (lf 1135043461982863588) (lf 1835104)) (node (node (lf 12416524425) (lf 76971183046668) (lf 12416524425) (lf 12416524425)) (lf 12544308438262711205908) (lf 14093884496544902529118) (lf 117659421818926))) (node (node (node (lf 13221601413) (lf 891797948303196180) (lf 13221601413) (lf 13221601413)) (node (lf 135802505339063) (lf 1071939182068891670) (lf 135802505339063) (lf 135802505339063)) (lf 1585320401457315920) (lf 3293511)) (node (node (lf 11745222795) (lf 138001998348358) (lf 11745222795) (lf 11745222795)) (node (lf 4362592287) (lf 135247849717808) (lf 4362592287) (lf 4362592287)) (lf 15906726091) (lf 1376296)) (node (node (lf 1843393) (lf 7305586267904576503816) (lf 1843393) (lf 1843393)) (lf 13490495625) (lf 136905775538391) (lf 9371909846634584522782)) (node (node (lf 130304812884133) (lf 828752500919402510) (lf 130304812884133) (lf 130304812884133)) (lf 9076798002144061472918) (lf 1144052860462039232) (lf 9372062994310682837068))) (node (node (node (lf 9597689991) (lf 85222218137622) (lf 9597689991) (lf 9597689991)) (node (lf 106115288719529) (lf 1062950678135930916) (lf 106115288719529) (lf 106115288719529)) (lf 1876069) (lf 3408225)) (node (node (lf 14161207443) (lf 1062957274601717828) (lf 14161207443) (lf 14161207443)) (node (lf 17114325151) (lf 8707755023276515573828) (lf 17114325151) (lf 17114325151)) (lf 1135037413930598572) (lf 105564793733166)) (node (node (lf 1026915284316102788) (lf 882780298319101960) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 121509793800333) (lf 9372063017957162926262) (lf 7527172394363048755240)) (node (node (lf 131403384938639) (lf 7969885230639977381902) (lf 131403384938639) (lf 131403384938639)) (lf 1117015867454570696) (lf 3293449) (lf 85221278613512))) (node (node (node (lf 9740205152082650513412) (lf 1071946881670430756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1007679) (lf 8707836070477622345764) (lf 1007679) (lf 1007679)) (lf 15369543845) (lf 3408249)) (node (node (lf 100615985488019) (lf 129752774836304) (lf 100615985488019) (lf 100615985488019)) (node (lf 125907571875973) (lf 1098997064119550032) (lf 125907571875973) (lf 125907571875973)) (lf 16443662547) (lf 139650191573046)) (node (node (lf 1035927981128999046) (lf 891787498379329544) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 6510223437) (lf 16711884985) (lf 7527172396562072010796)) (node (node (lf 12282388627) (lf 747678907372978196) (lf 12282388627) (lf 12282388627)) (lf 2056403) (lf 3162407) (lf 882790748511567884)))) (node (node (node (node (lf 2483101701) (lf 137998239399950) (lf 2483101701) (lf 2483101701)) (node (lf 9002839869819446395028) (lf 7305658333195195957270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1040479) (lf 3440961)) (node (node (lf 13758472331) (lf 138001997414448) (lf 13758472331) (lf 13758472331)) (node (lf 4094074925) (lf 129754720993328) (lf 4094074925) (lf 4094074925)) (lf 16711983273) (lf 105563719991326)) (node (node (lf 253979) (lf 7305550239107557474312) (lf 253979) (lf 253979)) (lf 44535120453641) (lf 66528440377431) (lf 2080894)) (node (node (lf 11611234443) (lf 1062950676525318156) (lf 11611234443) (lf 11611234443)) (lf 65426915254295) (lf 9408965512754617893054) (lf 9372080995515052818484))) (node (node (node (lf 7231862348606289805445) (lf 1130522263658627092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617327796375) (lf 7305658340891777351716) (lf 100617327796375) (lf 100617327796375)) (lf 1843417) (lf 3178833)) (node (node (lf 783713206178758790) (lf 138003206307928) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8523341879) (lf 1062957276547874884) (lf 8523341879) (lf 8523341879)) (lf 9224444023324234301610) (lf 95669054717996)) (node (node (lf 10773132750418941878276) (lf 738665108900970504) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 15772262603) (lf 136905775308983) (lf 6420241649148895789096)) (node (node (lf 1062944631225090188) (lf 7969732108252646506510) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 729175) (lf 3162371) (lf 698136016694919176))) (node (node (node (lf 10134610055) (lf 1071941933532561430) (lf 10134610055) (lf 10134610055)) (node (lf 136901614280873) (lf 7969876235535350530084) (lf 136901614280873) (lf 136901614280873)) (lf 7852564549) (lf 3539297)) (node (node (lf 98966046916740) (lf 138001997496390) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926223028284) (lf 1107993268392165444) (lf 175926223028284) (lf 175926223028284)) (lf 8523735087) (lf 1425454)) (node (node (lf 10846928735012546469894) (lf 1071931485487235080) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1062962225558880396) (lf 206716307144792) (lf 9150503887250951602216)) (node (node (lf 1071961176664260750) (lf 675621311187435540) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 778323) (lf 3162383) (lf 1071941932593037320))) (node (node (node (lf 13490004101) (lf 138001058676774) (lf 13490004101) (lf 13490004101)) (node (lf 1548459) (lf 972868784883105830) (lf 1548459) (lf 1548459)) (lf 7986798663) (lf 3187075)) (node (node (lf 118208171532423) (lf 134150821412944) (lf 118208171532423) (lf 118208171532423)) (lf 125357748953220) (lf 9224480056519836713138) (lf 138551351017536)) (node (node (lf 22542605918217) (lf 1062924286098538504) (lf 22542605918217) (lf 22542605918217)) (lf 1728595) (lf 2072827) (lf 9371864818334892130348)) (node (node (lf 1482805) (lf 101165002522644) (lf 1482805) (lf 1482805)) (lf 9224371956932425629850) (lf 3309863) (lf 972862741059141644))))) (node (node (node (node (node (lf 90119) (lf 1130537656284774412) (lf 90119) (lf 90119)) (node (lf 99517816152213) (lf 7969876226739257507860) (lf 99517816152213) (lf 99517816152213)) (lf 1024093) (lf 3244337)) (node (node (lf 13624254603) (lf 137999850012710) (lf 13624254603) (lf 13624254603)) (node (lf 1564827) (lf 1071957877524906022) (lf 1564827) (lf 1564827)) (lf 1892551) (lf 3441021)) (node (node (lf 963870386419851410) (lf 1130533263338471512) (lf 963870386419851410) (lf 963870386419851410)) (lf 118210990497927) (lf 8389566517) (lf 139651399532616)) (node (node (lf 11342766245) (lf 8781623031379431981064) (lf 11342766245) (lf 11342766245)) (lf 133055269986450) (lf 14020088513050675216444) (lf 7527091332868290822190))) (node (node (node (lf 4630814725) (lf 1130534357884059662) (lf 4630814725) (lf 4630814725)) (node (lf 11437260579116744491030) (lf 972878684648833046) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 17114587351) (lf 3227973)) (node (node (lf 112711552835717) (lf 130852286480432) (lf 112711552835717) (lf 112711552835717)) (node (lf 16980123837) (lf 108857020432432) (lf 16980123837) (lf 16980123837)) (lf 126459139653800) (lf 138549069316126)) (node (node (lf 10551960965571011592206) (lf 7231790284410349322248) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 48933703852041) (lf 65428660084791) (lf 7527046288075924013086)) (node (node (lf 1417261) (lf 1062926485121794060) (lf 1417261) (lf 1417261)) (lf 135804250415303) (lf 17114800321) (lf 138551351017536))) (node (node (node (lf 4764803079) (lf 738675561106538518) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925142) (lf 891802890870849572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892581) (lf 3359063)) (node (node (lf 9530605704) (lf 134152767889524) (lf 9530605704) (lf 9530605704)) (node (lf 12953575599) (lf 129754720993360) (lf 12953575599) (lf 12953575599)) (lf 139104127639725) (lf 117659287601196)) (node (node (lf 95119098552453) (lf 7969732104954111623176) (lf 95119098552453) (lf 95119098552453)) (lf 59928820162629) (lf 140204310323383) (lf 6715398561528040243240)) (node (node (lf 26941189316623) (lf 8781397854696597929998) (lf 26941189316623) (lf 26941189316623)) (lf 991321) (lf 3326211) (lf 85221278351368))) (node (node (node (lf 13356032135) (lf 882795697320525860) (lf 13356032135) (lf 13356032135)) (node (lf 1116998273120764072) (lf 9002902910864219226148) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1876165) (lf 3285391)) (node (node (lf 1237015) (lf 1130534361642156102) (lf 1237015) (lf 1237015)) (node (lf 12953559225) (lf 1071965570347958342) (lf 12953559225) (lf 12953559225)) (lf 1144045712696983726) (lf 117659824472116)) (node (node (lf 96218610196615) (lf 1062950676256882696) (lf 96218610196615) (lf 96218610196615)) (lf 7449747527) (lf 16712130745) (lf 136350717116456)) (node (node (lf 35737416605737) (lf 828752501322055700) (lf 35737416605737) (lf 35737416605737)) (lf 2056413) (lf 3408159) (lf 1130484879725854732)))) (node (node (node (node (lf 1204357) (lf 747682759824424974) (lf 1204357) (lf 1204357)) (node (lf 101716973625493) (lf 1062930883168305172) (lf 101716973625493) (lf 101716973625493)) (lf 16980353229) (lf 3359031)) (node (node (lf 7453250302387237781643) (lf 1130534359494672422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056371) (lf 7969885243834116915238) (lf 2056371) (lf 2056371)) (lf 16040911015) (lf 3383707)) (node (node (lf 1543675913) (lf 1099008061853302892) (lf 1543675913) (lf 1543675913)) (lf 1035945575462789254) (lf 139104933028021) (lf 1753174)) (node (node (lf 101716168319113) (lf 738667310071709708) (lf 101716168319113) (lf 101716168319113)) (lf 7852302357) (lf 16980484285) (lf 112161863598126))) (node (node (node (lf 13221568645) (lf 101165472841748) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669491) (lf 7969885235038023893014) (lf 135802102669491) (lf 135802102669491)) (lf 12986944728738600517712) (lf 3211591)) (node (node (lf 3154370575) (lf 107764488822852) (lf 3154370575) (lf 3154370575)) (node (lf 1135012671898681516) (lf 129749620490288) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1925227) (lf 109962437656616)) (node (node (lf 8191210140077751713934) (lf 6124994647185017716744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 13490512009) (lf 113039213253971785714155574) (lf 100066161770526)) (node (node (lf 59926403915789) (lf 675618014800035854) (lf 59926403915789) (lf 59926403915789)) (lf 8191327264458147414166) (lf 16711950529) (lf 136353133035596))) (node (node (node (lf 2617434119) (lf 882790749182656534) (lf 2617434119) (lf 2617434119)) (node (lf 106115288719541) (lf 891813892295540772) (lf 106115288719541) (lf 106115288719541)) (lf 1990887) (lf 3539291)) (node (node (lf 12013707411) (lf 107762542051396) (lf 12013707411) (lf 12013707411)) (node (lf 17114325175) (lf 1099008063799459948) (lf 17114325175) (lf 17114325175)) (lf 130307497500845) (lf 139649520484396)) (node (node (lf 125905692565637) (lf 7969741112153366380552) (lf 125905692565637) (lf 125905692565637)) (lf 100344237589254090412032012) (lf 9372063017957968363702) (lf 9371729708147047514152)) (node (node (lf 91277957943850287122169870) (lf 882783597659455502) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 123159866687688) (lf 3178761) (lf 1130511267736879112))) (node (node (node (lf 4899020807) (lf 137999715794980) (lf 4899020807) (lf 4899020807)) (node (lf 1007677) (lf 1071946878650286116) (lf 1007677) (lf 1007677)) (lf 15906676901) (lf 3277175)) (node (node (lf 5838921751) (lf 1130538759688732742) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512800755716) (lf 8781623065464292442182) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1990771) (lf 117659958689846)) (node (node (lf 127005875364007) (lf 882780299124572168) (lf 127005875364007) (lf 127005875364007)) (lf 12322920488879407054918) (lf 136905641107641) (lf 100067101294636)) (node (node (lf 12282405043) (lf 7969732111551181389844) (lf 12282405043) (lf 12282405043)) (lf 2056415) (lf 3195173) (lf 85221546786828)))) (node (node (node (node (lf 1089541) (lf 891797947900542990) (lf 1089541) (lf 1089541)) (node (lf 6936804533563976614036) (lf 7305649325995941199894) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510338079) (lf 3350935)) (node (node (lf 9887797121270128132100) (lf 16845832240) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362575925) (lf 1107976775717748774) (lf 4362575925) (lf 4362575925)) (lf 16711999657) (lf 92369580261406)) (node (node (lf 1261056275651919880) (lf 1130538762373087342) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 48933166964805) (lf 9298276040563618513076) (lf 139653010145376)) (node (node (lf 828755251310133384) (lf 972854491231944716) (lf 828755251310133384) (lf 828755251310133384)) (lf 1761367) (lf 14093884496544902398014) (lf 136351119769646))) (node (node (node (lf 11074183301) (lf 1130512368053829652) (lf 11074183301) (lf 11074183301)) (node (lf 101717107859607) (lf 1098960780235767830) (lf 101717107859607) (lf 101717107859607)) (lf 1585320401323098192) (lf 3342663)) (node (node (lf 10671480967) (lf 12349300816) (lf 10671480967) (lf 10671480967)) (node (lf 8523358271) (lf 1062968266563715120) (lf 8523358271) (lf 8523358271)) (lf 15906726059) (lf 136350717116456)) (node (node (lf 15033958558) (lf 675614716265152520) (lf 15033958558) (lf 15033958558)) (lf 14564270217) (lf 136905775538359) (lf 136350046027806)) (node (node (lf 130303739076749) (lf 7231862345302922264590) (lf 130303739076749) (lf 130303739076749)) (lf 9076798001593970114710) (lf 139654889996480) (lf 136353804124246))) (node (node (node (lf 10134560903) (lf 82471627128854) (lf 10134560903) (lf 10134560903)) (node (lf 136902151184567) (lf 1071957877390688292) (lf 136902151184567) (lf 136902151184567)) (lf 7852630117) (lf 3440993)) (node (node (lf 7748434236364146507923) (lf 1071964473856475204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9371810785588483047582) (lf 972885277557784644) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1067481769849749676) (lf 109962840309806)) (node (node (lf 1026919682362613892) (lf 891787497708060680) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 130305886822541) (lf 9372058511608756486326) (lf 7896107275837910876200)) (node (node (lf 855780147877691534) (lf 972855590743834638) (lf 855780147877691534) (lf 855780147877691534)) (lf 136354476007624) (lf 3326217) (lf 137997836746760))) (node (node (node (lf 11342520455) (lf 1107975678689460260) (lf 11342520455) (lf 11342520455)) (node (lf 94905178124558540946620442) (lf 9002983975657512042532) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1892455) (lf 3424633)) (node (node (lf 118208171532435) (lf 138004547862608) (lf 118208171532435) (lf 118208171532435)) (node (lf 125358017413317) (lf 1108004263508508752) (lf 125358017413317) (lf 125358017413317)) (lf 16577880275) (lf 112163071557696)) (node (node (lf 1035927981531652230) (lf 7969885227341442498568) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6510223433) (lf 16711884985) (lf 112161729380396)) (node (node (lf 16308953267) (lf 81369229557780) (lf 16308953267) (lf 16308953267)) (lf 1728667) (lf 3211559) (lf 891797947766325260)))) (node (node (node (node (lf 4630585349) (lf 972862741193359374) (lf 4630585349) (lf 4630585349)) (node (lf 9002857884217955877012) (lf 747680006884605974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 778271) (lf 3506497)) (node (node (lf 112711552835723) (lf 10402529328) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107765) (lf 130854232637488) (lf 8389107765) (lf 8389107765)) (lf 15369576617) (lf 112160789856286)) (node (node (lf 1302683) (lf 639585919246123016) (lf 1302683) (lf 1302683)) (lf 48933166964745) (lf 69827109511255) (lf 139654620758136)) (node (node (lf 15772000427) (lf 7969876222341210996748) (lf 15772000427) (lf 15772000427)) (lf 65426780905495) (lf 17114833145) (lf 112162400469046))) (node (node (node (lf 1105927) (lf 1062934734143586324) (lf 1105927) (lf 1105927)) (node (lf 105015642742935) (lf 747687703466000420) (lf 105015642742935) (lf 105015642742935)) (lf 843877) (lf 3211601)) (node (node (lf 9597722761) (lf 129754721378412) (lf 9597722761) (lf 9597722761)) (node (lf 4228243487) (lf 1098986073566904388) (lf 4228243487) (lf 4228243487)) (lf 1941613) (lf 98967589650476)) (node (node (lf 10773348927599370633253) (lf 828752500516749320) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 13758980235) (lf 140204310421719) (lf 7379472340983537303592)) (node (node (lf 1062952877763674252) (lf 8781388847497343172622) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 6510288983) (lf 3187075) (lf 698139315229851656))) (node (node (node (lf 11208351879) (lf 1107970730551590934) (lf 11208351879) (lf 11208351879)) (node (lf 864792845495992488) (lf 891802891542118436) (lf 864792845495992488) (lf 864792845495992488)) (lf 7852564517) (lf 3162467)) (node (node (lf 10000416900) (lf 972886381565771846) (lf 10000416900) (lf 10000416900)) (node (lf 1441187619047702576) (lf 8707836088069808390212) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 13503584176538450182190) (lf 136351119769646)) (node (node (lf 10847144907794660253702) (lf 882806691161735176) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1062970472097464460) (lf 16712130805) (lf 9298077839840896450600)) (node (node (lf 1071961176664227982) (lf 828744804740546580) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 104576584825608356753915930) (lf 3211535) (lf 1130534357481406472))) (node (node (node (lf 13490266249) (lf 882796796832153638) (lf 13490266249) (lf 13490266249)) (node (lf 1548443) (lf 1071947978161651750) (lf 1548443) (lf 1548443)) (lf 7986798631) (lf 3219847)) (node (node (lf 118209782210711) (lf 138005084799056) (lf 118209782210711) (lf 118209782210711)) (lf 125358017388676) (lf 2007157) (lf 139650862661696)) (node (node (lf 26940786663433) (lf 1071931485487497224) (lf 26940786663433) (lf 26940786663433)) (lf 712787) (lf 2089211) (lf 117659287601196)) (node (node (lf 64324987297813) (lf 972878684514615316) (lf 64324987297813) (lf 64324987297813)) (lf 794717) (lf 3326247) (lf 1062934733606715404))))) (node (node (node (node (node (lf 1161938600137375748) (lf 698140415144149006) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 134702322573477) (lf 8707745989688981749780) (lf 134702322573477) (lf 134702322573477)) (lf 8389369933) (lf 3309873)) (node (node (lf 11476787339) (lf 972868789379727398) (lf 11476787339) (lf 11476787339)) (node (lf 2056383) (lf 882796791798988838) (lf 2056383) (lf 2056383)) (lf 1892519) (lf 3506557)) (node (node (lf 963870385950048390) (lf 1071975468972752984) (lf 963870385950048390) (lf 963870385950048390)) (lf 126458200129735) (lf 139104933028083) (lf 1671244)) (node (node (lf 101716168335497) (lf 6051171644292049518604) (lf 101716168335497) (lf 101716168335497)) (lf 7852466245) (lf 14020088513050138345532) (lf 7896026214343152943150))) (node (node (node (lf 9463472261) (lf 738675560972320788) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503578662) (lf 882787995705966614) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14967038111) (lf 3293509)) (node (node (lf 918828891447050372) (lf 138004682096688) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12685058221) (lf 972886377069330480) (lf 12685058221) (lf 12685058221)) (lf 1117019166727536808) (lf 139648580960286)) (node (node (lf 10551960982613777399830) (lf 7305577260705321746440) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 119310502125765) (lf 69826975031351) (lf 94568603549726)) (node (node (lf 26941055082509) (lf 8707836057283482812428) (lf 26941055082509) (lf 26941055082509)) (lf 119311441649815) (lf 17114603713) (lf 139650862661696))) (node (node (node (lf 1543626759) (lf 747682760361295894) (lf 1543626759) (lf 1543626759)) (node (lf 9076626847213796245654) (lf 90165322580004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1925349) (lf 3424599)) (node (node (lf 1204243) (lf 138005219573878) (lf 1204243) (lf 1204243)) (node (lf 17114341567) (lf 130854232637520) (lf 17114341567) (lf 17114341567)) (lf 130307900154029) (lf 1409068)) (node (node (lf 99517145063557) (lf 828753600028393480) (lf 99517145063557) (lf 99517145063557)) (lf 44535388872717) (lf 140204310192311) (lf 7379481348182792060968)) (node (node (lf 61026184060967) (lf 78070694674446) (lf 61026184060967) (lf 61026184060967)) (lf 8120967257) (lf 3449251) (lf 101165472743432))) (node (node (node (lf 7305658333200028598407) (lf 891802896575283236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516157) (lf 9076689887159191650340) (lf 516157) (lf 516157)) (lf 1876133) (lf 3342703)) (node (node (lf 2080563219) (lf 1098987171132375110) (lf 2080563219) (lf 2080563219)) (node (lf 1581241) (lf 1098987168514834502) (lf 1581241) (lf 1581241)) (lf 131407344877742) (lf 1474612)) (node (node (lf 127005338443943) (lf 1071957875511640072) (lf 127005338443943) (lf 127005338443943)) (lf 5436399631) (lf 2040053) (lf 138549740404776)) (node (node (lf 1369121227842879528) (lf 7231862348601457147924) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1810587) (lf 3440927) (lf 698140415009931276)))) (node (node (node (node (lf 1204359) (lf 85221681004558) (lf 1204359) (lf 1204359)) (node (lf 134702591025317) (lf 1107966880113098772) (lf 134702591025317) (lf 134702591025317)) (lf 6510338135) (lf 3408183)) (node (node (lf 1155085) (lf 1098969578946330662) (lf 1155085) (lf 1155085)) (node (lf 1400987) (lf 972868784883367974) (lf 1400987) (lf 1400987)) (lf 16577781927) (lf 3441023)) (node (node (lf 5972877333) (lf 1130537662727225452) (lf 5972877333) (lf 5972877333)) (lf 126458200121478) (lf 136905641205941) (lf 136353804124246)) (node (node (lf 12416524453) (lf 7969732107153134878732) (lf 12416524453) (lf 12416524453)) (lf 12544308438262711205956) (lf 9335178535360133824700) (lf 9150503890549486485550))) (node (node (node (lf 10000375941) (lf 138001058529300) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091751) (lf 972859988790345750) (lf 105015777091751) (lf 105015777091751)) (lf 1585320401457348696) (lf 3227975)) (node (node (lf 9961448981879698046982) (lf 138001864130628) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362592311) (lf 130849266335792) (lf 4362592311) (lf 4362592311)) (lf 7449976939) (lf 112161460944936)) (node (node (lf 1581215) (lf 675614714117668872) (lf 1581215) (lf 1581215)) (lf 14564270277) (lf 113039213249465437307715638) (lf 112160789856286)) (node (node (lf 95119232770189) (lf 6125057700878335901710) (lf 95119232770189) (lf 95119232770189)) (lf 9076798002144061571222) (lf 139654890193120) (lf 138552156323916))) (node (node (node (lf 4764917767) (lf 891797948437413910) (lf 4764917767) (lf 4764917767)) (node (lf 101717107974313) (lf 101166076264484) (lf 101717107974313) (lf 101717107974313)) (lf 1990891) (lf 3318163)) (node (node (lf 14161191059) (lf 138001863278660) (lf 14161191059) (lf 14161191059)) (node (lf 12819226783) (lf 891820483728162884) (lf 12819226783) (lf 12819226783)) (lf 139104127393965) (lf 98967723868206)) (node (node (lf 125906229436549) (lf 8781397851398063046664) (lf 125906229436549) (lf 125906229436549)) (lf 112713566560397) (lf 9372063017957968232630) (lf 7896026211044618059816)) (node (node (lf 131403384971431) (lf 7969876223440722624526) (lf 131403384971431) (lf 131403384971431)) (lf 136354476007638) (lf 3211529) (lf 891797947497889800))) (node (node (node (lf 4899020805) (lf 972867689868099620) (lf 4899020805) (lf 4899020805)) (node (lf 516147) (lf 1098968476817162276) (lf 516147) (lf 516147)) (lf 16443547845) (lf 3309943)) (node (node (lf 30238650327059) (lf 118757658394704) (lf 30238650327059) (lf 30238650327059)) (node (lf 125907840344261) (lf 1062968266563715152) (lf 125907840344261) (lf 125907840344261)) (lf 7986913395) (lf 1490998)) (node (node (lf 1035927981531660455) (lf 7969876220142187741192) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 12322920488879407054862) (lf 2040025) (lf 7527136367765052981292)) (node (node (lf 12148170899) (lf 9002749779680795328532) (lf 12148170899) (lf 12148170899)) (lf 1826971) (lf 3227941) (lf 101165472776204)))) (node (node (node (node (lf 872488965) (lf 1130512367651176462) (lf 872488965) (lf 872488965)) (node (lf 9002857885867424759972) (lf 738672807629848598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8523604055) (lf 3375425)) (node (node (lf 1207006484530044932) (lf 107762541953072) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 4362575917) (lf 108863999754288) (lf 4362575917) (lf 4362575917)) (lf 15503794345) (lf 94568603549726)) (node (node (lf 153937533648916) (lf 630578719991365640) (lf 153937533648916) (lf 153937533648916)) (lf 40136939708425) (lf 1117027414004498612) (lf 2031736)) (node (node (lf 3154485291) (lf 882806691430170636) (lf 3154485291) (lf 3154485291)) (lf 65426915254343) (lf 14093884496544365527102) (lf 7379517383576880857140))) (node (node (node (lf 13221666949) (lf 85222083919892) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669479) (lf 1107967979624726550) (lf 135802102669479) (lf 135802102669479)) (lf 1843423) (lf 3391821)) (node (node (lf 11745222791) (lf 16845832272) (lf 11745222791) (lf 11745222791)) (node (lf 4228309039) (lf 107764488208452) (lf 4228309039) (lf 4228309039)) (lf 16040943819) (lf 138549740404776)) (node (node (lf 1351717) (lf 7969669054559328321544) (lf 1351717) (lf 1351717)) (lf 972888033719779464) (lf 140204444672183) (lf 138549069316126)) (node (node (lf 846771849111306380) (lf 7305649321597894688782) (lf 846771849111306380) (lf 846771849111306380)) (lf 1777753) (lf 139654621561024) (lf 139652339056726))) (node (node (node (lf 11208302727) (lf 972859991139221526) (lf 11208302727) (lf 11208302727)) (node (lf 136901614297257) (lf 7305793448880598712356) (lf 136901614297257) (lf 136901614297257)) (lf 7315693637) (lf 3490145)) (node (node (lf 1220629) (lf 1130534361507938372) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 1062957271447371844) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 112161863598126)) (node (node (lf 1026919682631049348) (lf 74772159791112) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1062970472097464516) (lf 2039929) (lf 109962437656616)) (node (node (lf 1071961176664260774) (lf 1071934784022380558) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 778333) (lf 3195149) (lf 972862740790706184))) (node (node (node (lf 13490004103) (lf 91269867372582) (lf 13490004103) (lf 13490004103)) (node (lf 1564861) (lf 101166210220070) (lf 1564861) (lf 1564861)) (lf 7449927751) (lf 3449251)) (node (node (lf 118209782145171) (lf 130852286480464) (lf 118209782145171) (lf 118209782145171)) (lf 112163609419908) (lf 16577880243) (lf 117660629778496)) (node (node (lf 1384489) (lf 8707754990291166740488) (lf 1384489) (lf 1384489)) (lf 53331750395977) (lf 1024123) (lf 9150503889449974857772)) (node (node (lf 16308920467) (lf 972858889278455828) (lf 16308920467) (lf 16308920467)) (lf 2056395) (lf 3227943) (lf 85221547048972)))) (node (node (node (node (lf 1409392645) (lf 972855593092710414) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424645268) (lf 82468741185558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8523603999) (lf 3522881)) (node (node (lf 11610988677) (lf 16844980272) (lf 11610988677) (lf 11610988677)) (node (lf 8389107757) (lf 891820483057057840) (lf 8389107757) (lf 8389107757)) (lf 16711753897) (lf 117658348077086)) (node (node (lf 1269907) (lf 7969633025762309292040) (lf 1269907) (lf 1269907)) (lf 48933703852101) (lf 69827109511223) (lf 139654889193596)) (node (node (lf 11745452171) (lf 7969885229540465754124) (lf 11745452171) (lf 11745452171)) (lf 103366625961301253300994070) (lf 17114833121) (lf 8265105215404137693238))) (node (node (node (lf 1006706695) (lf 1130533258775068692) (lf 1006706695) (lf 1006706695)) (node (lf 135801968320663) (lf 7969741127546529169444) (lf 135801968320663) (lf 135801968320663)) (lf 876647) (lf 3244369)) (node (node (lf 1171597) (lf 138004548485228) (lf 1171597) (lf 1171597)) (node (lf 8523341871) (lf 108863999836230) (lf 8523341871) (lf 8523341871)) (lf 68726792233005) (lf 100067101294636)) (node (node (lf 10773348923201055662084) (lf 7231862342004387381256) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 15772246155) (lf 140204310421687) (lf 7527046293573482151976)) (node (node (lf 8707709974640019669132) (lf 9002749776382260445198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8120967257) (lf 3195139) (lf 698140414741495816))) (node (node (node (lf 13355835527) (lf 747687708499165220) (lf 13355835527) (lf 13355835527)) (node (lf 1116998273120780468) (lf 7969885242734605287460) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 6778560549) (lf 3195235)) (node (node (lf 12080816274) (lf 1062958374113345606) (lf 12080816274) (lf 12080816274)) (node (lf 175926223028272) (lf 8781623064364780814404) (lf 175926223028272) (lf 175926223028272)) (lf 140203773485231) (lf 138550143057966)) (node (node (lf 10847144912192706764806) (lf 891813890416492552) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 8707854107422429315212) (lf 136905775554745) (lf 117659019165736)) (node (node (lf 8781505959233624260750) (lf 675621313334919188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827037) (lf 3244303) (lf 1107970729612066824))) (node (node (node (lf 900812293645844612) (lf 891803996086911014) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2056381) (lf 891813892429758502) (lf 2056381) (lf 2056381)) (lf 6912794663) (lf 3375485)) (node (node (lf 118209782145159) (lf 135250333057104) (lf 118209782145159) (lf 118209782145159)) (lf 1630279) (lf 8389599349) (lf 112163608428616)) (node (node (lf 26940786647049) (lf 1098953083654373384) (lf 26940786647049) (lf 26940786647049)) (lf 16309215443) (lf 2056435) (lf 136350985551916)) (node (node (lf 11363716799950764785684) (lf 1062950677062189076) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 6510321741) (lf 3506479) (lf 1071941932861472780))))))
set_option maxRecDepth 524288 in
private def p20660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174c32785fb02ba070c2428a471777071c2768a6c8aa711845dd4529977a29a42428a4f0aa614a25dcca4f0312149611b8172895b2ee451e84ad0ade158431544ed8962139a256ca5d08fe011452784ad00322f344f58a690c562f040888a1717562cc426cc12f04c512b623f804500e6173c2ea85d30cfa1854327865f0c6a17ec1808bc702ba070c2768a710a4a110c25684d917a513b623f815d038613b25dcc48717c2293c2ba8b53177229a25f0c48709ba2f662308bbb149d13b62418bc3089e13b422184d909ce29b25ddc189094515462a8823f142d137653584dd177a29a45dd8a3d0086293c5ee85710b9e19f43118bd9167e0ca452c801d05da0e1c1c48553069629bc4f58a71131a0844111802f01c2285a5efc1c7148d2f760398015003a29641948bdb88ca0bea5ecc0430ba6193c2fd815f08fa29c459f832914b2154e1c383890aa629bc10889ea97af16642744bbb977a14b65348485177514a652c83290615110629684410a51154e1c38a6f08c6154a5eac47d0446057a5dec48506560c2a26eca6b14ba13745de4bcb806e2f2a5e3c47f02bd2efe2438b5289bb01145e680730baa185431a8bbf147a13745388ba5142e121c333cb53149d13760228bcd00e6175430a8667177e28f431a856309ba08dc52744dd890e05d40e18bc709ba11dc53685991629137618083950a9e16442cc8a6d095e13725dfc045179a01cc5df8a7108fe173c2ea85d30cfa1854327865f0c6a17ec180815f02ba14940e18443095a12bc5e9ca6d17a312042734bbf88fe01142b18bcf0ba62efc32782210bf6057a5e7c073179b005400e8a5908ca2f2e19782fa977f120c5df4bc9838a05725e3c551171a0e54536847706012f0e23f815f060208841ca8550977b29a45358a4f177229745348bbd147a18ac2b282391786098c089812f166227aa5e2c1c301752f0e11c8565090611fc0228bbf175601ca5dfc47f0b9e17542e9867d0c2a193c32f86350bf60c040ae839503862efc2a8462b94ba11fc534804514e22ed4319862b0c9e19ec2fd85cd02be01cc1118113002a285c5b489ea978308e45dc4bbf889e13b42738443095e29b25deca69090e2eee5278b531773044450b4bb7805e2da25dac47b072e0c025d9c4ef0a552ec6004800f01b92ebe30a8634975b193c2fd400387d60d5a000c061147a018c52e847f00b626e40018001038a2e740ae81230bfa185431a8301072a0e5c082823914e12eae00c89eb0196000c0bb8a4f031208e45238a3d0202048c0958b9d13712ea60e3815c8767134c227851287630ec41f483b2966f019459b4ba789e211bc2284ba588f60e7418042498c9e174a123c247050209225d1c4630ad2129a5d0c4630ad6129a5cfc0470102001a5cec1c502ba02bc2fb8b9b8cd6177a5ccc3a706192e5e006800902012e5600481028abf13c42af8550843f017c185421b843e09e410d4b2380ca2c8a084c3a5060d0416084800f02092e4e16482409723032c0814b8f804206b409f40e1819603822d9c57d0af616ca2a9c4f10a2d153e2a7844d0aa51a3e1628b2c8cef08a434786118cee18425c6c4890b3215325c5c19b00252e260288300970f07b41494b8584fa0a3c0db4b83806e03725c0c48d08a12dfe27585cc96ef0c6c5bb4b7d830e123402b81708bdb01cc2f6867d0b9d1816335860496f719ec3004b7796ea2ddc0394b7980e618ac5bbc67b0b99190e33b864286630cc401682fa96eb17cc315815f0a420c025b9c32f094119d624084a285b30ac416c45c78b8e19d25b8c67b0c552dbe1f383f906b12db60ea84e689e715fc2794b6b8bb217ba279c4f307f52da606580dc869b0ce41ff834c96cf046c15c80e9024d2d9608d82bd015a04a25b1c29f097e161a5b0c43105ba2d7e32b86590c39037e06f800d01c506360158471041e06340aa45c1800e17042df4b5d8862165c5adc68b0ca1178633b85e096b30b442cd4b5788ca0bd25aac467030a12925a9c235031205ca5a8c46309452d3e0f68242969b0044081459b8afa166a5a5c03900252d261948b3e968f06640db4823904a208c1fd4b4588e600e417c46278c9e189a5a1c67d0bd92d060fd825e967f1214185408d8242023259ec14500252cbe24381728bc72cbc2f14b3b89ae076a59cc4b109c52cde248830a966b123c0b94b3381a20402598c0cb02012cbe3468650965b06640ed4b2b89220c3a594c49102e92c9e31285d98cd6176231cc68d0c71198e33586628c1710241ac45c98b92182a592c67d0c452c8e24881729643000422b84c105da198c3358624963f1a0432946478b8e191a58ec6270c9e17c258dc2a3161d1406280829d0b092c6624484e2962f06640eb44ab89061282254c4a9088a12aa58ac44d089e138a589c445088e138a588c68b0cfd077e125828903bd2c3e0cc81bc961b15ec15584cf0b1d2c2e2e582da9613050c15381b68c131a0c3044b0780c60c2a582c1ed0c8b066415382928b971a0430c43a18b9619141d04b0388de0bea32ec5eb09d719ec2f944e989d2112c275461f8b92187a2dec5bd0cba110a580c0cb00251a06341868095ff185c57ec68d0bc52bee34885e98cb217a2345c68d0d150b8615381b885bf0b8413382de886b0cec1ab443386e61eb21ebc43507ae10ca57cc2af05bd2bde25d828f07f5) (ReplayFast.packedGroup 6 0x26360b9822b052521ae244886a847f08fc59a420b846e123c0b740e38416038a4a1c6530c831a0c320486b8b32152a338c3990601197e222862397620c2a2e9c235164516fe02f830e8a4b123c292452b896216642714261806e2da2084c64f0ba601ca073c0651655000607380010622121450b8a4f021215ac537856514e213bc435847d0aea29a42ab80e700020c44026839b044614ac33686650bf2057c0bb810f13d616fc4a1805904c116fe52785bf0213039c24280010622042452e8942821321ac31180e7090a00041888a17021221ac1118a3d14e114be2e981e70c9e181a221c06316e904260008a4716ba1184535846314de114c435804301ce1214188898d00be26e40e2815b0bea17f433e86150cbe19c40848a7108fa13bc22184af14da0c1c1ca852f0b222c4a084cb5d08ca29640008323021229a250bcb07142d2d76000831101ce12142504a3d97960426073848502120002435c0e7090a0004188886b1479297602c830a82130c44084498d81ce0004436c311167d21ae032830a8cc3104c5ae40e794ba039c01e886b0aae19844a1805500ae014c50b8a3d137211fc52785750aca15ac5348a7114de0e6411184ef0a5619b433285f902c20714523486b8cc2250c527800103260c44254466181ce002452e800106220c5c5ed8a588c5f19f433040e794ba000418880e7149e15d4317466f831601fa073ca5d00020c4452780e70c5f29a418e8315128629640c9802d00fd176e33d85da8be706ac22b834b1755039e000831101cd177e5bd81e68bbb004405d4261805201fa095c12b0205039e21d83d48003039c13080008b7f15d45e5426180be26e402c894300c6285c0328a3d007a2f2c523832b090a05f45e785d30c9e17ec2e2847d021229c2000c0e7007a2974527800100aa015c50b8a3d04c211fc2ab85750aca15ac5348a7114de0e645da84ef044619ba130c057147a014c4dc8a47038a00f402a8a1708fe064c2df8a6907320c04319864f0bf60584110822304c229c42418bbb14b2043c4f58211070e29ba2dfc057147a014c4dc8a47038a00f423f8193066a2f640b08553844203261738262801f032400f85be8003039c52e800f147a11fc4a18a4f0aa6291c02d89b9007a05f42e285f30cf617340398bcd000229a22e2c17d1791154e4a18a17022229a45e6800f14ba28f401e862300e611fc2ea85d30c2a193c31a85fb060203b45e344d989e2152a007c94300c2285c004800f021a03744f544ad88c212c426a4455889e139a073c4551286039c171c485065a0c2a073c55301cd08be29d83b081cf297422a8943149e064c0738a17177e28f41178335066629a452c80c3131a008c2e2422f81ce285c5df8a3d032601fc00a8027131a08bc2e28a68845f2efc51e819300fe064c23f805109b203041108a4713720714256816081cf064c02785df066a0ccc5348a59021e0e644f580c3131a008c0608a47137202041178a3d08fe16fc0e2830101ce1774317422f90da21ac243817302e208bc115838714de0dac1088a6d04ca073c17182928bbf064c03f8015005a00a40138a5913d6263406480c1148e26e42df8a3d090e2e841c68a6e8b8b11fc02880c1148e26e404081c50bbe098c0978101020a031c1ca800706022ebc2e245df88fe088411c816114e217f45d78bb48bbb19ac2ef80ae89b313645cb45bf88fe014404081c5173e17142e185bf0c2a193c33e86350bf61774180816101e202ba5ecc47f00a212b25e9c44709cd2f0e1f883eb07552dee5bd85f2978309ec0ea4bbb86662f7226ec03309b919be319866f0a552ee61058264975b08441324bab895e13025ccc21101bd2dd6242832b17312d4e1118ba5178e1c0e5d686328ccf1184019832909bb0d5417c44ad89ba17f222ac4ad0aa611545a9845502ee114c315c487094511562a984548aa301145da4455887a11542a8862b08aa15442428bd88c5728f40218bc08aa310f452e80450aa2121c2408483147a29b43158bcd00e6174c32785fb17be05722a8ca5d08aa1544333862b17b228f2333c04508aa2f340398667147a1c0c523466794e201145e680730baa185431a8ba50cce285a2a8ca5d08aa114c2a88a69177228f42518045087a291c381807302222eac50b4703887a174c32785fb02ba070c5dd4551808a114c5e680730baa174c30a864f0c6a17ec5dc8a3d178613c4537845b16e6296222aca6b08ae29645a48a6b08ae296421e8a5d008a11542438483147a29c43158bcd065e01cc2e6867b16ea1c0a22ac04514d6115c52c845514de10f45e98a6917c6175430a8635176a29c4278855097c701cc0888113002a293c50b89eb01c308440704551887a17542e986150c9e18d42fd830117860e541cc855114792f4e0228bcd065e01cc2ea84dd8c2a18d4180839507a112b6256855309ba14b42438b528cdf193c337452d88c205dc25144dd96a613745e9852c97c312141948bdd88ca129a5e9cbbd09bb29745358177149e13745a9ca3d0c4705f452344dd808a121c5a9817302e2285c11b822f14e22e94316867d0c4613745e5c11114d113765e6810d13d6137452c852988ca2f2a26ec86d10d60bb41a1834b131a00bc07180dd160a004405344ad89ba12b429485538ae2293a294c4850a5229c45278553147a010c23e8bc197ba)) (q (ReplayFast.packedGroup 6 0x2dce0c2815496cb05c44c6817296c7018411a8172842700d4238821302a92d76239803905f92d5630281e69653113c2238516964f005c01f8072962706042e9420d80720bea06dc20d01b52c0e01b8b028b8306142e04b0788f22ea253ac18f08ce299e106815494cb118c2b384a094c7018c59f4a578686293e22f82ec936f11e400b89b69433117c5aa44bb867612ea50ac1ed048927be31485d500e527b60198bda93d3017c59f49e5890a0ca45d049bb88f2010c4dbc1cb136b01cc4d9cb7f02b926ae24285750656129a4d4c5750945261e19482f890d712440b848698042069c09f480b88e205523dac02b00fd1a0e1538b0e8cfb028c1ad4671832200ac02b85c08cd3119c0a9463d80a211fc5d4460f87320c6418045f7890212822e0c48708ce05cc0b88155131a054a2c6c47302a9110614181bc87c711cc0a942e380b20b8a1b0c059167d0ade5a1814084eb065c15b82750c1e08a21adc35b07c60d820e8c59910d5038e0e9867c8127013c33840478126170400087b5136e11044d5804713761634341880b1012074408780e31351163604989b2808f0cd4023444181262d742e0409380020d9c2e0818b00ae030c2438173044205c40238333065a0c44000863d14ae262c04083470046261c0e78a450bee2984258872309c6155c2c8853714ce163450a8b65088219a42eb80928b1b11840c5805710d2219c243817102e60b2411d829313ca00a406580db0b1a263426940e38052038a4d7c1a108a1261e5958a628f6b170402b8b2a8c7b0cb419a8a5e8b831704023863d066a26ea31ec5c1135e0004023832d136e293c31e847f066626d418880c3130e0d1c1bc863b16e20eec180463d936615c41e387b48b8317041b380008b83011c2e0832d14751706023832d066a297c1e285c08bef115c04080230356025459382ec8b8300040238077065a0ccc52b833514be29140e280490622030c4c5808100460d1c2fb8a15149a27a41bc863d0c762c942e085db09d60bb4057843d01de05824f4c5710f6b0ef43da49e78ae21c8a2fbc5f713cb0e244f445f79722032c09185f7020d27062158134937f2c4c33a4723890219be23084a28cdb159c1d9464988c6120c2ae84a28c630b341494555962a15521e6c48b061d061e2048356808f0f3402380570c9226ac0c3807f005a00a44da89a9090e18c45d1838d137d061e0c389b28c93011c02b866d079a00040c5807f005219241b389e9021e2c1c52f4631890e062c318866f17421c8c4f6838d14e91c8e087838713dd19be4f2810f14a119261b38a148c63279c0878a5a808f011c1e6800116c61c8c4d589af136e1a0c240866f13662e844df8631137615d4254463188fe01341cc83010c62192425485570aca27041118bb28e4700041b38b6300021c8c52687558ae212a2391c36703262d8c526467b8eaa03ac391466f832626ca17bc02d05ed011e58380010cde011c4dd8b63063226da337c67b005a17e602b866e808f000433d802d079a2ca45b18a1903262dcc1b3846516ee011c52f8a3b038a2dd45338b65044605842fc864914c6120458184a714ca155c5d94b77890615942534b7588ea11f4253856514cd2ca60008b6316512dce524831914891366241855d09b12d961cc839b14cd18fe31f86248cf72d8c33d4a6386d20d9c5314b6380b20c2259ac42902592ca6526831914a1286650c831914292c3619e808c8f43219c43483fa83bf0b240ef46ad8512092a2e1c5c30bf50f360008055161a003400a802d004e2cd4081810704422ca41e6812f06ce261c4da89b1068e2d7452789af08fe1a0c24086ad13662e844df845b05da1884275816103c61e825aeca6b13652d561a382ec879b2c34006805502060c24014802d14ae27a409883cc96a7118425243cd87120f3452f45f7948a26dc4c58081044228ec5268049038a08e40578a67173611f42fb4b3580aa0c24586802d00022c1c33d45f78bee0582594c079161b0154000830900fe064c4d9836714990f4e09983d28e071c0c5824b07887615bc1e94af788d60be24dec49b0ac615a427d845090d72c54435468d89022ce2341c36706ca26f233ec48d02e119ee33d8a5f0626296a33dc31f0632295a336c491061919ae23e8b768ccb014c185465980922e7232bc58115ed171602185c48c9f01445a9464d8aee2d8a1a6c3730699192e2328b728253046c09441278236049a092c11b024916562bc85948b2715e42c945018aee14022c2c5770b09161e2bb85868b2f15e42cb46158cb2195a2eac6150ba9170e32785c28c67193c31945bb8d0616ea13ac68304e918de34186368c271a34309460d8d1a1832324c6650cd918fe335863e8baf19f42eb40078cf6001a1eec64d07b9184e32483dc8b77192c1ee42758c2609d2003c5bb000d170e2e180068767162423483b2960b01445e34551863a1542538c459171d29be20e8b6494db121c5aa40d5823e035227dc57f09f512ee2c084ba825b0474096458f8af6163a11fc061047d29ae0308bbe94d301945944a59881a2c32527c04b00a226ba2afc2890506090a0e0c2390abd06ee0dd827b0381291e245830a947b12c426844dd88d613724c6c2c9160907460c3805716fa12340e781d113190b961728bb8942f015c0c385248bfb18542fe49eb80522da24dcc33d06b9) (q (ReplayFast.packedGroup 6 0x21966128c368fcf114430d84fa8d5300e4354476b8be605dc14782850156075c0ed83e707de0fe41fa865705161dac3f388650f8e121c232852508a213ec4f287cf06ca1f4a432c7e70f7206ac13e828f037a0fe41f3835f18661f2a3f3c28f050a02ac3bdc0c103b51dae06087da8be70a3c05581c3183e09f40de877b002a1dac2f987b9005a00ac3f98c1d0fd2115c5bd45f38356079c301862f168617cc53887e7007200b43e047e78f9600ac432476b87f20f9c3ff87db035600b41af876b11a91dee14782850156075c0e18c1f002a1f9c60e877b08b22dee09f8b1396aa17ba3f3c28f050a02ac0eb81db183e09f40de83f9023e0f9c0908b4b06be00d4090811f1696070c00a811d0fce2c4c5bd8c3d0356079c301862f0be620c4086884d115a08d45cb4c3d8fe60c5c6204b7b8242047c5a580730b9e1744592860503ce06ac590c7f308ae30941764b138ffe23540d5834b0e7e060446047e78242047c5a58b7b00820114090811f1696047461e87e702022c4c11a88b0962701043f38b1318851f9e25787e716422132621c4af0fde22b4590c1ab06962c8261ec041008a238c42d8b1311812dee0228311188230f45bd88e298830c445bd87f4987b06ac0f386030c5e17cc4648b7b8922087a3bdcc1d0fd221cc0f386030c5e17cc43286a9806e209c08f811d021a218c4228235020102ae60f827d051e06f45bd8c1d01561aa43bd87c1187630f423c885e987b2dec354877b187609f414781bd183e02ac60e8c3d187f06244314c0f882a303a61ec121023a1cec0e480bb10111dee3548b7b0ef630ee0bb8c3918451dee3bd827d051e06f460f8b7b015612bc60e845914e217bc33184c1069218146188121023a02ec40c477b8d5209f414781bd183e2dec0558c1d002a1fa43dc845902fe04fc2f584eb0ef630ec3f58043160d30ee0c487ee985f1f8c08687e68ef709f414781bd02420474617873a8d5309f414781bd183e2dec0558c1d0d521fa43bd817702f230f23bdc459005a12bc00a8c3b027d1aa61f383f9183e00b41af827d051e06f45bd80ab095e3074354877b08b229c461dc5ef0cc630942604c318392079a3bdc02d10ca1dae1a580790e7d1aa601681770d5221941a5876b038e1dec42f46a982ee00b40bc86c3069630ea055cc1d07f20f9c3ff887301561aa43ed802d06be23541a5873f02f230c2354c0ab02fe1aa2392c34b0e7d02ae3ff801507f20f9c0bb8a710bde17641ae88f706920fe41f783e707ea048408e876b0e4a02540558c358176208a5bdc27d051e06f41fc811f07ce04845a5835f16f6235461a87fe986f06ac3614c319872222a5bdc3e707f2048408f8b4b06be307c015827d051e06f45bd8c37186130f661c87ea986f048408e81ab186e0d2c3b5877b017630b23bdc76b07de0a140b8848f0b36136c3bd4c3783561f2c61b8c3b90fa30e62438170986f071c0be873a96f700ac090811f169605dc61881ab186a1f2c61b887d08f3071c23c804303ce2dec0ae4c378242047c5a58181115930d60d58c3386961b0a618c121023a02ec3f083690fed30be0e480bb0fc130766178c1d0ff930be0d381ab10e130b661681c9038a222a616c3f907de0f9c1fa880d038e208a615c121023a02ea614c0bb101d26d6090811d0176070c4da4c2785660b6a612cc2506920d143f94c258fee0d2c4664c23984605e40bf87c29847217c0be87c0984305745e28820983f047c0908012983b06a43f4412581d6049230dc20f02a11846157822505b6184430d4c1b8b0212dc1fd4c1981ea03ec0094c17833e076a60ac50b0a2211425e3c413178e2d6c2174c13889a111428b4c11866e12141874bc785762f1a1f5c3f107d60eba607c12917e3178c217439386fa0eec1c941dd84f609dc0b28bf083b3077414181d8848f058c1234c0d8abe075a0abc46702ad1a16200850081ab0e0406a46438c861a12605c2c1083e165a2e4c5c90ab504e614d813904012cee2368152966308d40308b308bff02a459d41cd839a17a42ff4c0984f609dc13c816303ae16641214c0782a211c4236858e978f104c5e34679877e0e4a326c4070c9917262e486788c87190c1c94c0582d62e4a5f7c41717dd300e14e85050b09300604f809900252ffe0a1819497fb0fac1ae4bfb88d60bea5e5c41f17952fe61f8835c844f05641134bf780ba076a5fac68b0b2d2fce0b58bf1816e07525f7c51d0b292fb60a18be917d716240dc4be98286085a1b7c33906dd2f9e02e8012885b1a1c30a842c8aab028c0de4489891215525f2c2c10b2a2bec0944be389b6165a25cc6810a01022e0de808b09720d021c7c3db071d2f7e14481b897bb101427f858497b312fc38c4bcf858a076a5e6c5270b2908a6076822897970aec5e3c51f0b292efe1a083fa9437039428c82449267058c0ea492d88ce0542026ca1b009a0144027892c809b286c4a4804d1265286e0208043008a286a5ddc45f10d12ee62338bb38056054a5cfc463173d2c0602d8b00975f11fc0ae45dd8bda21a2085c05b0bba042a095c05b02552ea60768b04974301040394275853607ac13a4b9f8902159c2514b9d80be291a5cdc3470d5d042608485fa81c701740714455889a11525c7c03102a52d065a08140841b11cc1064b7d8bf60c440844a75806a29d25bac0310189) (ReplayFast.packedGroup 6 0xe1c2a888a90aba22aa01bc0370b8a053c0bb80ab0302228444b84610946159c1c388a88303060428b80c48b8b053c0bb80ab113a171419588990bba12041b288a48bbb11842b784a28b8b0604055814f02ee118406284a50a2f0a3c1428121023a120424384a783ae02ea0c0c0ab006e053c0bb818111420cd444b84610fda22745b78347094e226418986fe894f26ac44941818302225a0a7c14f114200dc44b87ed094e1f1444e85170646005408e803510c2286431485d500e60444021889310922cc443b4517822620aa253c037112e053c450818180520e24415414f806e225c3f6828f050a053c2408487090a229443b81d7113206043e28335113a2dbc1a3831300f21d4a0c0c0510242047418b89b71851053e01b8897002a02ac3f6828f04fa053c01480350f8a06dc4308181114a227419083651432226431484430baa2e8442442f591320d9444e418188c20fe41f384b102a30d6426a414f806e225c05584610fda053c2588181066a22745b7803b068e13540a286ae829f20ac452815100561f1444e8365029e22620a8c0370156118401d833505e500de0558461006e0cbc0a882f38ade12820c0c46105160fd425884a1137a12920a8c28f050a048408e8481090e121445281d711320dac614413b823e047408140ab983e02ac09d8897006e0cbc1fc83e706ba2d5a0a7c443021a212201bc02d0f8a00dc0a7882a827702ac3f688a3183e09f414781bd07f20f9c174845706960d7c17981ad10c200ac01a87c5105604ec0a7c113114104ee01a882b00561f1400a814f02760bb431084eb03020544238838d1151060601a882b00561f1408f811d02ee04344248893172e040c0c08221074e21dc582889882770c4418b813a829f00ac3e2803504fa0a2c0a3814f094e0c5c44c848513560bd410c44a78dfe00d4415802b0f8a047c08e810d1092224c5cb8103049a0f2c09a42f586220c8c5d188a085e70f9c1fc82e906be02ac3f688a3069609f414781bd0d8504ee59f88988157307c13e828f037a0fe41f380ab0ffa04ec1af88d305ea1f640158c1d05e601ec46f88f3068e0c4c3b942f38156307c17a87d905e601ec52342f38156307c17a87d9005621c409d88d30ffa129c00a82f2894f0a3c142817702f222242438171065a19940ed42f5815609f414781bd183e04ec46987fd002a0bd4438803511a60bd44388517094e0c4418b8b3f11bd145e233817702fa054444488bd090e1f9c0b944a791a60bd44388467107a145c2e684eb071a24342ee84a711be171444481850c3622f22e2c121023a11fc2e28c20894f119c24285f10ad20cac2538627831e22f22f8c83d11a60e2448145dd808a010c02088df11122164242818516c622f228bc113021a01cc4818859008a110c46f42f582fe2eec2f8824905ea237c022831700e50bd60bf82f3977617c4313886d143223ca09dc015007200b401b8c1d10e21f6441e817f02760bcc0898903002a043442c844311be0114039831b11e50bce0bf85cf168604fc22983f907ce0d7417a413b805a1f6401c887102fe00dc41e801505e617742e785cd16862dc409f813b08ba07ec45e890d06520cbc46f856b1206154428b84f112211776188807302260114481832711bd07f60408094815709f414781bd183e02ac0fe85dd07f20f9c3bb835d0fa606ac432c3490d851dde2ee83f907ce00b41af802d10c917763dc802d005212042ee8777066a2e8c0c987ee8eef1f8c3bb87f28bbb1f8c3f9838d100507f605581fd10d21fd42458c1f023e04842ee8b4b006a1fcc3f1830b06561dde1c487fa8bbb07f40348c1f002a30743f4845902fe17743bb486983fa02ac60f848110d223ec18d87f691f7005402280730b9e2c945a188fb0fd211643bb48fb802a047c0908b4b164121a613e828f037a05dc0be817f0fd61fa43f7817308ce05443f3c25109451dde60e813f0fd11af60228121023a02ec0e987eb0d5305f432bc47f136917762f7860503ce070c61580c483fb06ac0558c1f002a09f414781bd0516195c09b845902fe1aa43bb80450bba0c5c18d88cd11f600dc10e883703fa1af23bbc6a9090201a400a87e7062203145ce87768fcf05fc22c88690be209242f785d9035617745938005012a0d24612881911b20ca45ce47798ae222e23bbc3e704fa163c0d5828f037a239c3f3856f07f20f9c325835f11920d2c3bb84ff0ef11f9e47388dd0646232401b838b10651aa60bf845910d217bc2ec81ab002a1aa404a80050bba0c442318069018a2e743b585690bed1dae3b588d9064a23723b5c31b063a23ba354c17f08b200541a48c250d520c4419485dd008a2362354c34316ad195e0d5827d051e06f41fc811f07ce048432b86a91696063c1af86c3069622b2354c1ab04fa0a3c0de86a907f20f9c1ae87748e4b27bc17646a98692000232bc657035601a413e828f037a1aa461187428d5306ac60f827d051e06f41fc811f07ce04845a5803508ce0d7c354861b0e4a05f443e8829071a223a392cc250e7d1aa60d58879115a05f439246578cae061461f46578156038c2f9c069018902ae13e828f037a0fe41f7828507ce0fd432b80ab03ae17cc0bb876b02fe1aa414583f50fd21fbc23384870a4a1f9a354c3e707f2307c14782850156075c2f9876b02fe1aa41af827d037a)))) (q (q (ReplayFast.packedGroup 6 0xd1c3fa861b0d790246464804506ca0d9c46a88130962120427381d30d5221f2002c0410d861f2c1b880370686054405583f9051e047c13e83ef07ce0fd40908b4b036e12b435e852f0f42238c0bf81a70bb2180c30385d7049201cc00280908a5f0fe41f783e707ea048408e804506ca0d9c439882302fe069c05d8073038614ba35ec6bd0fe91f2e08f812116422d2c5b146c380820d0c0a880ab051e047c13e81210f721f3c1a387cb169606dc25687bc808302ac0a883f9023e0f9c09080410d861f045a583590fe612b4240811f0242004c0a287e70f8d1b0e02086c28fe71ef43e746c382a21f3c36187bd86ca1f6a253c4a701891b0e13e828f026e06dc0558461023e04842588481095a134c5b7886d0d860bc400946c3894212942b88194812f11843614041815600dc0a8846107f2047c1f783e707ea0484020831106360c843b587f511922d2c3d0817f034e025c2ec88e30d87120417945d98242047461881e7178a205204bc017012e180a020c03701560544230811f024201043fa85d902ee05f40bf87eb0fd21fbc360cb4b0f791af61b287fe8bb300dc08f81210bb21fa45a58b6306ca1ffc30dc3670d7a1f822ecc04501561184147827d026e006c0db80730b9e2c9452787f306ca1ffc25884ad09a621b43f5836708fe26d43f04041806e054405583f9051e09f41f380170bb204dc2e981b700820d6446484ad06ca2352020c0410bb209f41478137036e1b0c08f8121002609f41478137036e0bc436045d9806e054405583f9051e09f41f783e707ea17640db87a1002e11841b28873096212b42698b6f10da23122ecc03702a20fe408f83e702422d2c1ac85d90c361f5e0c788b08c371abc0be880310fd176602080170bb218b404bc5d7012d17661fc83e70242047c5a58359008200dc0a880ab002e186c2ec87d706ca0d9c4f383f9051e0fbc14283e707ea048408e81d718691f5e090811f169611843dec48714da128c2ba83368bb3005c357817d10f21f5c31285d90f791f5e090811f169622b408e82ed087a1bfc3328395105a040c086884a8f7b07f440880e306ca230230dc04502ee06140c7887906ce11fc4da88108083005c01b80ab02a211841fc811f07ce04840d281a70082173c2e68b71108a2d2c1ac84ad0c3605dc0c788b1008a1f5a30dc121023e2d2c60f80350f7a0d9445888c91066186c1c688e68f7b23543de88c1071a186c489484587f20fbc1f383f50f42218c02288c5031229ac2928845174a21d2462c0451846217c1b3847f136a2022436c481023e0a2c1fa81211702004c1788c2109411f5e1b28b25034a005c1fc811f07de0f9c1fa812116960d6425688d505da10f41b38823136a222c0c286ae808305443eb80450086010443f884f14d622c23ebc037034e005c0a8807302fa1f5c43f8867100722c45358a750ff7213c08688328faf00dc0be81a7023e04841b283670fae2d2c42f88731876074c40447d787f20f9c1ac87068f7b21cc4608a751081174e1908a1913c913560c487e682a302ac230815107de0fd45a484d50312174c4d58525075e304418447798ef2234419088ee8ef30c8c19288cc89ab1fbc26a88b48ed3061425144d5967e0cac1fc83e716920d640a88491115a02ac2308037051e09f41a384d50ef21d640c281b710de069c3ba44d5868e13543d68567070e231226ac0ab08c200dc147827d0aae128c0c281b70eea069c431415190da135424283f9023e0f9c090876902a22d2c00983590f9600d461287bd06561f5a0a8c0ab0ed212c423083f9051e09f41f381b7174605423b4c4d50f861ee401b828f023e09f4142812103ae1f6c0e387fb16960ca40db87c1034e1da23fdc7d30f720fe41f383590f960d1c3c647d787121f5a3f3c46105160fd4258872308a215ac2b284fa89ab02ac230803709aa05dc0be8c2310f229d44d588290226221a26ac037090a02ac23083f9051e047c13e83e702422c743f5804318561f9c1ac8b630fe601cc2e684eb160e1ffc2588c2509aa134419581b70ff60e1c00984511006051428387228fcf30ac58e87eb008600dc08f812116960ca43f38b210ffe01cc5bf8b0698572c743fb8321064a1fcc3fd8529088630ba58ec86d163930a647b832111a930960558461051e047c13e8121096213542528b3d036d2c7601b8485015611841fc828f023e09f41f3828b07ea04845a48359163a12c426a84d1036e004c22881450e463086283856109f52c7600b811f02422c7400980351842010c03985cd09d62c1c46a884107122ef44834c21963a048408f8013006a2eee414810d0226211c2218886963b005c610888310fa217c5dd8a19963a2862610c017008601cc2e785cd168613ac58388731776235260ec88310fa217c1a381a70ee52e8e19487e69743222c43f880d86d620325bdc1d718552de62b784a896c7005c00e87f2966305fc431409596d60252590c01b002e1fa2523c59d09c527960bf8bba937b01145bc85508ef305dc3bc84a2936f1204271490d8b4204d247dc53109c521a60818244909b063c3e347e7973a03122f8c5f1021a21323bbc39502051bfe02283008ccb047c01a80dc8c5312c45c045f1823e04741d381028bbb05240db45c5823e037228bc43b05ce04d201bc11f024200dc009418186660bea0a7c5cd16e2) (ReplayFast.packedGroup 6 0x308c43b886102f61f1203fc1131171011e23681b502a5003e00780550bb5003e00780290b89003e230804702ee024c2f6833500fe014c02b805901860cc4078882d116a204443c88b10fde22b4189800f109517b6023884b105a043c45c43d3817a0012023c177008e176c029805900aa201c42785d906d6216a085c3350755011e02380938012009c0024047821603940bb83ef050a0a2c1fa85db00a6015c02c84610bda011c19a857516ee092c1da83d304c5011e07283ef07ea0eb42e2809302f2011a2f6c5d900b2174e02985d28bb7030c00245d3913a195c407410b82ee11b40a981b5000a05dc03b875481e300140298059113a203c1b388988127024c44340ab815623ca077c02901b9001e00385cc815f197409f40ab815e02ac06187fc815f1f6405780ab0ffa03c4019828f114603bc41082850216237c193888903aa071419486d4864f047c0908065002503c6077882101e20d9c46f40f181e221c446983e707f20d5c077882101561ff409085d30fb20c8401f832705f20694053802f107a0e2445e89030a2f047428b45d3851e09f409080270372029a193c17701e221c40bd88890ee622f217cc45f004a0bde2f6813e81e302ac3fe811f024200c400980f111be042e0778367104103c601e80f105f2222402c805f0fb2208408588d3003a228c0e2817d00e61734233848509d6057423e8911117a15940c784a28217018c42c805f104201643ec80f105f2222414782850c4e228c0ea81c502fa1d1c1938111120503c607887d9015f0c8419280af11a6240c42c8529021503c6078831101561ff4018805911be0c4c46981910cd2028c17b42f981e2015c03088590fb222f453a810b821a20f2078c121023e02ac3fe8031002503be05580bf0ff902ae047877b1042042c17c87410fb202ac0be88a2815703bc3a087d90ef6208404780ab002e010c03985cd16e213ac08e805f00b6237c42c88bd08fe2c14180818f01e21a52077c77b1042023c07782f99112017400240ef90e2174c469810b0e821f640bd80ee82171d043ec808f0bb503be3a087d90086119400b877b10420fe41f3808f06ba01cc2e684eb16e2042c07782f882170474194832f11be240c23f8b050c1e0c040ae822110b20e540e1810a8ba71d043ec80170ba6228a3c3c17b00e51d063bd8821011e1d023bdc08f0ef61f641b388df00b202aa3bdc0a9011e17ca3b9ca6b090e0fbc1fa80650a4a0c2c187832b075d176e1fc83e706ba0c6c19088df11a611944c380ef801202aa057c31b064a237c2218902800f176c275815b015e03bc0034749883e04a23a0c053015518fe31f82ec8e7b227447b873b960e220a361c0f10a4e2172360c8a502fa222a35ecaff05b51aa62b1865786d2186e1b388e28c0f0194435456387f20fbc1f383f51032208c1b28814894f107c5e58afb16cd0bae02e80c482a31f1413e828f02a206f43dc87d903560fe41f387d306ba21920a8c00505d61eec02f805d00b61ee43e28009094e158c0d38151109a1f02253c4610f861f14147828502ee1f1c2ec87db03ae071c25385df8906159425145d989021f9a2b1c00505d61eec02e87c30f8a00f42eb87db0902158a2ebc1c70bbe2c1a2b1c4b1016e139a253c7bf0f861f3c1f7828505160fd43ef824b076a0e74111878682a306940a842eb815203120a8c1a716761f0206dc11f00322c8406d87e28127043c414403785d61cf2002c005006e062c055803707f20f9c00285d906b2024c24684b108c21c8c52384d08127001401b828f050a062c243877b02e100de253828f006e02ac14281d501260104616409382a200dc142828f03aa158c0498005023e04842ec86070622004c1fc83ef07ce0fd42eb8b3f0cad181e01b8607050a0a3c0ea856304fa024c0db800507f2047c1f783e707ea04841ac80130c361aa419686578cae21fa354c3f907de0f9c1fa8b3f183a195e0bc87a08c3701ec03c87468c0f0a1414781d50126054400280370fd61f843f48179038a047c09080130baf0fe41f3802d06b201ec03c874706e21d222b1c151094e158c1b387e08ac70a3c25383f904fa024c0db8151000a00dc05583e70ac617641ac85d7068e307c30381a700f61dca303c3671011176608f8121005a004a2b1c3130bae00b42b145d786ce204a2b1c31117f514be147828516f5024e002811f0242024a253c0c100090546002811f0242024c44187f7000a00dc147827d050a06dc00081a702f203040ea8819038a1cec03c8c1e812700ac009404189622f42002c28f050a048408e8041094e00143e98151006e1fdc147827d012606dc2978189116914be00081a711b214bc1f783f5116a29ac29283b510a623fc1ce8740812700dc0a880050fa623643e5852f090e010447b8477008a02ac230811f02422d2c0c288cd02e60c5c03985cd16e21bfc1ca85d70bb208fc429809311de158c25145d9823e0a14145811d10d1175e535852510a62e9447f452f82fe000445a8a7514d6024641b810d10a5010600287d3015600dc0a88461023e0484020817702fa05fc44180010d8222d2020c041015612c40a8848109ce00143e988d9008a1f2c14782850122075432b8882812302ac258848109ce074c062404182a200143e980ab0622025c3b540058d861f2c020803702a202ac1b880050122)) (q (ReplayFast.packedGroup 6 0x5bc6168109008e06d40c780a7068622b400e80730b9e173459284eb0cda0074176843d08b60574447416f890a13b2084c24902de233439e801d02110926090887311aa006c17c8073034a173c0538b2514ad05be090816f034a029c1a182f5160e17ec124807306d2007440942f590be21f400d89ef149d05be2eb885f05f221f2003c069000a036c0078015014a053c002800702de00f4055846100d21fd400b80730b9a13ac062805d10fe2c1c47184b109020702003c03d11b20c9c031805f000e22d20b7c00500d205bc06d8005007a053c052800f01561fd409d801700e6173427582f482df2dbc002803d029e029400a800f01560ca43fa801700e6173427582f5090205bc02e805b10fe213c2958bd511d50bd601e88e3160e21fc02e86a8829f053c00b801905ea2c843f18a750fdd0bd60558015029e006c00e82f5000202fc1b3852c8383138c26881c108a10bd60558015029e007409081b5014e0d542ec8367017e204a0a7c2f5029e0bfc05f85630d520dac47b4331830a011a17ac14f0156118425882f509a2028c26942f5890202ac258814f08c20a3c14282f509ce02fc5c081d485eb120430d41c18b320cc20a7c005015600540a7816f00b6017424084b1008a003c03985cd16e213ac27384e303862ebc4238ba50b3222420b7c48109620a3c1428b6d08c21204258845105160fd40b78723038213ec284850716e62e1426941c188c2120425888fb08a105be24084b102de00120a7c00f014a053c1fc83ef07ce0fd40e0882306ce23da0e0c36506d620620a7c04500e61734275800500ba053c1b2873a829f011403985cd16e2001402e814f0602016c275888b1752216a0a7c47708fe222a09dc4610962120422884a109c60a2c1fa853114ca13ea052c00f0156029444c852f113a070417a88a5027600142558524827702ac23082f5114a120409d84a1014a2264297800f09ba225c0a7856f11410bd605282f48383005c2e287ec8277227400a80a5113214bc00781c1065e225c00e813b0906149460f413b814a04ec2ae852b015504ee052813b0abb0bd4452413b801e029444c8045015614bc0e0889d065e225c00e8525027612c41b384e703a6203a09dc8ab08f6047c08e88770c9e212409d83950602040431a82210bfa2c12292c04500e617341b38b71101e016c29241c1913a02ac05288990a5e01a400788a1066e07043f6801706ca26f445288ab0957120429541c1913a02ac00a80a5113214bc022846100d2003c09085c506aa029c0d281b510c201cc4de85cf0b9a22ac5a18b71090604fc21e845d0c1e0c04454884905ea0e54278855d114a070425184b1170206520a7c01d008a01cc4de814f095622aa297c31b1139029605280631092005408f810d01ba20aa052c015183d01fe1a185ec802b0024002803300fe225c00a83211139005603f80ab002a0294449401580fe14bc44c8009000a005400780ab10ee17c445289bb017e203a2f8c4850012001423084b10cad14be004800500fe02ac2308893014a1b0445284d58a5e0dac40740a5890e0624105407f80120a3c142807f09aa121c05285f103b605c40c488b111820dac40845f1801202fc00240a589aa121c00480050156118425880a51701135626a807f0012001405584610d82002443f888b0a5e203226ac07f001200140558461001e13542f886c18962120432bc451014b029430dc52b066117c60ac8015001214bc2b1804302b201cc2e684eb160e186c39e44d58012001401982eb85d60c5c19088d885d7232418d88cc80ff0024002807f177a010c2428031005e00cc00a80090156003c3bc84d505d6209c03982f90b9e17340d28b2509d6293c5838343095a2102175c0330ef2010c0188015001e02ac03985cf0b9a2c942758b0705d60e24176886f120e0d0c17c81a509590bae018800f015610f422f815d10e6070c23084b108a20bac052c4d1014a134a26ac5f1106101fe32b86c109aa01fc078c3f50012121405583ef01e1135600480050cae02ac01786c1090a0fbc1fa882d01e3062453584d501e20ebc59546c180122ef232bc009000a00bc5dd45f1822617c4468462788d600cc313403f807e02fc40a462786aa0bf22e2c1210b8917b60d280a68bb30d54466452d8242204c29688088b8b005400e801b112e2184296c355036a029a292c849174a22aa175c2eb06630a2c1fa858909f50bae258859909c905be0b284e681b7017c06240079032214c3fb888301b6005c04081c5000d036e0398b2701b5024e44181c51031003e05581770126011c002800f02a205bc175833082df05bc2418177041505be0b7800f02ee024c0238151000a0184031805b066217643608ba102fa203c1b5889882df05dc0498047001e05440b784870662145c0b78285090e0fbc240859b0a4a024c0bb8461008e00140048155001e0544198820f090a19a425482e70b6229645ae83368a4b024c0bb8047001e05442438571066105be0bb820b02ee11840498047000a00240aa800f02a20a3c142828b07ea0914296833100ba05bc0ed84b108a2142427d433190f205f444940478062011a049c00f02ee024c243833104161f1a198c00f012605dc19888611662121c105c46104150cc6243846102ee05fc449820b8ae2128a078c28f050a082c5fb85248127) (q (ReplayFast.packedGroup 6 0x2c5a308c2b50cf10e0e1c184fa83d707ac30845ff95fa1a2c2ff480f852a20320e0c0ed0381203615a82da83bf039428c84d703bd1b0e16686c28f73121422842cb85961ee23e7c16301e2076433bc2890f9d170e02885c305f10aee164816304a60aec2f486910506302c28c84d718190aee12982c1083e1d2409380a901ca03c41448248844f146411341c18576149c33b81c08fff11b43ff480982d60752403c1b90062200e23381548fff00ac0aa47fd95fa1a2c33082890bfd1fee23381ba8bff0b042ff458d807216323fbc1bd037200c440547f5806200bc10a452589be14923f9c2a90b2a163a3f7cb690b251fb61548c150fd7086401a82168fd300a40ca47e7883e0b04093474985821d223f1c4630a26113622684a28e7b0b6c57f873c8fc3119c231821a8fbf03b407487308fb7135c3ecc0a903b103e607c8c048cf319e42cb47cf8b321f3a3ebc16b180a016c0ec474b884a166a2c9c2150f7e054a287c74b0e79142626b859287df07b4287850907dd1f3e0e782428f431e840ec47cb81f203cc00947c78f8a01840ea452f8afe14ba3e2c1db03aa12340b942298a4208a23e1c38107f50b7614b82dc8e8b0b2c3a247c18f7e2e3c10a4661883e0b0457e868b0cc11efe10a8471043112ae0f684aa8b2b085c23685948f7b109c09647bb8a6e09123a0c1ed0e81045603481148f73109c07e812c8f43123c2a6477989021de2103c289040e06e2299c37f0a6614242e246678582107c3338c0a8f3f07b4120405580aa04023bdc67509461de6241859a8ee70a240db4385870a0fea3b5c1ed0a6e090a3aac05702e51d36014821a8e972bec605455d85a215723a3c2cf0c891d1629d874181fa091239ec41f16cd1cee15782da8e4706740dc47218512087236ac2990b091b0e2a3859a837f0a9c0df82148d83050c0dd455d89c2137c2ae46a985a213840eb848f0a5119ee2c4821a8837106c5f1467989ba1a4a336cb370761199e57d81268cc30a0c50d812686bf0f841f8835e8bff302c2ff87488caf0d2c55b461b87be2ff2307c581033a0a4a2f8c11f03de19120b8c06102e117b628982188bb70acc35e813a840b0a9c1448205036d17662228bd28ba70a2413d82168ba31e7c075872a8b8b07c427d4595842e08642bac03502a5158e0f780128abb19140f88450839b29bc15e81cc8a2f151428b41a386760cf40d14539935e0a4a298c0310cd114be0f882928a5b0a4c0ce84508a571af45b344f589ea1142043c0870345080e10182928a5310a4169859a8a4b138422845178a7e1142283c19d0975137630f82da89ab137c25d44ab85960a4a22dc3f106ad10660cc82e087df11441f7816d0485105e0f68334837f0a240df43ef8a6a14e422843e38af219821e9c31d13790d861fe8678824b10640924355883e2f9219ac2a717d10cc60248bc88507107c14141c18576070217cc051175d0bd62028c0285e700e41f142eb83222ee2142c2c115fa1a2c20f8283024e146407283ae85070b042ca424982c62e4a0e0c417179905be5558111143d0546209842e829f0a0c13b81b8827710640758126821310bc5ad859481e30b2449940db851209e40a181b8814f075c0ed808317cd025e1538bdf042d0246153825b02862f7c5f4407f85322f7201fc2d3166900561998360801f016c05d400781560a3c1428007001e00fc3dd87d300fe1f3c242801503aa0da427687da802b0054003800f00fe1f3c19380f10f8d01fe00780070fa600fc1b387ba807f001c048800f801e014c1e9400f802a176c02c800f11ba20741b388ee801f01fc2ed805700ea015402c83ef07ea00541d68285051e0754007809711b200fc42983990e95025e18880ab0632205409d836911c5024e04988dd11b20c7c46440938126234418c88cc81270c5418988ee80ff005400785db051e0fbc14283f5023a016403b805700aa01d40ea83ad0e8e19ec4248847038a201a00ac07f002a01642ed407f80fe0cac00a407f800e054405f800701561f4c3dd809706d21f6a01fc09311390056003803f066a02ac03f8015096212041248007066a024605f815080ff001c01f8335015611843e38487031226a201fc0ab08c200fc24382f2807f02ac04b80ab000e003c14783ef050a0a2c1fa81d7012200fc053805300aa30b403a8b530952120c2ba859b04860ed403f40a7800e0052052c02508be04fa01fc007007d02463e28899114a174c26a407f823a1c843a6874b0d861d1201fc005018600563e787bd0fa5001e00380150ed602ac0038015062201a417584dd0a520014062805b01220c6c3fd401580d2005406d8004802b02fc0558015064e0a3c14281d502de001c18880ab09ba1de4614803f06420da4409403f8a2e22d2003c14f014a005400780ab000e042417a833110ce006c03f88e3014e00fc46440a7801e02ac08f812106aa004c053803d00ba069403988150ba207245aa407f8212053c055800705ea0cc44338487002a118400784b1007e23241aa81c0807f00fc03f42f5829e042400380ab05ea1f5c02342f58212053c43f8043014a001c055800f10ce006c03985cd09d62c1c47184b1090202fc124c28f050a2db203fc01b00e6173c592812105f201fc5274109802a048408f8013000e02ac3338015064e0294007828f050a048401e805f03aa) (ReplayFast.packedGroup 6 0x7f625884b503b5042e198843f098102f6022801b05ed015e59782c91871014e0d38021069229c45b581fc8047014c45b805700a623c42a880230b1a083c47e847306ae0e2c41c4057852222dc029c05300460ccc0854053804611cc2a88287017a0d5c13f87b9004621f423a8053106a120424380191136239402b888084ff0a1c3dc87d0817b1f24143802310fa02f424888b2817b0a1c05e8551117e011c459802310fa11d4029848b04fe2254461805710f50a1e011887d090e0a1a148c43b07c90a1e011887d050e12041b288a6850f008c43e82ed09020a1c1b2888c850f02f4011887d08e6154402985810afe05f41b2890b008e120c1488915002e19ac143875685db12041b287dc85230d94400427f804611cc2a880170ae61e2a0c6c04302fa175a085c20d004502f601184bd0aa20bcc148827f037a154401182f301462d72011c7b90045015e0e3818c804702f401188cb003a042c02985810afe119c02b88e108ae0d1417686250cc60fb40d28bab0ad623921fbc56f066d0fb601188cb0216015c4708345017a0074029845705da188423385510b0215fc496845107da23a410788b2817b042c011829104fe119c3dc87d105d6015c0de856d11ca02f41fb405780ae16ca1fbc369102d0fb623a84810906239447684af09de16f20c6c17d008626cc439410b80461ee446d402380ae119c1fb8467021614540c6805705fe014c2c0857f11ea0fb447c8477095e114424184871202221443f80230ff2227c0be87d5017a0dac40d402388ae15f41a580230c422dc42de8871176a13bc28d852311e223f42b487b287db1604240857d09c5042e2c0857d136e0d9417f8515031a015c02985810afe0fb42be83f30b66242c1a28467114e1ec43d484510906121c2498915111a1eb40be851d0fba042c3d5457386ae1fc22b6c5810afe15ae2408450831b063428ac467119e16042bf845109020d9446b4287850e1d920c6c0570aa214540c683450eb10636233818d0ada15fc2bd85130ad622da2b6c38d11f9145602b85810af6145440988f48a2b063402b856d0a2a11c41c485810af613444824515831a015c28a456d831a015c2b685158ae60e3428a45b38b0215ec40945738aa22e6a2b6c57f0af611c42b485128a2b1544487804710090fde2c0857b09a106361fb818d14ea22da011c02311110fde0c683f7068e0d1453a87f10aa2011c45f43f780ae1544357418d80ae0bfc029855110720fdc3a9882f0a2a20ec19b8387031a210a28ac5510af61d7428a884309fe15cc3ad43f78aa20d141a3883f008e1f921f2c5730b650d5e01a8a66850f124c22840538622014c1438b4506ae0f9418d8317119d0f963ea83130f990d5e0298311050e2d143dc87d111960c8446d42878622083402bc55107ee0f941ac804706ad014e2b687b9050e0a44029805703aa15f427487b511b6205c1b488e48f6b0a1c14881d50afa13a43da881b06ca20923dac57d09d20dac1b388f88adb0c443da8551830a154228ac57f0af6083c2b685148bab18d42ea88728b670b9c2d94551831e15423c5c01700321f922a8c78b115e21f42a88485116515463c588af10fa06443e4817705fe12542418481112a231c44185fb0c66154444388ba8f1706443e487b911660c5c43d8291050e119c44a888b092e12040eb88c3038e1e2a445c5810afe11423dcc5810afe119c3dc488986960bb2443c57b0afa10ec2d7488390f6230c4418b068f2b1dfc3ca81e10f45220e459805110f521fe442805111b521f62c0857f08e6114231fc34508ae18fc1bc465d88fe05e4198865d014921e60d4813e90ef06a44c7487582a22d7c39d455d8afa15720c0c33b06b900b601681808f0f006c3c34873808605f4039487188fe2e22437c953062a2552436c9ff1596044c4b2486b92ca2a6c0bf8a5290d3030c1ad4867814606ea432c0e90572082226ec4dd0cb52076286885c8ed70b6c40e861c8c87130c25d4505852a0b6a26ac2f50a0a190a20dc2510ed50e0e0d084d4857f0afc20d41f783ee0e0a13ec28f000e12f413e81bc90c7006c0004845854e2fb2335c0510cd520f641e884490b7034c1d543a78826216c217430d874e0c32430c95702f629e2399c413082a103c399413b856604ea42fc06117210c36031830c90bb0aa42c7485b97ea194242cc28104ee085a429c3d716be0b7a427c0cf01b921360bc817f12950f8e15a83e289570474255484b8352069c4d2484988c6119c10b4207854e081a423c2a9182a163a084c413021121165248a7b02f62562420c40d06ad20f641e894d02f2251241ec17f02fa28fa419c0a1002520c62368bb2905b086c10c82a702a514b6153852c8caf195c562482b859a166a414c29905b51b2e14b82990d95082620a8bf1024d080e10482028c6315f40f68630904f016c02e879e9047158c14947bf80fe0a6458545e3932a06b452441298862178c09444f1843213c42f6c7bf0bd920865108959021a27da40ec61507ad05be0b789568fbf2c442c345d18fbe174228ac4710a29206612b81630abe03c20bac06102e913de48b89a30226262227ac4f507f507e627b81f88ffb0b243fe41ff852a07fa40ac2990b0d0e4e06c839283bf02a40ef481388da1342408c089068114de29b859a89f313e41c081f88e7b0b0439e46798592))))) (q (q (q (ReplayFast.packedGroup 6 0x6740de413f8afa066409f47db966e2a3a3eac961150205f454c4129882a04a225bc4b710211f4607f80f700251f3e07184c68f93043451a474583c60b7a266c2510e89131e0f6824a875b1334263845086bf0d7c1d647798926126422842f581b20bd227dc37f09f515360088381177d0d061a0844f08961532105c77904151d8e3d48beb04351d3e33086508ae705b42b9455b8a06156a1b0c50301b20d8220bc4cb098a114212bc2570a1a105a28fc74f0ec2147c3b146ed880210c458f864c80770bc401d46e5880a20522e4cb670dd908ee38785010dc9073620081cd05c104e62e4813881a308ec06887c88f9b2f7458f82ec8f930184083420186e6136c1f14137826e08023dbc2f118211e762a386628ebb14ec3314755849a00ba29fc2cd0a7e166a3a4c37f0b8904b62138c1902591d1e0ce819b177d1d065af84c0816b0b4c2a38740816302d405880128e8b07b43a24223850a185c28740af844602ba0d7c1af04051a1e1e38852846b08d411b83ea8a3707b428d44d58986114217ac3c105ea135434383db0a13185414642498816163a0d6c84b0359091e1618249048e058c14485190a12075a398c19f01191cae4b1817b14a100d601a88028e2b257c54b817d14fd1af605c81d880930714024815a8d5f120c2b084a0836306c40a9420f8072083a0cbc4db032d1a3e0878113125d00860408020885b100421682f48d130a9c31845638292158a06ac1f301a9170603285c08a6b10fc0d48b12848b14d40fa824487bb101c19c83dc841f083c405467b801a00240834677823e300413e4671833203c4359466b93fa04344b141ad835a264a109c4cf14b2084c0dd4667859a19da1f7c25107dd06c601181b08c5304743a3429186460a422e0c0230b81010e02187b68c430b0c357451584a214521a8c0230ce102161a8808482ab119c0aa4507898e141a1f7c2c907dd07ae14a81ea8407008c10145d1884a2d6432187b88aab07d427d43bf8556133c2aa413f85a20a4a04ac3bf184d00860108095027d16b6310817902fe251a2bfc21104bd15ce164824a8063093c01843bf8c2e2bf434583be8a1f0a64613446988021b521dfc7490fb6302a176c3bf0b950b8620a83c7080210ba0e4c1cb039229e2146c3c10b950a2e310895102f629da102c2b5040a0bd210ac215051628241908a0085170c5c18d8a02842b249c492831312510816344861f0a09076e3ae82de836b158425140db890a16fa02ecad50ae60bb44bc403182c62d3a017c28d058a0a840cc85f1005e00c4145827d0fea085410c80a702862e7a018c05d01460a341628199036a0b840a5805d0be200c4053855d09ae036c4c6812f03b60dcc39787b10a1e1e720edc199051a017416285f1005e030c05f8c0103aa018451189fb021a25820dac05d058a0664150852f005e06d410d8469017e07060ed862903a9036e02e802f0382036c0da867a81b70b140e085ab051a19140cc82e101b6052c10241c180ba0b14146864503d226342f881990cd60b8406d814b0062029c26b855d040a16b42b0856f025e02fc60081d50afe01841d887150ba2199c39881c10e5519ae02e80a3005e01740da821b08d20b1426880bf03f90176146898d058a19140cc82a1161206dc0a4805d0ac602cc3e2405d85420664162852f00ba02dc0d9405d8d1e017433542058c5619d4335402f83320a3415082c5005e081413e82928aff017c03281d4805f0a3401782c50be20372146c2a10d7a0a3401182170afe15ec2b385128d7b0a3442441278d7a049a0c1c1830ea9190e0d0864285b3078416c47bb881e172a3dcc5430a7a11423aecb5f085d06ce0cc81d5161e1d740db40af803605ec02180af02bd06c60d881b305251bfe24184a5094215940ca45d588fe175437f47b782fa2c1a392c01d0642010c392462785e620c41ad430980be0c222e5c3fd085d12ce14c8bdd0b961302019c0330c4e0bf4237858e810b12cc042834086d30da44ec836715d90da61b2836913a51ed61288b4e82ab00ac0aa44d5880a1352269c46109a51ece243818b0ea91e1e02187868f5b1e4c26d87b68f5711142a54083837a06e40418b3c8e970b240cc81ed131a17c4090827d0fea004c4138808858f0b1c3a547a9851209ec10a478b813620ca355c0d90d551dd60f287748ebb11b4314475b801a2e521a5c75b0696268c1a2899c86970d241a58ad48eb72bbc4d3834715b91d6615f8afb14dd1d5e05c82cf16591d4e200829909bb13742174721856a20a2331c2c30cc51abe1268b4e8cd70b1458b4663849a28520d6c1ad034e2ab2327c0bf03b51896000884d10c1188651c8a4102fa24f22dec0b9059516ce3ef8c0a8ae72bd45708a8f0c9e28ba2b6c40110c915ae1de80eb041112e61b98430839b12e43294197832e02b40e645698b96309a2a8c2950bb513be15084ee8a47143428dc2a9043114560f682cd0f7513be0f6824d0431130614c873a848307b412682c3048112be15a810888370b3420d415583220552248c49106d60d944e1449195220d9c4e243ab88420eaa23bc421075911ce5548a45035a264221fc45910f10fb60d4865c87cb030c4cf4391859a1f3a1c5c1a7134d0d5e5518317154d0bde4a1839085db0c5c5704291863e0c544b94287854e050c3908b0884ff268c00081a71555) (ReplayFast.packedGroup 6 0x2bf434f8a6f0db1046638d8119044a060c0f583ff077a054432d861f095e149c12b880d0d7d095e1ff83bd02a2196c30f84af0a320ad436382d905ba1b6c0f280310d6508960c1811900fe089430e861508260a32112c80d0d89060e08c807f03061c341ff83bd095e149c37742018b921a7a0c1c18303d6046403f83ff0e1a0ef40a8865b0c3e12bc28e857b04020892113c42b0b6d08961ff83bd095e147438b82570d6508063a286db05061c5a0c1c11900fe0ffc0c183bd022e0ffc0a8865b0c3e0ad41d384d704020ad416d82990dbe1d5c35241838826060c15a82db05321c420f5c1190dce203c20981838c3a185425c41298cc618843ad80611722164a08cc71b00fe1be4097870d07fe1a8408bc2c10ad503ee09786fc81eb0af42b5408f856614aa03fc70706e603d409483ff00fe02e41658693011e167407d86cb0232045c39d41198eda104437686f081f702e401f80fb01ca0b2c16781990d861f140ea8b0902b21bbc0f5811909821ba208cc3ff022f187430a84110861023e349812900fe02e416580f50306023c14b8717099a1daa047c0b9007e039421382cb072a1b241e3868707ae194432986550cb618e430686370bc2187c08c81170032104419c86bf055e1cec1348227044a135c1f1836d011e175418b834c830704a407a807f017204bc16582cf0856066436181d50d5216e415581b7030603121f1c3c70be604621bbc37b0c25091e129824681eb04a403f80b905961a4c07a871b07fe1b1c14b86ef078221d207ac2cf01721ef407d80f505960ffc0cc8b2d180207543e284d716120f8c1bb86ac87c712343de80f501f60f8a356c0b90596066416787bd01ea03ec60087c5161207540ac80e50d591a4e0948597825e1be21f1c2ab162a05321bbc413056a0f8c2cb83770d26031430f807d0d711ab637981eb0f3610443a084b8844f2d6411381d88d3b1c9c25f87368d0b0b245c345ff816602dc00942e182c61ab4078412982522702141c2510d7504a614181290b561c62141c6a102520a0c170443381fe03dc21942e18e32168438d4283882a0b84328865515fa171c5b386ef0d160a0c28c8afd0fce03943318717078e156c37344338fda004a170c415097104a6094807f0d42169420a82e108662bf45b386ef04aa1ff438d44338cfe10ca170c5a5058a066438d84150bfe194425c412980fe1c5c09486a105c2194c34084338c9a1b1a094c12905ce00ba094c1290ca61a0434286e682530f1c1ff8411085d01fe390878d0f061c8403f812908021ebc2d087b082531e0c390807f0e9601fc3908129025e1a72094c2bd015a04a460783c708651e0e390878d0e4201fc09787590d391d2e2d2870a8e430dcc390871d00fd1c8639086da8cc307b433086e08e430ffc15e80ad02511c7609786a0845f03040e4c22f0392271c0e389c28e1301e4062450187fe1402375c6a10dab2194377414d9802105c0de81bb033a2e2c0a684508b8330542e245778db6136c38d446d882212e2117caaf152207144eb4175845e05d2100c3ff04010f762bb83dc836311b40d844b987fe12e21dcc3b90f750c9e19385c080630b2401841278566049a35dc2a70e951ae6282879909821e5a266c2af0ddd02461e083fd01210dbe1e384dc80ff01fc383426b8782024614a84dc80ff0dcc4e0809104d61be41b787911002104421886530cb61a0430f84c10f0a01fc17a878f099a1e0a1b7c09104d61be420883fd056210c432d861f10521c22048c6f904d60dbc04886b907fe104425c86530d021b7c32686ba8d730ac436583ff082208045b081e10d9902461b7809107fe104425c865b0c3e1b7c39086e081230ac41ff8411040212e4329865b0d02187c3a285050e3e1ae43758299102a1b543b584bd09fa024438e476b878e1daa1b7c3ff082212e4328865b0c72187c1b787190daf1304377426b84d61be441986d70e16136c1fe83e2901b0a5c406483384d61be436d83ff04021c6a135c70707fe104425c86510c720dbc32d861f0df209ac41986d10d760a5c39d483384d61be42ce87170d0e09b60f086c684d71b6c37c859d08220ffc25c865b0c3e194419c82b10a0a1c5c37382b10d8615ec213811d0d0e0f1c0f184dd04da09ac30986b306f61b04584819b0b151b0e169809f013202fc096436f884e1b0c16584d706dd20c621585b885b30a5c16c436f81520dba417c0e50f3902be23e80ae845b15042a4822c904f0f7c251436f88220dba412ca03021a289a40dc4250b320ed22c5c58b098a2efa3fdc05b16651fe610181b6845b08b43fc44ed88c21fea1efc30309060ec2001c3df0005139e27684e6902f10943614813866e119433a45018a021b723eec19b0119139e3ee84e68a031b7c28086ce900f1504228455586fe15523b1c1430ec5019e182806689a306f427c84d081ab03dc06a45558a821552041cb8b01050fce40381bc83f30a4c1f981f9075d1cae3958a82902314cc3bc4809858a06641518b1b09f207f42684805941625e40868a2e8ebb03943ae44f9837a11b40db43f387e613e4149480188020ffc3c847f98c1e1142117c6070ade121c0b8822e82eb29a42b78561090e05d41d8445b87c2116a3facb9716d1141e2cc85068fe3103442345078a0e1ee23f2c5250ba11f0e08f87c28fbf0cdc23282fc8fbb)) (q (ReplayFast.packedGroup 6 0x60e16282890c56075a0b2c6430b12142c60a884100060d6c18183f1017e1e841da411d972e1fbc14487fb0f8d041e16881ed072218c40b1803101ea067c58084f081f30ff4146837d05ed03c60b280f0817302e403f40f387c22fe2078c1d903aa12044d740b9830607ec05a842b017204bc08e810703da094407c80f10852145420d827301e6058c26f86670f160fbc58687cb018a189c3a640f184a207b408e85b50552103419a80f10295041e08381fb016a02e410981830b3a047416781fd09a5041e0fd80b504260e0c05c803f0306089c12d85610ace125424d81e308a207c429985c50cf6041c42781dd0431089e0fd80b50172084c01f811d03060b3c3e3827b051215c42b387eb0fdd084e0c1857103f602d4215812f0b6a10341678335099202e414184c303061434154811d0296148c3f580dd03c7158424a81f708a100ae0158b74837f28bc1ce8ae08367125c24e8450828f051c3f487a8836315f42bd85ae830704bc0c1411d81720b3c08e8199054e1d5c051852f0365068e0cc82a70bb9060e418807f085616dc0fd80b50306103442e83830a22142c60a85250345060e15485890992130c0c184e1034714a424786bc830702e401f8429059e047422881a303e2060a0d1c0a10e121dea0c1cb69043a08640c781b082931d6438d40b5829202d4056c2bd07fa02b41e08c0e82d3136c39c4149810e1a8207ec4cf10cd02d63678087016a03f42d585a50d320f0436f8401082a10bc0a4865104b20b0c33041498d321b7c2b686d0816b021c07e86dd0d3202d41e38149058607b412684150dc21d3c2e541498da2129c37040b58d32168420a83c707fa219436f86d1016a099c2b58209105e1b6208cc54902d2188207ec087138102d63e686dc810f021c2cb40b189fe1ad2043c6e70db602d403f814901620f1c04380a3099e296436084fd01fa0b7c30c867d07fa1904174838f023103f60f186b2810f0aa407e840d085215f408e826d030618c41848087034603cc1c241838dde060c38640b181fa0b5c0a480b104da0b7c30e861508220bb20a4c2d70856155c2dc40fd85ae155c11340b581fa0f62058ca590146133c36081490a22167421482d3016a141c13180b10a51052605182128163028c26782a9037e05241df84e70336122c05840fd81fa167438b40fd8e320ac41e084110ea502d616982cb102e02d42a380fd098e093c07143d9857e1c6a096c19b161902c60968c19076a0e0405842bf88260afc2848690855b0ab414943d780b62d3400741db8016076a1dec07b00ee004a1d0c8210d1e276c088892081170fec2c5808a86ef02cc60b43738f861e2a1b7c24d03da2124251862b0906188216ec3c50ab50b662068031049e0b6416e885c86db107404740f18172058c07888190d7a0d360d08b18810f068c206803f010e02fc261835c866b20742db42dd85a2144416e430988aa14fa170c2e1098613243f287b90a161d22170c40d10ba0e0c3f8851109c2174216ec50b05ba14945a7864302da305216ec5990c86145a16cc4c30992145a0e7c293039e092a151c4c90fe10a4616482e0850b0a04141c28903e207020a5c5890b29029e155819903722c3c168857d0be2052c05384e109be15741f3884684e70b3429b42718f721d22134c41f023615e41bb828484af187c1ee423b8fd6213a0f5c1eb060d078607381d8832f145c2cd408983c2065a042c08501120312103c2070fed08a604280c4844b0aac26584630b1d08061008af083d70c240f5420185222b620f5c48b166e07620f4c485066d076e00480ba8307148407683bd081e2be408c861707b20e820a8c0d90dc504661e381da80ff01fc38340f5849e1e7a03fc119030616740a880f500fe1c341ff840f077a10bc32986c7052e1c5c1b7833904e209cc1be85ba8307054403f823b0822080425c4151823205442ce807f023203d40a8870d03d60ffc1de840f085e1944306857d04ae04740c187170db618a44c681e90dde0abc114418387fe0ef4207842f0ca6190438b81830dcd07ae1ff83bd081e10bc3288afd02761a8408e82d306e60ffc1de840f085e196c30f82b10a0a1b9c1ff83bd081e10bc32d861f0e8a0ac4328860d05561c5c359876b04d208a437781ed0c1e07aa0a8c0f5023201fc38681510e320ffc20783bd085e194457e813b0cb6187c329868108d213f414182250d410a0e20783bd0dce0dcc21642258dae04743448251044a174a0a8c15101e9095e16b89c082a30b5c41840f58df2046407a81510b4208ee20786c706e61bb438c42018ca61a04362864d0e2104961738a2281eb1be407a8125025e0ffc1de86ea824b01fc09784110972194457e820081eb04642be842b024a07b407a87550c5204d207ac0f50df107ae0f682cd049e07aa112c1430afa0a9c255819b059a07b408e860f0296052428b87cb0a521f3c01f41eb866a30542a28169169d03d60a8812f0d420ffc07a86da82a301fc38641258df2054408c807f03d604bc08c85a107fe0ef4207842f0ca22bf40cc82a3059a1a8409280a903aa20240b58c010cee07cc09f41eb88220ffc25c86530d02169411d85a10e21054608c807f0b2e05420c1c503072505461ff815103d616940c141eb8d3603d436941838d420ffc20783bd085e03d432986810b4214020a8c46d0ca2) (q (ReplayFast.packedGroup 6 0x1c741fe841302c610ba01dc091030a1a9c07d807f030a1c7c14e840100760454379407f812200ec0c286f30d4e104407d808700fe04fc0c286cd05360abc1fe84dc812300ec1fe86d4807700ec04880ad025e0bd435240ad810e024409b8413015a00ec0918168815b09543fe86510b95024601d813708260ff40cf842e8077021c03f813f026e02442d5803b025e104c04383fd0d2e1a8c21780d90536140c32981390c1202b434a403b8122021c2d5807f054a045c06f840d027e04dc15d8c070e1a0ff406a82c100fe021c2158109041202cc28c80e502d61e2c01d83d50cd9024608b81370826021c4e085bd0dee0ad404886f6822f04dc0d885ab022e04bc09a86a2822f0ff408b41b1826e0ee40b1c65b0c3e203c37c4137830a1c6a056c13701590456157841109b902b632a85e10ca21a2c129824702c6039408a8194810f075c05680870362104c0e6880f0a1218720e6c1cd0da506c60e681b0833f196c30f880f033d073615f81cc83af04bc05641cd815a04bc1fe8185015a021c37e82b1082209aa056c6a1015a1b6a0d8c1850dc1068e3e883ae830b00bc37382f50e3216740c2419f85ea1bea0c2c717030a0f1c06c8503033e0f6c1b086410ce60b720c2c1850df1067e1fe8295051a1374329826f0c1207fa0c2c5a10b4a061401786e6830b04bc0b4c7190d42073438b416788ca21a20b2c1790ec1052e0be8a3a828f133c33e413f8146133c1558b0e826b103c14683fd0a06250c1c9412d82d21ca2053c599075d001e2be82d1023a17c405385ff097a132c14280070c8904a61448206823b027c0d1409d813a04b208cc57b0b15041e119822c81ff0a9c3b140f9823e153207ac1ad000103c607885e3035621da078ca7307162ad206bc4bf0f4902e6166824a816f28dc57a839915d102d656281a91531017650681a913e900c62be82d10be20a9c051803104fa04fa018c2a70332028c04d81a3037a13e402e8012805f01fc21581fb016a02e40188135054e0664162802f014609f43fc40b3874e042460781df041100c605c842b026a02e401885a5016602dc35087190e36100408b870c816f00c42d2871b017200c405986a105821c6420083c110ca08243ae86ee816700c42d580b9138100c6018807e8077026c1de80c5016e00ec009409b833e02cc19e809b0119017605b828280630f0407f80b903f602d402e82d101ae07b407882d902c600c407a824f03a21d6c60487d7183e041a078c0d7085603c42dc82a106dd03c602e842b0172243206bc3fd01721baa02ec42b0b5e10342db82e703f602d416280ff0172017406b8163006203d43ad8b6909b213ba06bc1ed05421fcc28580d70a9605b4120875b0fdd035e0f682a10251017621585af030607ec05a80d700ba030403e87b30bee076202ec0d702ee02e407f81050a9e10ac2d781830b6e0b9c0fd80b5058a0a841e781b101e207ac25085f702ce06540ec820d0152017407c83fd181e0b041ba870481e3060c20680f1092e190c2288c1503e2170411d821881f30ff408c40d7885616bc0c185b705ce07ec05a82c5054203fc05c8733079e12a44df862b03ae076414480a9016e03040f18c110f6e0ba417985930e56035c07c851e82331ce43968bc70e6903fe21581b103f602d408c82e10b720a84173811d102e1e7433380f701fe0014342411d83f602d408c842b05c216e408e82e70542109405c814707aa1284232846110921f840f787f517622cfc3c5835e828f051c0fd80b5023210ac17085b9023a0ff405c849d02960a240f8852508a22f3c25d80a9097a1a8420a8c0f085e099c15c86530d02161c378414b828e07ec05a842b0362046417085b905ce127408e83fd05421094168814b089e14f41bf827109fa06140b283ae830b051c0fd80b5085606c408c82e10b720b9c24e82d1054204740a5844f04e213f429e82c706fe0ff4195881b02cb03940b28415041210bc13382b90ca61a042c286f082cb02e4350414b8a2614e42f68665042d051e2548147088e10ac0fd80b502320b842dc82e705420bbc42487e109a607bc5d8878b06b5051e0fd80b502320b44212877a823b13842a182c6823310ac2d781830b6e07ec05a81b1023a052c0a381190941051e1738146829707b40c1840d05ce0b14150814701e204640b180f506ee190c219414783da060c20682c50542052c3f9850b028e152429c8451023e0fe421a835d17061f020a3c1ed058a0a84310866302da05ac07b8539000b1e2c002411d82ca10ac2d78183081a16dc17381fb016a0b1408e84a90d5e12842fb8487090a075c0ec8bc3028e02fc17d8358823b10ac2d78183081a16dc17381fb016a0b1415081b10172047424b80f10c863054228874903e2146410b81850fb2078a078c497162a2ce427189af067610d41ae82f1017e026c0788c1f104504760b2842b0b5e060c2db82e703f602d416282a101720474413416588560f542d78183081a07ec05a81b10172059403e849703ba190c4238c1508a212f40f884fb000e0e8c27a85410a3208a405481e387fa078c1aa8c0f05721bca0f1c4110b9619542e385590e69077624b8b3909c6192c21a4165885616bc0c185b705420dbc0b24183888a111c151416583f602d405c842b0b6e0a8416282e7023a0f542d7840d137e060c3f9832f02c9) (ReplayFast.packedGroup 6 0x278c0de8a43070e2e6452541bd802a24ec1198a49022609844f140158002005406089b106ce0cb452240158466292400a8a45025e000200ac0010466292407e8015148506e60c4862a836b15540f541a595c6048c56b41a3853e1b1a0cdc4650bed03d607a80f1025e075a0b1c2a7037905362ff873080e70c440394115862204520a4c311060101be0378700828f0c8c380414586e21c020a1c3c90e010506190870080db01b4380413f864a1c0209cc31d0e0104c618d8700825f0c643804129862e1c02091c3150e0104661898700822f0b340ee40b3884a02ca017c2070fe5007600e802e814f121c053410b840e211a016c4650059041e103885c81ff0b240e740fd863e1c0207dc5a3021103e61e1870081e7157c3da824304f20fca066c4670ae9022e0d48459038a079c30186010c5e13ac0854079890606d203ac5550a8213cc1f5833d0fa1016e079861b06ba0ebc19d880680ab00044b0817f1531004602d8b8a801f042421d800f0022051c52c846f005900a636d81490d4100460848437001e03040618207055615ec041801100f201d40fe81a3161205540db40118106042421b800f018600fc10382ab0af600440de819b033a03e40454011807e0424099800f002203340148263086e04c410382ab0af613142c480f900aa03ec3ff821903e2105c1ef84a881f7030c0db84a900ee2e2a066c00f007e01ec2544029801e004406a8109086e0304061803f0052066c045c3bd095100a613e82ab037a06dc27c85890ffe146c083820304620ebc1d8805903f900460848437018609f410382ab0af600a406e884f0022022a049c1390cd6043c0888922810b2014113810f022624d2007c00f010700fc01ec1ef033d003e1198207001e0894084803f007a121425081ef094604c42cf8147055615ec21083050106021404980f9089e1314114824901fe2ca2049c6771802040406281450bfe2e2c16a8b0903f102160848207001e089401f803d090a128418284a30262051c15580df010a300406e8145018902160848421040e15ec07c80cd089e067404240838212081c210800f044a00fc01e848509420c1425181470af6020c07c80d503e6113c0ce80df010b08a442240838212081c01f8225094604c41558c01029a03140a285550b12020a026c23b142204444f0403d801e08cc19b8701007a037c06c8214807b0aac103803d001e08cc19b87010b1e0424112803f094212042438163095204c40d28143086e013404283c306d200044ea8ae1151e197456a408581f602fc4278286809b003c1198207066e1c0404981470af60fec0428118807b003c1198207044a00fc19b84a10952051c6098143007a16241038109055615ec0dc8437034500f60078233066e1c041038225021200fc2508c130952121c5ff8211042a093c0a38143090205dc04981630262167c0d2857b07d216243608099017e03f41e18117007a05040264117866e1c0408b812f12de25d44a683ed1289045e19b8701022e175c100832115bd03f619b87010246044c56e8aef06262baa019c59f0211003e11981ef001e03f4062400f8212081c098803f055600cc07e8241028a04a4267813f077e29641ae89b9001e06746098ba7048d04a6103822505f903f610382ab045900ce084820702620aac07d80fd02520bf45ae8033099606ea094c109040e04c407d803f099e04fc52c80a306ba26e400781290906091e1f5819e81fb081c0a1822501fa0bf2120c2ab021204c42c68241007e06ec0db84cf09962bdc0cc819b001e209c0cf4241813e09020a2c14504832d1c0ed423b930a24ac0878938846710ec084422d814600ca114c2ab031e06cc2628722844f282c4ef8111125104a613e82ab0af616240dd8091025211c4405850b0a5905ee4ad817b14f906463af875103221d9210ec3490cad07f61f883810fba004a0ebc47303ae262c0d489a083af069c0d58a60825f246c48e8313123101c60388700823b072c4cb8345133100fe2d481088063017c1e64007800e1c64018800705a204742be85f10bfe06640ea82a7011a04bc0fe81090266018401f86f90dde075c350412f8cee04ba093c41f024d050608281010282216a10bc1930951084e22487aa841307541a681d8840f102c084410389f607dc08141ff8e0e1d0c25f876683fb0b245f941ef826604220f5c4c909a9078e24084e683bf288c4b081111585077628b824283af0a641b6403b80761e9a0e6c21d03da098a0cbc2cd032d072e55d8ac5068e266a0d8cbe100c630420d1c28f0e8d02360cd8099011a0cfc268419f8df21c5c38681918aae04240c287170d420acc09d8afd0bd2185c3488bef0e36167c0c840d981b21b9a0c8c50f0e310616098810882d32a2456f81cb139d058e0b1886f12b1058e1ab8323063a2a7a0a0c3a906820fea09cc931144a044c4ee41378d3a1cba09ac6c717b21c1a097c2a70526208c2b1809f0179048e4b8897b062625da08bc117150e0c94544411786420c5c54540bd84f21dca00dc31d003605ec3c3845d07a602f42e785cd168613ac0a082f904ea2c12017c321005e18fa08ac02f06f10426017871281f7002c004811d017502ce2a381a2815b118451e40a788ce1da2048c2770881021e2338191094901fe21280a68077136c3c4402f805e1b9c1e0803b0122)))) (q (q (ReplayFast.packedGroup 6 0xee1008610806f07bc2d8812d00761eb4007803680a707cc08b402789120b241044021804e00b401040278042009c4f680c4806f08042ed402781f202fc010802712f227a44ba8b57006e0d944c24037890205440a1806d01f60d7419d84e2804f27a40108465004e04c401b8a8f090e014c2524037817e009c098803704fe00040108465030a056437f8af500e22b0c5ed8b970ae207ac0ed86790d8d01c61088085015e2c0c22e8af280a70624561402795c2009c10380bf133e2a9c010846500e200dc52f81a700a601b45768479151a121c2528189158101b607d868c80a707ac0a18aed090e11e45464037841a0082013c0bf133e2a9c5708021097a0d240d5870702a20d7419d802714da2a340c68aed0336120407d84e2804f12f4553899f03560782010c0270042014c06082e30429009e013806d090a01fc10f803680ff0b8c036c0270042022c06089d102462732013c02101fa04fc013808b13d22462013c12f01fa008406082e31395008602982e300da03e4010836715a1008609c805300fe021c03680f9004e0464084817900420f9203fc06d01f202a4242848106d101b602980f900da085c561406d8ae22b0a029c05303ba022a029c08b090a050c0a28a63011500de04584850286031401b8bb70ae2077a01bc08b14c60212013c0f9004e1f6c013803702820b8c03f402188be069c0104037804e2cdc5444027811604e40d68037151229b4243818b0bf2296c2528b5303de009c276835b00da0d2c07a81fd0ede1dd40294037835a022c09c8119151a29b4243818b0bf212945a981ef004e13b41ad834b03ae00da0d6c08b02722b545478a6d090e062c2fc8109094a2d4c0f78027035a13b41ad834b006f00dc3ba876e842b273c4e9811913a907f64d1899d0232267a0fcc20105b502d606180b483d712040a141e7830a1d6c0a24021868e00820f0c1bb0d8d04e60f381e0811704e4045813903d625bc08c897483d704e4098814115a102d60dd80b483cf079c09780fd153d079e5528123154107865538aab02322a8a084c0010232297a078c0f10211061e0c381088397182c08441bd884204220dac3cb02110696211810882d3169c084415d887204220adc437021105462048108828f16fc0f0411d8756042204ec9ff023a054202cc0590799023604e808c828b15bc2b88092828712a402184a0826715c4094c5ad0515049e14c8126821b2d740dd846b147903c61c08476816b03c436340a5876606d2045c13f025e03f44b5406f84a21ff201bc0370e7d01b603681a501fa04bc569406d95de2b7408c8aea80930d4c1b9404380de119424e806d166e062c021804880db01bc0218461158a01b4021806f153101b60bb846108ca01bc0218467000206a403685ef0c0a17ac2758445093a065452e808b045e079a045c5d90386022c0848a871516048c21d8a8e81170be455f406d956e02d40524049956e2afc0948960808704cc0c4819300de119c2328461093a05dc00081cb0086022c21f85eb09d601b2021c043028601bc0c9846508860124412896c8093010c17f8143076e01bc230849d088a01240a281fd021a28320a2c06f0312010c22180490286119c000813308c6127424d845303520f441d28145071a1f220a2c9f313be02bc5074049828601bc0c9846312fe0e34494404388ce01bc0c9846503960004099818908c2118c24e849b089205dc0ad814500860e1c4bc404382b604e40a38a8f15de10fc2f584eb00862bc45ce89d500920cc4110847d171a2bd20adc0f915a904e60ad8ad512da04e4567415b82b6051c0948ae082b725cc0918978828705a4233806f000205dc099819308ca072c24e8461011610fc2f584eb0285022e0458ad6828704cc0c4819300de119424e817700db050c24d849d00de064c2328133031205dc0368215008606f42ec81c302ba056c23e822103f207aa10aca8702522a2a0fcc44900862e340dec21515b1050e4b689731296050c17c81c30bb105a624e865e826711940c9849d037a01bc5558aa112ae04cc2218a1f021a197c4fa414592fe051c5794143828625cc4a5863d12f9050e094821500862a2a099c95702522a92045cae3025225ea037c49d00de0514383406f88ca11842338463093a126c222822502120d6c1a1817700de03f400e8119018602fc0fc843b123e25144ba808b00ff2cdc4a6406f82120d6c061886700de254c49f81a908761dfc0a1896e80df04241ad845b02ee04fc0378229060e2cdc53182270b0602fc084813303f210ec2d8807f14b605a429a4229826204fc21d8ad0844f04241858bb1044e036421d8a04844f041c38c422588c21194084835b093a111406182250616298c5d882271452281c0868970844f03f40a0843b130507e621d80c303f108961128119026225c2112cad3028225da0e6c1cd04c9087620386f4842b04a40a08ae4840f081c4c14211945a28bc0988936840f04c457541cb8002218c012896c823b072c10e811c81af1dc406b870684030a5c36341fd95de2b8c1868a3083f306f45518aab028225620f8c53b0f6906fe13b8bc0816f02dc0df839b072e28aa0f5cadb15d204a44c041dd890a188a0dec1bd027e03f44a941bd92ae051c5504015802a24ec0de8a130466044452441cf8e0605220dec015127608cc5248a410226) (q (ReplayFast.packedGroup 6 0x442b8807d00ee08cc00a8017142e1ecc535822b06a2121c61c83b1016e000433781ef001601642d884190afa021c07f82e5003202d40878a1f146206a43be401980ba1df2008c233002a25e40158011126a0e64027808514ea00ec232805f0ae206e44a586250036088400c401b88fe073a00cc571002a08cc4bc8011126a07bc0428a75000200ac1cc804f00be098c0c4894b08fe006c0a44011802a00ac02f8a6b129611fc02880110ae200640008625003605241ca81850209006e2b8805112ae18b431a8b430bfa0be458381c312fa13a4020816912f6097c0d4845903f604f2008c02b002a08cc535894b00a211fc01d805f044208e40088097039d005e02f8121023e0ef43e94015846600d400a8069005615c400b885510a228bc042805514ea049400082630afe062451a801b1439005e01a80690ae200ec015804500be29ac00b80190002218c31280730b9e17345a18b7100be06140828395029207bc21e8b408033063c064401794d601a41108231047200440178863002e00640c78a7509ee20dc023858c802308e41188a6b08ca05dc312858d0072083c179805707ea034c02382030022031202bc5c5000a0bf2017c02f151e0f4c54a4055844201a450f8a2f010a29d4000886302fe0f4c0178a37046e2872017c045005e017a023c1af0a6100d60348055002a288c02f8035065e2b0a01ac261022627ea00ac0e500d2005411981de802b00540728069046605ba017cb7d16090056119801502fe00040728069005d00560728069002a218c119802f94ea021200ac05f0056011403985cd16e200bc088801504662bd45478565046e0624064402f873a11ec0a4401596e213ac23f8014805708cc015897315c200ec088811314560984504402b84662afc02f833300be2b3c570807d0ae200ac504838715ce07bc5d6402b959e0e2457040218bea18b40b08149151e0e5c54a401582be03b40a4401382ee00d4002c05f004208cc017803b05e211940bb80150ef2160419d8057002615c4002401382a206f402387c302ea018404d8012800b015c0108233005e017c01d817708ca0054249802b05e61de42c0818503de01ac049803f0ace04140b88061047a034410d81a1000a0ab2035c56110be159c06f8bb110b228545974057804208cc017805f007605dc2328015092600ac17981328057028c03840158466015c010802f007607bc0bb801501320bca00ac015004208cc017805f007611940bb862b094611d440983430c4a20f401583bb022a18ec5b8814906ca01ac028894e8057022c0bf814a802b00840f78233005e017c01d82f108ca05dc31580910056098c0f684a30906204c02b809905e6005441e817b0aee15cc04d87d107761c3204cc00f0b61015e0108233005e017c01d846503de05dc0d280fb1026128c015844b00ad025e4c08979072e25ca048c17704ca200c094408b928205e44a44087834a20aa02ac233007500b606e87e080570084017802d00562a7454b8365153100ae015895f0e2a05fc0538a4c805b008401781770466204a015c02b005a0d943ea402d814e0d9402a402b92ce05fc0be8a55014e2a12010c17700562de4010402b805a030c0e5833b0ef200f40bb802f005a08cc015807901862f0c0e5406588c221a2023c079076100be0bb805f005e011a02bc0fb032e098a023c4850652072c1ad833b0ef219ba017c1ef00be0ca424280a3008e05440bb802f08a210d425a84b10946021c032860700ae193a043c2e3026500be195832905c605dc24c846308c2061c22d802f025220f404380db036230445d881cd074206fc1e28794810f0cac24c846308c20ca40c3845b005e0b8c0bb8129067a0c14050826300ff004c05980d50b62060c06f402f867a05dc0738065164608d40508013016603540f985b1005e037a038c15108a20eb40c0404782ee017c0a884850652119c228833b086a011c0e5405f84660082002c11f000901660c9826480770cdc045403588921132018c46108c6119455e8acd159200c4015801d12d100c62328463157a118456683450e0d00ae2308166801707bc0c98b51020e0992004c03f006200d40048185026d002601884ad015600d42b0856f004203ec24c849f090206142b3857102ba056c34a8009066601ec5d980c3001600ac1f880cf01f213a2015cc1b08a207dc077400d909e0472005c21b013900262b881850ade008424f886b125a19a4066800b001a002401581e70126040407180bb059207c201ac0fb03de00c426b8035026a016420f803a80b31c7c10080870ad2161a01ac4d701ae1bec0d186fd043a16ca018c0fb09d215c40cc8185090200fc2b7802100e203d405684991116127c2b0815d02b6016406281bb012200c4341805f096e038c01a87c301e604040a24059833215bc010849f0902027c04c80bf00b2200c06f814f028a018c3e387d1061d016605f809f02b6159c2b081990ade008424c849f0902025c19381d5050220b45b4884f075e0162038c03f015a15bc01080fb093e01ec0618481037601fc0aa807109c900c606281bb02c600c42c683f681fb030c03d80f9829a0ef207ac56f07ee1f7c04f810c815f0d941b589c881532ae44ae811313f1016618780591762024a043c4070e1501fe0dd8683100501c60ce816280db086410d82a705d5) (ReplayFast.packedGroup 5 0x21b405480d913f60074491400580be127c02181b301be07a401d81ef030a30440738063032a097c06c800703a2145c0a38004800f07d40c280b905222c54002c03700990006119800b000e2a640ef8005000200ac02f80c1018600240278ac307322a044e48999003611fc04080e90cb10026119800b000e2a6400280010056017c4d68a1d00960dac23f8331146617ec3198149072a02dc2cc802717ad001e0028001001600ac02f800700ee27ac54c8a8113f611fc02881850182030c4e4899906620714040801f0bf6170c31980c70eee0522003c01500162582002c00b002a017c002807d12c100160028061090e002c119801500be30e40b9823f030a001c42f896106662b0c55b838913f5001e1198015178603dc4b080fd00bd0016000800b0466017c0ef807d00ee01ec3d98c39030a0034003800900f203c40168004801b077c06086708013017c005823303be0ccc03e8001000e1ac403c856108c20194109803303fe1a540758a30800f0ec405b875e800b037c35589fa800300140058001000e008c0bb8233002a005c01d81df0faa1634030848716c9001e00a800b000200140078177002e017c03b807b06a2055406080c3054e001c0f181c900120ef42b1800d00da159c3f1400d82ee000423380790466032c00680b70f250026007808c800f0a9c0ec80070d1a2c3a000c00502ee0054005802b00be00044b08077030a030406180bd037613b403c8009033206dc13b81bf03822cb43e2862b048a2e7c081400982ee30e40208a9902f21242002c1ef0016005401580110b22258400280c1015d00160bb8ac7162a001400489be8023002c11980110f4e03ec3d183c515850046005823315322b0c0f2878101f60f143bf400b846600ac02f801100fa15c40178051006a2aac0f780190bbe120c230846700162bbc00085b1035205e42cc85d715e1006602f8011066608cc01a8ad5155600ac017805108fe00642b8807d00b2098c0fd8221007216c44df800f15e20bac0e38001004205e422f8025056d00e602f801100fa15c413180350466069404382cd041619d423380b4806b017c008857100f601f401a800108ce054c03c8675001e07bc13180870b6100d6008802f006a0eec02f833300f600e45508389070e27d40708ab0807300ac017805100be00442b8807d02f2154c00d4035877615c411980350a320ec41e2870e806b0eec015805100be15c4199807d078a00e432480350442006c0bc8aa1070e2ac201cc23307620594559403580be15c403e80c8805f0064008857100be0ccc5438233151e01f4015802f09020304248402f96a20e1c549401980be))) (q (ReplayFast.packedGroup 4 0x12f407d871b083e00fc38c8299040a1b94014808f0dce19fc03786ee800308cc00084050e32020c0f786f9000210140058008800306143508001000e0acc0018033000a00363df87188017000c0198718800b000c07d87168007061438d8029000a1bbc074873d024e0804007871880031c340038009083a046c02f800305de07bc0c2813b06fa0eec2a880eb0bca179c323839f05fe00041b2836706c616ec2bc890910ae207c08283d70256067c38d86e704a20e0c0e9805280130614350400783de1be2002c09b00be000c17782f1000e1f4405f83df11160012003c15113720d743e8805b0a920faa002c1bd00be030c1a7804902d6019a001c05f000e127c01e8151086a017c1ad80c303d200140858007093e06cc050818707f2000c03a871703de1bbc38c84b30df1001e0a8843500be0d6c06181e9000a042c01d80a1030e0cf422d81ef000e0c144088013094601fc131803101621ada003c05f06b6030c01d81ef18222ec4031814500260642002c05f06b6030c01d80a10cfa0d0c0f780df02ae001400380091822018c0a282650125002602f830501aa1e2a003c0df007607bc12e8b23025221b405486ab08ae27ec491872513e1001602f835b018619f4050815701be02fc0c383f90006054421a81ef0366127c002807504be) (q (ReplayFast.packedGroup 2 0x7bc37c8009007e1c6414c80030bb61c32001c00103de1be401f871900121c1c08d80fb00061c6c1bd841f04ae143a001c1ef0df200fc38c856f001206f407d82230e35000600381850d420acc00081ef0006067c38b87bf0e32003c01982010d8e1c6c39e80890dde1b6c052816d0129000e0c286a10002) (ReplayFast.packedGroup 1 0x240f786f90566000c38b800100660032000c05f03de000c0cf81b5037a1be4000871700120acc383871b0672100c3df82690e32003c30b81f88007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20660 : (runProg 6 (evenMask 217) (s20660,get4 s20660 0) p20660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h56 h64 h72 h76 h78 h80 h88 h103 h104 h106 h116 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have u39 := (R (R (R (R (R Z5168 u14 14) u56 56) u78 78) u103 103) u120 120)
  have u42 := (R (R (R (R (R Z5174 u14 14) u56 56) u78 78) u106 106) u120 120)
  have good : Claims4 f s20660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6088,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1333 u28 28),Z7248,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u45 Z2332 45),Z3545⟩,⟨⟨(R u1 Z195 1),Z6416,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1489 93),(R (R Z7580 u28 28) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u116 (R u113 Z2602 113) 116),Z3874⟩,⟨⟨(R Z559 u76 76),(R Z6624 u104 104),(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1789 u33 33),Z2959,(R (R (R (R Z5153 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1017,(R Z6861 u104 104),Z1017,Z1017⟩,(R u109 Z2122 109),(R u109 (R u93 Z3151 93) 109),(R (R Z5505 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6150,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1360,(R Z7336 u88 88),Z1360,Z1360⟩,(R u109 Z2409 109),Z3632⟩,⟨⟨(R u72 Z286 72),(R Z6466 u88 88),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1527 93),(R (R Z7644 u88 88) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R u116 Z2675 116) u120 120),(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6752 u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1831,Z3009,Z5194⟩,⟨⟨(R u93 Z1083 93),Z7004,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2212,(R u128 Z3294 128),(R (R Z5713 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6218,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1407,(R (R Z7501 u28 28) u88 88),Z1407,Z1407⟩,(R u49 Z2496 49),Z3708⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z6518 u28 28),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1569 29),(R Z7698 u28 28),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2757 u56 56),(R (R Z5092 u14 14) u78 78)⟩,⟨⟨(R Z907 u17 17),Z6797,(R Z907 u17 17),(R Z907 u17 17)⟩,(R (R Z1920 u97 97) u103 103),Z3041,Z5321⟩,⟨⟨(R Z1147 u88 88),Z7093,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u42 (R u12 Z2255 12) 42),Z3320,Z5974⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6354 u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1463 u76 76),Z7534,(R Z1463 u76 76),(R Z1463 u76 76)⟩,(R u116 (R u113 Z2549 113) 116),Z3811⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6584,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z7769 u104 104),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z2831,(R (R Z5114 u14 14) u78 78)⟩,⟨⟨(R Z962 u17 17),(R (R Z6831 u28 28) u104 104),(R Z962 u17 17),(R Z962 u17 17)⟩,(R Z1976 u104 104),(R u128 (R u116 Z3083 116) 128),Z5405⟩,⟨⟨Z1203,Z7184,Z1203,Z1203⟩,(R u109 Z2314 109),Z3434,Z6030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6114,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1344,(R Z7257 u104 104),Z1344,Z1344⟩,(R u109 Z2357 109),Z3564⟩,⟨⟨(R u65 Z233 65),Z6430,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1493 93),Z7590,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2612 113),Z3879⟩,⟨⟨(R Z563 u76 76),Z6639,(R Z563 u76 76),(R Z563 u76 76)⟩,(R (R Z1813 u97 97) u103 103),Z2976,(R (R Z5163 u14 14) u78 78)⟩,⟨⟨(R u116 Z1024 116),(R Z6909 u104 104),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u42 Z2151 42),(R u128 Z3195 128),(R (R Z5538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6182,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1383 u28 28),Z7357,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2424 109),Z3641⟩,⟨⟨Z300,(R Z6482 u88 88),Z300,Z300⟩,⟨(R u93 Z1533 93),(R Z7655 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R u116 Z2679 116) u120 120),(R (R Z5073 u14 14) u78 78)⟩,⟨⟨(R Z748 u16 16),(R Z6756 u104 104),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u116 Z1847 116),Z3022,(R (R Z5231 u56 56) u120 120)⟩,⟨⟨Z1108,Z7039,Z1108,Z1108⟩,Z2231,(R u128 Z3302 128),(R (R Z5757 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6246 u88 88),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1411,(R Z7505 u88 88),Z1411,Z1411⟩,(R u113 Z2508 113),Z3733⟩,⟨⟨(R u1 Z408 1),Z6534,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1590 93),(R (R Z7709 u28 28) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2777,(R (R Z5099 u14 14) u78 78)⟩,⟨⟨Z926,Z6809,Z926,Z926⟩,Z1940,Z3045,Z5331⟩,⟨⟨Z1158,(R (R Z7120 u28 28) u104 104),Z1158,Z1158⟩,(R u12 Z2262 12),Z3339,(R Z5988 u28 28)⟩⟩,⟨⟨⟨Z141,Z6368,Z141,Z141⟩,⟨(R u29 Z1469 29),(R Z7539 u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2553 113),Z3852⟩,⟨⟨(R u12 Z518 12),Z6592,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1712,(R Z7774 u104 104),Z1712,Z1712⟩,(R (R Z2837 u103 103) u120 120),(R (R Z5125 u14 14) u78 78)⟩,⟨⟨Z971,(R Z6836 u28 28),Z971,Z971⟩,(R u39 Z1987 39),(R u116 Z3092 116),Z5421⟩,⟨⟨Z1254,Z7206,Z1254,Z1254⟩,(R u109 Z2318 109),Z3465,Z6046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6126 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1349,Z7274,Z1349,Z1349⟩,(R u45 (R u39 Z2384 39) 45),Z3575⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z6442,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u93 Z1497 93),(R Z7608 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2617 113),Z3885⟩,⟨⟨(R u12 Z574 12),Z6682,(R u12 Z574 12),(R u12 Z574 12)⟩,Z1818,Z2990,(R (R Z5181 u14 14) u78 78)⟩,⟨⟨(R u116 Z1031 116),(R Z6973 u88 88),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u42 Z2158 42),Z3211,Z5557⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6194,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1392,(R Z7372 u104 104),Z1392,Z1392⟩,(R (R Z2459 u16 16) u64 64),Z3647⟩,⟨⟨(R u72 Z328 72),(R Z6498 u28 28),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1555 29),(R (R Z7664 u88 88) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2708 113),(R (R Z5082 u14 14) u78 78)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z6768 u28 28),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,Z1859,Z3026,Z5298⟩,⟨⟨Z1128,(R Z7083 u88 88),Z1128,Z1128⟩,Z2239,(R u128 (R Z3312 u120 120) 128),(R (R Z5813 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6261 u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1443,(R Z7515 u28 28),Z1443,Z1443⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3758⟩,⟨⟨(R u65 Z446 65),Z6542,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1594 93),Z7734,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2781 u120 120),(R (R Z5103 u14 14) u78 78)⟩,⟨⟨(R Z931 u81 81),(R (R Z6818 u28 28) u88 88),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1960,Z3049,(R (R Z5369 u56 56) u120 120)⟩,⟨⟨Z1192,(R Z7137 u104 104),Z1192,Z1192⟩,(R (R Z2292 u76 76) u106 106),Z3353,Z5996⟩⟩,⟨⟨⟨(R u12 Z161 12),Z6382,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1475 29),(R Z7544 u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2557 113),Z3857⟩,⟨⟨Z531,(R Z6604 u104 104),Z531,Z531⟩,⟨Z1751,(R Z7799 u104 104),Z1751,Z1751⟩,(R u113 Z2921 113),(R (R Z5136 u14 14) u78 78)⟩,⟨⟨(R Z985 u81 81),Z6843,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u39 Z2031 39),(R u128 (R u116 Z3096 116) 128),(R (R Z5460 u56 56) u120 120)⟩,⟨⟨(R u93 Z1287 93),(R Z7216 u28 28),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2322 109),Z3495,(R Z6060 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6138 u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1356,Z7313,Z1356,Z1356⟩,(R u45 Z2395 45),Z3615⟩,⟨⟨(R u72 Z276 72),(R Z6458 u88 88),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1504 29),(R (R (R Z7635 u28 28) u88 88) u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u116 Z2668 116),(R (R Z5059 u14 14) u78 78)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z6738,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,Z1823,Z2999,(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u93 Z1070 93),(R (R Z6984 u28 28) u104 104),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2198,(R u128 Z3242 128),Z5615⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6204 u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1396,(R Z7490 u28 28),Z1396,Z1396⟩,(R u128 (R u80 Z2477 80) 128),Z3680⟩,⟨⟨(R u72 Z334 72),(R Z6506 u28 28),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1565 29),(R Z7690 u28 28),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2726 113),(R (R Z5087 u14 14) u78 78)⟩,⟨⟨Z894,Z6775,Z894,Z894⟩,(R u45 (R u39 Z1873 39) 45),Z3034,(R (R Z5309 u56 56) u120 120)⟩,⟨⟨(R Z1143 u88 88),(R Z7087 u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u42 Z2243 42),(R u128 (R Z3316 u120 120) 128),Z5954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6274,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1452,(R Z7523 u104 104),Z1452,Z1452⟩,(R u49 Z2529 49),Z3763⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R Z6570 u104 104),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7744 u104 104),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u39 Z2803 39),(R (R Z5109 u14 14) u78 78)⟩,⟨⟨Z936,(R Z6822 u88 88),Z936,Z936⟩,(R Z1972 u104 104),(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R Z5386 u56 56) u120 120)⟩,⟨⟨(R Z1197 u88 88),Z7154,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2298 45),Z3375,Z6010⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z6406 u28 28),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1485 93),(R (R Z7570 u88 88) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2588 49),Z3864⟩,⟨⟨Z555,(R Z6616 u104 104),Z555,Z555⟩,(R Z1761 u97 97),(R u113 Z2939 113),(R (R (R (R Z5144 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z990,(R Z6856 u104 104),Z990,Z990⟩,(R (R Z2056 u8 8) u56 56),(R u45 (R u29 Z3121 29) 45),Z5479⟩,⟨⟨(R Z1304 u81 81),(R Z7238 u28 28),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2326 109),Z3503,(R Z6072 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6090,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1335,(R Z7249 u104 104),Z1335,Z1335⟩,(R u45 (R u42 Z2334 42) 45),Z3546⟩,⟨⟨(R u65 Z221 65),(R Z6418 u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1490 93),(R Z7581 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u116 (R u113 Z2603 113) 116),Z3875⟩,⟨⟨(R Z560 u76 76),Z6634,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1799,(R u42 Z2962 42),(R (R Z5154 u14 14) u78 78)⟩,⟨⟨Z1018,Z6864,Z1018,Z1018⟩,(R u109 Z2128 109),Z3158,Z5512⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6154,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1380,(R (R Z7345 u28 28) u104 104),Z1380,Z1380⟩,(R u109 Z2411 109),Z3633⟩,⟨⟨(R u72 Z289 72),(R Z6474 u88 88),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1528 93),(R Z7645 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R u116 Z2676 116) u120 120),(R (R Z5070 u14 14) u78 78)⟩,⟨⟨Z724,(R Z6753 u28 28),Z724,Z724⟩,Z1833,Z3011,Z5198⟩,⟨⟨(R Z1091 u81 81),(R Z7009 u104 104),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2221,(R u128 Z3296 128),(R (R Z5747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6224,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1408,(R Z7502 u88 88),Z1408,Z1408⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3710⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z6520 u28 28),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1580 93),(R (R Z7705 u28 28) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2768,(R (R Z5093 u14 14) u78 78)⟩,⟨⟨Z920,(R Z6798 u104 104),Z920,Z920⟩,Z1924,Z3042,(R (R Z5323 u56 56) u120 120)⟩,⟨⟨Z1148,(R Z7099 u104 104),Z1148,Z1148⟩,(R u42 (R u12 Z2257 12) 42),Z3325,Z5978⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6358 u28 28),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1464 u76 76),Z7535,(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R u116 (R u113 Z2550 113) 116),Z3813⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z6586,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u80 Z1644 80),(R Z7771 u104 104),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z5118 u14 14) u78 78)⟩,⟨⟨Z967,(R Z6832 u28 28),Z967,Z967⟩,(R u39 Z1978 39),(R u116 Z3086 116),Z5407⟩,⟨⟨Z1206,(R Z7203 u88 88),Z1206,Z1206⟩,(R u109 Z2315 109),Z3460,Z6034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1345,(R Z7265 u104 104),Z1345,Z1345⟩,(R u109 Z2358 109),Z3570⟩,⟨⟨(R u65 Z239 65),Z6434,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1494 93),(R Z7597 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2613 113),Z3880⟩,⟨⟨Z564,Z6676,Z564,Z564⟩,(R (R Z1814 u97 97) u103 103),Z2979,(R (R Z5164 u14 14) u78 78)⟩,⟨⟨(R u116 Z1025 116),Z6950,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u42 Z2152 42),(R u128 Z3198 128),(R (R Z5547 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6186 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1388,(R Z7362 u104 104),Z1388,Z1388⟩,Z2435,Z3642⟩,⟨⟨Z314,(R Z6486 u88 88),Z314,Z314⟩,⟨(R u93 Z1535 93),(R (R Z7660 u88 88) u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R u116 Z2680 116) u120 120),(R (R Z5075 u14 14) u78 78)⟩,⟨⟨(R u80 Z755 80),Z6760,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u116 Z1852 116),Z3023,Z5253⟩,⟨⟨Z1111,Z7054,Z1111,Z1111⟩,Z2236,(R u128 Z3303 128),(R (R Z5803 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6250 u28 28),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1412,(R Z7509 u88 88),Z1412,Z1412⟩,(R u113 Z2511 113),Z3735⟩,⟨⟨(R u65 Z434 65),Z6536,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1591 93),(R Z7713 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2778,(R (R Z5100 u14 14) u78 78)⟩,⟨⟨Z927,(R Z6810 u104 104),Z927,Z927⟩,Z1943,Z3046,Z5334⟩,⟨⟨Z1167,Z7128,Z1167,Z1167⟩,Z2273,Z3341,Z5990⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z6370 u104 104),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u29 Z1471 29),(R Z7541 u104 104),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2554 113),Z3854⟩,⟨⟨(R u12 Z519 12),Z6594,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u42 Z1723 42),Z7777,(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z5126 u14 14) u78 78)⟩,⟨⟨Z979,Z6839,Z979,Z979⟩,(R u39 Z1996 39),(R u116 Z3093 116),Z5422⟩,⟨⟨(R u29 Z1255 29),(R Z7207 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2319 109),Z3488,Z6050⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6130,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1353,(R Z7308 u88 88),Z1353,Z1353⟩,(R u45 Z2385 45),Z3591⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z6450 u28 28) u88 88),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u93 Z1499 93),(R Z7609 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u116 Z2662 116),Z3886⟩,⟨⟨(R u12 Z580 12),Z6690,(R u12 Z580 12),(R u12 Z580 12)⟩,Z1819,(R Z2993 u106 106),(R (R (R (R Z5183 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u116 Z1035 116),(R (R Z6974 u88 88) u104 104),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u42 Z2159 42),(R Z3232 u64 64),(R (R Z5573 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6198,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1393,(R Z7373 u104 104),Z1393,Z1393⟩,(R (R Z2460 u16 16) u64 64),Z3649⟩,⟨⟨(R u72 Z329 72),(R Z6500 u28 28),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1556 29),(R (R Z7665 u88 88) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2713 113),(R (R (R (R Z5084 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6770,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R u116 Z1860 116),Z3028,Z5302⟩,⟨⟨Z1139,(R Z7084 u28 28),Z1139,Z1139⟩,Z2240,(R u128 Z3313 128),Z5815⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6262 u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1444,(R Z7517 u28 28),Z1444,Z1444⟩,Z2522,Z3759⟩,⟨⟨(R u65 Z447 65),Z6550,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1595 93),Z7736,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2782 u120 120),(R (R Z5104 u14 14) u78 78)⟩,⟨⟨(R Z932 u81 81),(R Z6819 u88 88),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1968,Z3050,Z5373⟩,⟨⟨Z1193,Z7138,Z1193,Z1193⟩,(R Z2293 u76 76),Z3357,(R Z5998 u104 104)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6386,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1476 29),Z7547,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2558 113),Z3859⟩,⟨⟨Z550,(R Z6610 u104 104),Z550,Z550⟩,⟨Z1754,(R Z7800 u104 104),Z1754,Z1754⟩,(R u113 Z2927 113),(R (R Z5137 u14 14) u78 78)⟩,⟨⟨(R Z986 u81 81),(R Z6848 u104 104),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u39 Z2032 39),(R u128 Z3097 128),Z5464⟩,⟨⟨(R u93 Z1292 93),(R Z7219 u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2323 109),Z3498,Z6062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6140 u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1357,Z7323,Z1357,Z1357⟩,(R u45 (R u39 Z2396 39) 45),Z3616⟩,⟨⟨(R u72 Z277 72),(R Z6460 u88 88),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1505 29),(R (R Z7638 u28 28) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u116 Z2669 116),(R (R Z5062 u14 14) u78 78)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6739,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1825,Z3002,(R (R (R (R Z5189 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u93 Z1076 93),(R Z6987 u28 28),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2199,Z3263,Z5652⟩⟩,⟨⟨⟨Z87,Z6208,Z87,Z87⟩,⟨Z1400,Z7492,Z1400,Z1400⟩,(R u128 (R u80 Z2480 80) 128),Z3689⟩,⟨⟨(R Z352 u103 103),(R Z6508 u28 28),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1566 29),(R Z7692 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2731,(R (R Z5088 u14 14) u78 78)⟩,⟨⟨(R Z904 u17 17),(R Z6794 u88 88),(R Z904 u17 17),(R Z904 u17 17)⟩,(R u109 Z1905 109),Z3035,Z5313⟩,⟨⟨(R Z1144 u88 88),Z7088,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u42 (R u12 Z2246 12) 42),Z3317,Z5958⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6278,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1454,Z7524,Z1454,Z1454⟩,(R u49 Z2530 49),Z3764⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z6572 u104 104),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z7746 u104 104),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u39 Z2807 39),(R (R (R (R Z5111 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R Z957 u17 17),(R Z6825 u88 88),(R Z957 u17 17),(R Z957 u17 17)⟩,(R Z1973 u104 104),(R (R (R Z3078 u28 28) u52 52) u64 64),Z5387⟩,⟨⟨(R Z1198 u88 88),(R Z7176 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2302 45),Z3382,Z6014⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z6408 u28 28),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1486 93),(R Z7571 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2589 49),Z3866⟩,⟨⟨Z556,(R Z6618 u104 104),Z556,Z556⟩,(R (R Z1762 u97 97) u106 106),Z2942,(R (R Z5146 u14 14) u78 78)⟩,⟨⟨Z992,(R Z6858 u104 104),Z992,Z992⟩,Z2083,(R u109 (R u93 Z3141 93) 109),Z5480⟩,⟨⟨Z1307,(R (R Z7240 u28 28) u104 104),Z1307,Z1307⟩,(R u109 Z2328 109),Z3505,Z6074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6092,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1341,Z7250,Z1341,Z1341⟩,(R u45 (R u42 Z2335 42) 45),Z3547⟩,⟨⟨(R u65 Z227 65),(R Z6420 u104 104),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1491 93),(R Z7584 u28 28),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u116 (R u113 Z2604 113) 116),Z3876⟩,⟨⟨(R Z561 u76 76),Z6636,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1800,(R u42 Z2965 42),(R (R Z5156 u14 14) u78 78)⟩,⟨⟨(R u116 Z1019 116),Z6865,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R (R Z2133 u97 97) u106 106),(R Z3181 u64 64),Z5523⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6156,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1381 u28 28),(R Z7346 u28 28),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 Z2420 109),Z3635⟩,⟨⟨Z292,(R Z6478 u88 88),Z292,Z292⟩,⟨(R u93 Z1530 93),(R (R Z7652 u88 88) u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R (R u116 Z2677 116) u120 120),(R (R Z5071 u14 14) u78 78)⟩,⟨⟨(R Z746 u16 16),Z6754,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1836,Z3015,Z5213⟩,⟨⟨Z1095,(R Z7011 u104 104),Z1095,Z1095⟩,Z2223,(R u128 Z3297 128),(R (R Z5748 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6238,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1409,(R Z7503 u88 88),Z1409,Z1409⟩,(R u113 Z2506 113),Z3716⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z6522 u28 28),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1581 93),(R (R Z7707 u28 28) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2769,(R (R Z5096 u14 14) u78 78)⟩,⟨⟨Z921,Z6799,Z921,Z921⟩,Z1936,Z3043,Z5328⟩,⟨⟨Z1154,Z7103,Z1154,Z1154⟩,(R u42 (R u12 Z2258 12) 42),Z3327,(R Z5982 u88 88)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6362,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1465 u76 76),Z7536,(R Z1465 u76 76),(R Z1465 u76 76)⟩,(R u116 (R u113 Z2551 113) 116),Z3823⟩,⟨⟨Z512,Z6588,Z512,Z512⟩,⟨(R u128 Z1645 128),(R Z7772 u104 104),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R Z2835 u120 120),(R (R Z5121 u14 14) u78 78)⟩,⟨⟨Z968,(R Z6834 u28 28),Z968,Z968⟩,(R u39 Z1983 39),(R u116 Z3087 116),(R (R Z5412 u56 56) u120 120)⟩,⟨⟨Z1212,(R Z7204 u28 28),Z1212,Z1212⟩,(R u109 Z2316 109),Z3462,Z6036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6118,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1347,(R Z7267 u104 104),Z1347,Z1347⟩,(R u109 Z2363 109),Z3572⟩,⟨⟨Z244,Z6436,Z244,Z244⟩,⟨(R u93 Z1495 93),Z7598,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2614 113),Z3881⟩,⟨⟨(R u12 Z567 12),Z6678,(R u12 Z567 12),(R u12 Z567 12)⟩,(R Z1815 u97 97),Z2985,(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1029,(R Z6951 u104 104),Z1029,Z1029⟩,(R u42 Z2156 42),(R u128 Z3199 128),(R (R Z5555 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6190 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1390,Z7363,Z1390,Z1390⟩,(R Z2456 u64 64),Z3644⟩,⟨⟨(R u39 Z320 39),(R Z6494 u28 28),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1552 u78 78),(R (R Z7662 u88 88) u104 104),(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2681,(R (R Z5078 u14 14) u78 78)⟩,⟨⟨Z776,Z6766,Z776,Z776⟩,(R u116 Z1854 116),Z3024,(R (R Z5254 u56 56) u120 120)⟩,⟨⟨Z1114,(R Z7060 u104 104),Z1114,Z1114⟩,Z2237,(R u128 Z3309 128),(R (R Z5811 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6254,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1440,(R Z7513 u28 28),Z1440,Z1440⟩,(R u113 Z2512 113),Z3741⟩,⟨⟨(R u65 Z440 65),(R Z6538 u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1592 93),(R Z7724 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2779,(R (R Z5101 u14 14) u78 78)⟩,⟨⟨Z928,Z6811,Z928,Z928⟩,Z1946,Z3047,Z5339⟩,⟨⟨Z1172,(R Z7129 u104 104),Z1172,Z1172⟩,(R (R Z2290 u76 76) u106 106),Z3351,Z5992⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z6372 u104 104),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u29 Z1472 29),(R Z7542 u104 104),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2555 113),Z3855⟩,⟨⟨(R u12 Z522 12),Z6596,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1735 u33 33),Z7778,(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2893,(R (R Z5132 u14 14) u78 78)⟩,⟨⟨Z980,(R Z6840 u104 104),Z980,Z980⟩,(R u39 Z1998 39),Z3094,(R (R Z5450 u56 56) u120 120)⟩,⟨⟨(R u93 Z1281 93),Z7208,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2320 109),Z3489,(R Z6054 u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6134,Z35,Z35⟩,⟨Z1354,Z7311,Z1354,Z1354⟩,(R u45 Z2386 45),Z3613⟩,⟨⟨(R Z270 u8 8),(R (R Z6452 u28 28) u88 88),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1501 29),(R Z7610 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u116 Z2663 116),(R (R Z5057 u14 14) u78 78)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z6696,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,Z1820,Z2994,(R (R Z5186 u14 14) u78 78)⟩,⟨⟨(R Z1036 u88 88),(R Z6975 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2189,(R Z3234 u64 64),(R (R Z5581 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6200,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1394,(R Z7374 u104 104),Z1394,Z1394⟩,(R (R Z2461 u16 16) u64 64),Z3651⟩,⟨⟨(R u72 Z331 72),(R (R Z6502 u28 28) u104 104),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1557 29),(R Z7668 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2714 113),(R (R Z5085 u14 14) u78 78)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z6771 u104 104),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,(R u116 Z1864 116),Z3029,(R (R Z5307 u56 56) u120 120)⟩,⟨⟨Z1140,Z7085,Z1140,Z1140⟩,Z2241,(R u128 (R Z3314 u120 120) 128),(R (R Z5857 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6263 u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1446,(R Z7518 u28 28),Z1446,Z1446⟩,(R u49 Z2527 49),Z3760⟩,⟨⟨Z455,Z6554,Z455,Z455⟩,⟨Z1604,(R Z7741 u104 104),Z1604,Z1604⟩,(R Z2783 u120 120),(R (R Z5105 u14 14) u78 78)⟩,⟨⟨(R Z933 u81 81),(R Z6820 u88 88),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1969,Z3051,Z5376⟩,⟨⟨(R Z1195 u88 88),(R Z7145 u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R (R Z2294 u76 76) u106 106),Z3359,(R Z6000 u104 104)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z6394,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u29 Z1483 29),Z7549,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2575,Z3860⟩,⟨⟨Z551,(R Z6612 u104 104),Z551,Z551⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z7801 u104 104),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u113 Z2933 113),(R (R Z5139 u14 14) u78 78)⟩,⟨⟨(R Z988 u81 81),Z6849,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u39 Z2035 39),(R u116 Z3098 116),(R (R Z5477 u56 56) u120 120)⟩,⟨⟨(R u93 Z1293 93),(R (R Z7230 u88 88) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2324 109),Z3500,Z6066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6142,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1358,(R Z7324 u104 104),Z1358,Z1358⟩,(R u45 (R u39 Z2397 39) 45),Z3618⟩,⟨⟨Z283,(R (R Z6462 u88 88) u104 104),Z283,Z283⟩,⟨(R u29 Z1507 29),(R (R Z7639 u28 28) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u116 Z2670 116),(R (R Z5064 u14 14) u78 78)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6740 u104 104),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1827,Z3005,(R (R Z5191 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),Z6994,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2209,(R u128 Z3291 128),(R (R Z5676 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z6214,Z88,Z88⟩,⟨Z1403,(R Z7493 u104 104),Z1403,Z1403⟩,(R u49 Z2490 49),Z3690⟩,⟨⟨(R u72 Z380 72),(R Z6514 u28 28),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1567 29),(R Z7694 u28 28),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2734,(R (R Z5089 u14 14) u78 78)⟩,⟨⟨(R Z905 u17 17),(R Z6795 u28 28),(R Z905 u17 17),(R Z905 u17 17)⟩,(R u109 Z1906 109),Z3037,Z5317⟩,⟨⟨(R Z1145 u88 88),Z7091,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u12 Z2249 12),Z3318,Z5962⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6286,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1460 u76 76),(R Z7531 u104 104),(R Z1460 u76 76),(R Z1460 u76 76)⟩,(R u49 Z2531 49),Z3765⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z6574,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1630 u16 16) u64 64),Z7749,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R Z2809 u56 56),(R (R Z5112 u14 14) u78 78)⟩,⟨⟨(R Z959 u17 17),(R Z6829 u28 28),(R Z959 u17 17),(R Z959 u17 17)⟩,(R Z1974 u104 104),(R u116 Z3080 116),Z5388⟩,⟨⟨(R Z1199 u88 88),(R Z7177 u28 28),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2312 45),Z3384,Z6016⟩⟩,⟨⟨⟨(R u72 Z186 72),Z6410,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1487 93),(R Z7574 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2590 49),Z3868⟩,⟨⟨Z557,(R Z6620 u104 104),Z557,Z557⟩,(R (R Z1763 u97 97) u106 106),Z2946,(R (R Z5147 u14 14) u78 78)⟩,⟨⟨Z995,(R Z6859 u104 104),Z995,Z995⟩,(R u45 (R u42 Z2084 42) 45),(R u109 (R u93 Z3147 93) 109),(R (R Z5495 u56 56) u120 120)⟩,⟨⟨Z1327,(R Z7241 u28 28),Z1327,Z1327⟩,(R u45 (R u42 Z2330 42) 45),Z3506,Z6082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6106,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1342,Z7252,Z1342,Z1342⟩,(R u45 Z2337 45),Z3550⟩,⟨⟨(R u65 Z232 65),Z6422,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1492 93),(R Z7589 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u116 (R u113 Z2605 113) 116),Z3878⟩,⟨⟨(R Z562 u76 76),Z6638,(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R Z1812 u97 97) u103 103),Z2973,(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z1023,Z6887,Z1023,Z1023⟩,(R u42 Z2150 42),(R Z3182 u64 64),Z5526⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6178,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1382 u28 28),(R Z7354 u104 104),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2421 109),Z3639⟩,⟨⟨(R Z298 u78 78),(R Z6480 u88 88),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1531 93),(R Z7653 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u116 Z2678 116),(R (R Z5072 u14 14) u78 78)⟩,⟨⟨(R Z747 u16 16),Z6755,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1846,Z3018,(R (R Z5218 u56 56) u120 120)⟩,⟨⟨Z1107,Z7017,Z1107,Z1107⟩,Z2224,(R u128 Z3300 128),(R (R Z5749 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6242,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1410,(R (R Z7504 u88 88) u104 104),Z1410,Z1410⟩,(R u113 Z2507 113),Z3719⟩,⟨⟨Z406,(R Z6528 u28 28),Z406,Z406⟩,⟨(R u93 Z1583 93),(R (R Z7708 u28 28) u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2770,(R (R (R (R Z5098 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z923,(R Z6807 u28 28),Z923,Z923⟩,Z1937,Z3044,Z5330⟩,⟨⟨Z1155,(R (R Z7110 u88 88) u104 104),Z1155,Z1155⟩,(R u12 Z2261 12),Z3333,(R Z5986 u28 28)⟩⟩,⟨⟨⟨Z139,Z6366,Z139,Z139⟩,⟨(R u29 Z1468 29),Z7537,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u116 (R u113 Z2552 113) 116),Z3825⟩,⟨⟨(R u12 Z513 12),Z6590,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z7773 u104 104),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R (R Z2836 u103 103) u120 120),(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z969,(R Z6835 u28 28),Z969,Z969⟩,(R u39 Z1984 39),(R u128 (R u116 Z3089 116) 128),(R (R Z5413 u56 56) u120 120)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z7205,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u109 Z2317 109),Z3463,Z6038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6122 u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1348,(R Z7270 u104 104),Z1348,Z1348⟩,(R u45 Z2383 45),Z3574⟩,⟨⟨Z247,Z6438,Z247,Z247⟩,⟨(R u93 Z1496 93),(R Z7605 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2616 113),Z3883⟩,⟨⟨(R u12 Z569 12),Z6680,(R u12 Z569 12),(R u12 Z569 12)⟩,(R (R Z1817 u97 97) u103 103),Z2987,(R (R Z5180 u14 14) u78 78)⟩,⟨⟨(R u116 Z1030 116),Z6952,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u42 Z2157 42),Z3209,Z5556⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6192 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1391,(R Z7370 u104 104),Z1391,Z1391⟩,(R (R Z2458 u16 16) u64 64),Z3645⟩,⟨⟨(R Z321 u8 8),(R Z6496 u28 28),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1554 29),(R (R Z7663 u88 88) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2682 49),(R (R Z5079 u14 14) u78 78)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z6767 u88 88),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u116 Z1858 116),Z3025,(R (R Z5281 u56 56) u120 120)⟩,⟨⟨Z1127,Z7082,Z1127,Z1127⟩,Z2238,(R u128 (R Z3311 u120 120) 128),(R (R Z5812 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6258,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1441,(R (R Z7514 u28 28) u104 104),Z1441,Z1441⟩,(R u113 Z2515 113),Z3756⟩,⟨⟨(R u65 Z441 65),(R Z6540 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1593 93),(R Z7733 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2780,(R (R Z5102 u14 14) u78 78)⟩,⟨⟨Z929,Z6814,Z929,Z929⟩,Z1957,Z3048,Z5357⟩,⟨⟨Z1187,Z7130,Z1187,Z1187⟩,(R (R Z2291 u76 76) u106 106),Z3352,Z5994⟩⟩,⟨⟨⟨(R u12 Z156 12),Z6374,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u29 Z1473 29),(R Z7543 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2556 113),Z3856⟩,⟨⟨Z524,(R Z6602 u104 104),Z524,Z524⟩,⟨Z1750,(R Z7798 u104 104),Z1750,Z1750⟩,(R u49 Z2895 49),(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R Z984 u81 81),Z6841,(R Z984 u81 81),(R Z984 u81 81)⟩,(R u39 Z2001 39),(R u128 (R u116 Z3095 116) 128),Z5455⟩,⟨⟨(R u93 Z1286 93),Z7212,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2321 109),Z3491,(R Z6058 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6136,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1355,(R Z7312 u104 104),Z1355,Z1355⟩,(R u45 Z2394 45),Z3614⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z6454 u88 88),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1502 29),(R (R Z7634 u28 28) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u116 Z2664 116),(R (R Z5058 u14 14) u78 78)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z6723 u104 104),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,Z1822,(R Z2996 u106 106),(R (R (R (R Z5187 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u29 Z1044 29),(R Z6982 u28 28),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2197,(R Z3235 u64 64),Z5588⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6202 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1395,(R Z7375 u104 104),Z1395,Z1395⟩,(R u128 (R u80 Z2471 80) 128),Z3672⟩,⟨⟨(R u72 Z332 72),(R (R Z6504 u28 28) u104 104),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1564 29),(R (R Z7689 u28 28) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2719 113),(R (R Z5086 u14 14) u78 78)⟩,⟨⟨Z883,Z6772,Z883,Z883⟩,(R Z1866 u104 104),Z3032,(R (R Z5308 u56 56) u120 120)⟩,⟨⟨(R Z1142 u88 88),Z7086,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2242,(R u128 (R Z3315 u120 120) 128),(R (R Z5859 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6267,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1448,Z7522,Z1448,Z1448⟩,(R u49 Z2528 49),Z3762⟩,⟨⟨Z459,Z6556,Z459,Z459⟩,⟨Z1606,(R Z7743 u104 104),Z1606,Z1606⟩,Z2787,(R (R Z5106 u14 14) u78 78)⟩,⟨⟨(R Z934 u81 81),(R (R Z6821 u88 88) u104 104),(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1971 u104 104),Z3052,(R (R Z5378 u56 56) u120 120)⟩,⟨⟨(R Z1196 u88 88),(R Z7148 u104 104),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2297 45),Z3373,Z6002⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z6402 u88 88),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1484 93),(R (R Z7567 u28 28) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2587 49),Z3861⟩,⟨⟨Z554,(R Z6614 u104 104),Z554,Z554⟩,(R (R Z1760 u97 97) u106 106),(R u113 Z2934 113),(R (R Z5142 u14 14) u78 78)⟩,⟨⟨Z989,Z6851,Z989,Z989⟩,Z2041,(R u45 (R u29 Z3115 29) 45),Z5478⟩,⟨⟨(R u93 Z1299 93),(R Z7231 u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2325 109),Z3501,(R Z6070 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6143,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1359,(R (R Z7335 u88 88) u104 104),Z1359,Z1359⟩,(R u45 Z2398 45),Z3619⟩,⟨⟨(R u72 Z285 72),(R (R Z6464 u88 88) u104 104),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1509 29),(R Z7643 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u116 Z2674 116),(R (R Z5067 u14 14) u78 78)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6741,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1829,Z3006,(R (R Z5192 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),Z7002,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2211,(R u128 Z3293 128),Z5693⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6216,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1406,Z7494,Z1406,Z1406⟩,(R u49 Z2495 49),Z3691⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z6516 u28 28),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1568 29),(R (R Z7697 u28 28) u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2754,(R (R Z5090 u14 14) u78 78)⟩,⟨⟨(R Z906 u17 17),Z6796,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u109 Z1917 109),Z3038,Z5318⟩,⟨⟨Z1146,Z7092,Z1146,Z1146⟩,(R u42 Z2254 42),Z3319,Z5966⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6350,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1462 u76 76),Z7532,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u49 Z2532 49),Z3767⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z6582,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z7750,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2828,(R (R Z5113 u14 14) u78 78)⟩,⟨⟨(R Z960 u17 17),(R Z6830 u28 28),(R Z960 u17 17),(R Z960 u17 17)⟩,Z1975,Z3082,(R (R Z5404 u56 56) u120 120)⟩,⟨⟨Z1200,(R Z7180 u104 104),Z1200,Z1200⟩,(R u109 Z2313 109),Z3385,Z6022⟩⟩,⟨⟨⟨(R Z191 u76 76),Z6414,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1488 93),(R Z7579 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2591 49),Z3873⟩,⟨⟨Z558,(R Z6622 u104 104),Z558,Z558⟩,Z1765,(R u42 Z2958 42),(R (R Z5148 u14 14) u78 78)⟩,⟨⟨Z1001,(R Z6860 u104 104),Z1001,Z1001⟩,(R u109 Z2121 109),(R u109 (R u93 Z3150 93) 109),(R (R Z5503 u56 56) u120 120)⟩,⟨⟨(R Z1330 u28 28),(R Z7243 u28 28),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u45 Z2331 45),Z3542,Z6086⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20660 ok20660)
