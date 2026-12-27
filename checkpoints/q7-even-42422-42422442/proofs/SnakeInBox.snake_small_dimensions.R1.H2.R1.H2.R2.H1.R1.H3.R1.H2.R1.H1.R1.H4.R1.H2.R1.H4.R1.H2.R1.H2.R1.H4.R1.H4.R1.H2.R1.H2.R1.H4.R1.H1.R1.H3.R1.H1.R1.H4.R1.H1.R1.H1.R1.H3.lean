import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s33200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 118760544796742) (lf 57349)) (node (lf 56628540203047) (lf 918821190502694928) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 8855401020266358947884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 1130537660177088582) (lf 7986798631) (lf 7986798631))) (node (node (lf 1122313) (lf 774708756574732316) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 131948912214032) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 9298239976024551850036) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 7305793433487435923464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361898509) (lf 810742501865848876) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322458773) (lf 9372026939125384740892) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 1135039055815114836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329169461) (lf 828740402130911246) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221203) (lf 1008918477656555596) (lf 221203) (lf 221203)) (node (lf 1564843) (lf 1144009971319816232) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 1130504671606538262) (lf 1826975) (lf 1826975)) (node (lf 16980549869) (lf 1044931881579905060) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1335435) (lf 3211631) (lf 1071986465498316908) (lf 1335435)) (node (lf 31338833174537) (lf 138546786926608) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 9371765740242601426990) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 1130534363923857512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 1080953531236483100) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 783712100156768284) (lf 105015240155279) (lf 105015240155279)) (node (lf 122059348295822) (lf 1135007169977679926) (lf 122059348295822) (lf 122059348295822)) (node (lf 13503521126143666995246) (lf 9076861008551869251592) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161436819) (lf 1008901984982138926) (lf 14161436819) (lf 14161436819)) (node (lf 2287648496959042666518) (lf 7379481342685233922078) (lf 2287648496959042666518) (lf 2287648496959042666518)) (node (lf 4501428942933141831706) (lf 1130480481410842632) (lf 4501428942933141831706) (lf 4501428942933141831706)) (node (lf 69826975162423) (lf 118759068172308) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8117414155484147122316) (lf 131954482479188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 1080973869248479272) (lf 8389107765) (lf 8389107765)) (node (lf 942187) (lf 1130537657895387172) (lf 942187) (lf 942187)) (node (lf 2089201) (lf 891802891542118436) (lf 2089201) (lf 2089201)))) (node (node (node (lf 10000343173) (lf 89620666875920) (lf 8781695115361749106744) (lf 10000343173)) (node (lf 11611234443) (lf 1008901980485435408) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 8265105211006091182126) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 666607517010395144) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 918821190502998046) (lf 95118293049483) (lf 95118293049483)) (node (lf 16107577518) (lf 7527055294175667142684) (lf 16107577518) (lf 16107577518)) (node (lf 12396644407632368042000) (lf 1080973869248577608) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856946281) (lf 792724803277864972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 98966516703364) (lf 1135006073083625524) (lf 98966516703364) (lf 98966516703364)) (node (lf 135802505322663) (lf 900806792530427934) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 1044920334828765192) (lf 6510321749) (lf 6510321749)) (node (lf 140204310323383) (lf 8707601875600417259542) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15033680028) (lf 1144031966183538774) (lf 15033680028) (lf 15033680028)) (node (lf 4228309023) (lf 1144037459110920232) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 138001864065092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 8781695104366632828964) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 13086916624) (lf 1062968272603676742) (lf 2617368583)) (node (lf 95119232770189) (lf 1080963973643681808) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 9371846808334429126708) (lf 1663115) (lf 1663115)) (node (lf 68726792233005) (lf 8560036922513145774088) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 109955995164712) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 9371846795140289593372) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 8855401037858544992332) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175177905) (lf 6789140487533087719438) (lf 16175177905) (lf 16175177905))) (node (node (lf 819742003734659206) (lf 918844288233209928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825639465) (lf 9298122870339612098590) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232406172) (lf 1130533258238197772) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1908921) (lf 1098997066401480726) (lf 1908921) (lf 1908921))) (node (node (lf 88255274414891845003001860) (lf 1144052852273938499) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 8264961094718503436332) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1130533261190987832) (lf 16443613413) (lf 16443613413)) (node (lf 3195179) (lf 1044953871946678310) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548871) (lf 3228003) (lf 127555160834128) (lf 548871)) (node (lf 88859811120685952352403462) (lf 1080950779503951888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 9298167914032467279916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 16846094416) (lf 15638257863) (lf 15638257863))) (node (node (lf 4899086345) (lf 810733699330375708) (lf 4899086345) (lf 4899086345)) (node (lf 34637770711055) (lf 1080981565829988368) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464516) (lf 7896107283534492270646) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368016167084) (lf 8707745983091911983112) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43981606076428) (lf 963864889196724268) (lf 43981606076428) (lf 43981606076428)) (node (lf 9002839869819446395028) (lf 918821190502776862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 9298167937122211463254) (lf 15101272279) (lf 15101272279)) (node (lf 16443662517) (lf 6051207677487115059220) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269907) (lf 1080976068271767619) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 963869282075574312) (lf 1466523) (lf 1466523)) (node (lf 53332622934096) (lf 1130531059885998102) (lf 53332622934096) (lf 53332622934096)) (node (lf 69826975227999) (lf 7231952429390097743908) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1089541) (lf 3195253) (lf 972885284000137272) (lf 1089541)) (node (lf 57728185999397) (lf 819749693805658128) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 8855337970971087274030) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960348811304) (lf 1130537662727225452) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7453250302387237781643) (lf 1135014318951071772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 1134992876326158364) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770662473870) (lf 9298122883533751631926) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192058031) (lf 6051198665889813790732) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004465171) (lf 1135002774548742190) (lf 29139004465171) (lf 29139004465171)) (node (lf 4353710855362368028694) (lf 8264925058224903012382) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 2056413) (lf 738675560167014408) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 972885281584218132) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 423372451913875470) (lf 139648916504660) (lf 423372451913875470) (lf 423372451913875470)) (node (lf 12685058221) (lf 963882476215304232) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1130511269750145062) (lf 1990885) (lf 1990885)) (node (lf 1974497) (lf 8781541981979301953572) (lf 1974497) (lf 1974497)))) (node (node (node (lf 11074117765) (lf 10939072528) (lf 972886384317087812) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 918833285130780688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 8855446057362144362542) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 972859992011096072) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093893) (lf 963859941058854942) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691405331) (lf 7379508363183486566428) (lf 3691405331) (lf 3691405331)) (node (lf 5704933395) (lf 8855446071655795523656) (lf 5704933395) (lf 5704933395)) (node (lf 62129789829224) (lf 118759068106764) (lf 62129789829224) (lf 62129789829224))) (node (node (lf 3691241495) (lf 100066497560630) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925142) (lf 918821191039942686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 1130537656016338952) (lf 6241820749) (lf 6241820749)) (node (lf 16577896665) (lf 828759098526203926) (lf 16577896665) (lf 16577896665))) (node (node (lf 303139) (lf 1135030259721961507) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 7527055302971760164908) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 14496956571) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 96768163971110) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 123156241842192) (lf 129756868477008) (lf 4765048839)) (node (lf 97318390243469) (lf 1008916274136809488) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 8855355988668131672116) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 96766150705160) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961448974183116652550) (lf 112163272884264) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4279914871868140961812) (lf 9371864809538799108124) (lf 4279914871868140961812) (lf 4279914871868140961812)) (node (lf 122610110881991) (lf 9298167931624653324364) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896947) (lf 972867688995258382) (lf 7986896947) (lf 7986896947))) (node (node (lf 963870386419851398) (lf 1008916278633300040) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499755) (lf 9371954882630858309662) (lf 499755) (lf 499755)) (node (lf 6510338079) (lf 1130511268139532302) (lf 6510338079) (lf 6510338079)) (node (lf 2056315) (lf 6789149506826970382372) (lf 2056315) (lf 2056315))) (node (node (lf 125905692565637) (lf 783712100156669968) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 8265042159511796252716) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 118760409694235) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 101166881570872) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 135251742343248) (lf 1204357)) (node (lf 819750800901554310) (lf 95660598951952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512007) (lf 9372080991117006307372) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 138005084799056) (lf 16040911015) (lf 16040911015))) (node (node (lf 9195012228) (lf 918823944650850332) (lf 9195012228) (lf 9195012228)) (node (lf 495421800352890894) (lf 1135030259721961488) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 8707854107422429315212) (lf 9371846809433940754486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 118756383260680) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1543675923) (lf 1135014320024813612) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 1134993975837786142) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 9372081014206750490710) (lf 778333) (lf 778333)) (node (lf 16443547829) (lf 7231862348601457147924) (lf 16443547829) (lf 16443547829))) (node (node (lf 414364153013288980) (lf 1144026463994478659) (lf 414364153013288980) (lf 414364153013288980)) (node (lf 2056347) (lf 918834384642424872) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 138000521789476) (lf 1843423) (lf 1843423)) (node (lf 572024230268092478) (lf 8560118002699601379364) (lf 572024230268092478) (lf 572024230268092478)))) (node (node (node (lf 4630585349) (lf 3211639) (lf 118759604486200) (lf 4630585349)) (node (lf 468405150323884040) (lf 963864884028997648) (lf 468405150323884040) (lf 468405150323884040)) (node (lf 44535120437257) (lf 8265060175009817395246) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 1130538762238869612) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740152582149) (lf 89620801191966) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781442908838841073806) (lf 7527046286976412385308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 9298239977124063477814) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 6789140486433576091660) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004465157) (lf 918833290969448500) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091751) (lf 7527082316872943042590) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826971) (lf 96766150270984) (lf 1826971) (lf 1826971)) (node (lf 17114783975) (lf 8707908119275567382548) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819095695) (lf 1008923977362178134) (lf 12819095695) (lf 12819095695)) (node (lf 16980091053) (lf 1144026463994478632) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 1044926383417786406) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 1062939679261327396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 98966985670672) (lf 1062957271447371844) (lf 13221798021)) (node (lf 270240719472721932) (lf 1080962874132037648) (lf 270240719472721932) (lf 270240719472721932)) (node (lf 1044945627757707400) (lf 9372080992216517935150) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478797) (lf 6789140484234552836104) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918820095354028164) (lf 1080953531370700830) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12148170899) (lf 7379517370382741323804) (lf 12148170899) (lf 12148170899)) (node (lf 1089988771729391762) (lf 9372026963314640552008) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507192107241) (lf 972878683977482252) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447049751) (lf 1008913531129298998) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 9371864810638310735902) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 138000521592844) (lf 6241755165) (lf 6241755165)) (node (lf 2023609) (lf 828744800177422358) (lf 2023609) (lf 2023609))) (node (node (lf 1351843) (lf 1144037461594194016) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 8855220876281263800364) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 138004682637422) (lf 7315693605) (lf 7315693605)) (node (lf 3326223) (lf 1098975077242667046) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355786375) (lf 131954482479120) (lf 1062977069904658536) (lf 13355786375)) (node (lf 103915460010125) (lf 112155823800336) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625501773) (lf 1080962874132299828) (lf 59929625501773) (lf 59929625501773)) (node (lf 130307900154029) (lf 1098975075229401096) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671480971) (lf 123156241842216) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 1144000075715477532) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 9372081008709192351820) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 9076536752677232869390) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825377289) (lf 1135017065582231619) (lf 3825377289) (lf 3825377289)) (node (lf 352283) (lf 918828887084204072) (lf 352283) (lf 352283)) (node (lf 15101321431) (lf 1130504671472320532) (lf 15101321431) (lf 15101321431)) (node (lf 2089211) (lf 972868789983297572) (lf 2089211) (lf 2089211))) (node (node (lf 1026915284114751620) (lf 1008892084880637968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 8265060173910305767468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1130534361507938372) (lf 7449944167) (lf 7449944167)) (node (lf 3293509) (lf 1071957878195994680) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 134154915545204) (lf 1204359)) (node (lf 8486322024707295297670) (lf 5637472272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 8855247898978539700270) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 138004548747372) (lf 1908841) (lf 1908841))) (node (node (lf 13422895238) (lf 963856087935901724) (lf 13422895238) (lf 13422895238)) (node (lf 131403519221931) (lf 1144052852273938448) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040681615) (lf 8855355989767643299894) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574767) (lf 1098953083654373384) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 918829992434565166) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 774706002963824670) (lf 65424633258023) (lf 65424633258023)) (node (lf 778323) (lf 9372081028500401651824) (lf 778323) (lf 778323)) (node (lf 69826975260759) (lf 8707601874500905631764) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14832345237) (lf 123151745450051) (lf 14832345237) (lf 14832345237)) (node (lf 499741) (lf 918844280247222312) (lf 499741) (lf 499741)) (node (lf 843877) (lf 138003206144036) (lf 843877) (lf 843877)) (node (lf 17114718431) (lf 972885282657959972) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 2483200005) (lf 3342711) (lf 1044953873154637880) (lf 2483200005)) (node (lf 3020251147) (lf 1144008871808172048) (lf 3020251147) (lf 3020251147)) (node (lf 119310502125765) (lf 1008901980485746734) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110461640) (lf 792711608869699592) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 819744752982736926) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 8855211860285916020764) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750363153) (lf 8855355999663247949896) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 972867688861040652) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733704834072708) (lf 1008905283517022260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 7527091324072197799966) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056395) (lf 1130512367248523272) (lf 2056395) (lf 2056395)) (node (lf 16577781943) (lf 7305649325995941199894) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100797085) (lf 1135024764781297750) (lf 15100797085) (lf 15100797085)) (node (lf 516143) (lf 1008923970718318632) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1130538757541249062) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 1044953871812460580) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 112155286855696) (lf 118760544010310) (lf 1543577607)) (node (lf 486421748125040652) (lf 918834384642424848) (lf 486421748125040652) (lf 486421748125040652)) (node (lf 1679563) (lf 7527172400960118521908) (lf 1679563) (lf 1679563)) (node (lf 68727060930605) (lf 792724803009429512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 1144003926154002462) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 7896107269240841109532) (lf 16308920467) (lf 16308920467)) (node (lf 414377900465750036) (lf 1080976068271833164) (lf 414377900465750036) (lf 414377900465750036)) (node (lf 132507192074417) (lf 9076861010750892507148) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615985488007) (lf 1135007172595253302) (lf 100615985488007) (lf 100615985488007)) (node (lf 466999) (lf 1134993975838146590) (lf 466999) (lf 466999)) (node (lf 15101304989) (lf 137998105182220) (lf 15101304989) (lf 15101304989)) (node (lf 2007257) (lf 1044917583902015510) (lf 2007257) (lf 2007257))) (node (node (lf 1351717) (lf 1144046257687216240) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 8855247897879028072492) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1130512370469748792) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 8560118003799113007142) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 139646432993296) (lf 9076861061328427384936) (lf 11208417415)) (node (lf 8707655931444491223180) (lf 1135019264605519888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 3984911095072614334532) (lf 9371909858729212428340) (lf 3984911095072614334532) (lf 3984911095072614334532)) (node (lf 139104396091597) (lf 828737103596027912) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745222791) (lf 131952334995496) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447573) (lf 9371909845535072895004) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1144031961552699476) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415253) (lf 96766553358350) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3758276616) (lf 112155823800387) (lf 3758276616) (lf 3758276616)) (node (lf 1548459) (lf 1144008871808172072) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 1130531059751780372) (lf 1827031) (lf 1827031)) (node (lf 563017031416119356) (lf 882802294994272292) (lf 563017031416119356) (lf 563017031416119356))) (node (node (lf 30239724216359) (lf 86864103194640) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311429) (lf 1080958476085788716) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986864231) (lf 138003206422598) (lf 7986864231) (lf 7986864231)) (node (lf 3293511) (lf 107763951337540) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 1044943977013116998) (lf 90117)) (node (lf 88859811120685952419553314) (lf 86867055984656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1026932878448541828) (lf 9298122878036193493036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 1130538759688732742) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140924423) (lf 774704902311346204) (lf 1140924423) (lf 1140924423)) (node (lf 25841409253391) (lf 138546787287056) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 9372026952319524274228) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 882780299124572168) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898505) (lf 819749701120606252) (lf 44531361898505) (lf 44531361898505)) (node (lf 6936804533563976614036) (lf 9372080982320913285148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 1144046255204073556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936101522781798452) (lf 972878684111699982) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 221195) (lf 1008918473160097859) (lf 221195) (lf 221195)) (node (lf 1564827) (lf 819754091852234792) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 1130511268676403222) (lf 17114587295) (lf 17114587295)) (node (lf 139104664527037) (lf 1071953479344177188) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597579) (lf 3244399) (lf 1108015262517346412) (lf 1597579)) (node (lf 57728185999399) (lf 139646432772112) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 7527172397661583638574) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040680) (lf 1130537662458789992) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624254603) (lf 1080949679992627228) (lf 13624254603) (lf 13624254603)) (node (lf 131404458762415) (lf 918820090991149084) (lf 131404458762415) (lf 131404458762415)) (node (lf 130855441318030) (lf 1144014369366638646) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194347) (lf 6051171644292049518604) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 1008901980485607470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4353710855362368127014) (lf 7527055295275178770462) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 1827037) (lf 1130481580922486792) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 1044931880506163220) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 138549404860500) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 1135017065582231592) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 1130538757407031332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089185) (lf 972886382169604132) (lf 2089185) (lf 2089185)))) (node (node (node (lf 11074084997) (lf 85766403489808) (lf 8781713129760258621496) (lf 11074084997)) (node (lf 15772000427) (lf 1080959575597105168) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 8855401021365870575662) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 972858892499451912) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093899) (lf 918841536971112478) (lf 112710479093899) (lf 112710479093899)) (node (lf 16107577516) (lf 7895990175650529263644) (lf 16107577516) (lf 16107577516)) (node (lf 12396716465226405969936) (lf 1135017065582329928) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856946257) (lf 7231871351402665394188) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 1144013272338382900) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 8265042151815214858270) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 1130531058946473992) (lf 6510321741) (lf 6510321741)) (node (lf 140204310192311) (lf 792724803948953622) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1835166) (lf 1080987066810892384) (lf 1835166) (lf 1835166)) (node (lf 8523341879) (lf 1135039055815114792) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 138001998282822) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 9003056033251550101540) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 117653515821072) (lf 1098997069622706246) (lf 4764852231)) (node (lf 130303739125925) (lf 1135007169977434128) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 918833285667848244) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630630988) (lf 828759097586679816) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 25840603750411) (lf 109964249595944) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638464533) (lf 7896125283639350624284) (lf 31339638464533) (lf 31339638464533)) (node (lf 423386199232135190) (lf 9298122895628379537484) (lf 423386199232135190) (lf 423386199232135190)) (node (lf 16175145137) (lf 7231862345302922264590) (lf 16175145137) (lf 16175145137))) (node (node (lf 963857191810515078) (lf 109956800512067) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 466985) (lf 9371909846634584522782) (lf 466985) (lf 466985)) (node (lf 1826911) (lf 1130537656284774412) (lf 1826911) (lf 1826911)) (node (lf 1777849) (lf 8707908120375079010326) (lf 1777849) (lf 1777849))) (node (node (lf 88255274414894044026257412) (lf 1144052856904466556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 8855256905078282829868) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1130537659237564472) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 9076861025044543668262) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 129754184122448) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1134993975837704208) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 9371954890327439704108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 138004279394384) (lf 15638257831) (lf 15638257831))) (node (node (lf 40134926016521) (lf 900805692213190684) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049777679) (lf 1135024762163740688) (lf 61026049777679) (lf 61026049777679)) (node (lf 990904631520952460) (lf 8265042165009354391606) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855504637150434525356) (lf 891787498379329544) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43981606076424) (lf 1008900885470511148) (lf 43981606076424) (lf 43981606076424)) (node (lf 9002857884217955877012) (lf 86867056066590) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 9371954913417183887446) (lf 14564384969) (lf 14564384969)) (node (lf 139104664576181) (lf 675621313334919188) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269899) (lf 1080976073842098252) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 1008905279020367912) (lf 2056371) (lf 2056371)) (node (lf 6510329936) (lf 1130533258909286422) (lf 6510329936) (lf 6510329936)) (node (lf 69826975227967) (lf 7305739405685070168100) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 872488965) (lf 3277173) (lf 8560172056890246201400) (lf 872488965)) (node (lf 57727112224777) (lf 900814488306286608) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 9298059828740921819182) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960214593576) (lf 1108015258624950299) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1155085) (lf 1144003926019784732) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1144000075715117084) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 8855446061760190873654) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 6051207673089068548108) (lf 17114734831) (lf 17114734831))) (node (node (lf 3557007381) (lf 1135014320159031342) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957927) (lf 9371729702649489375262) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 1130493675550572552) (lf 1827027) (lf 1827027)) (node (lf 17114783987) (lf 118757188567060) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546511) (lf 139646433132611) (lf 10671546511) (lf 10671546511)) (node (lf 12685058205) (lf 1008918473160097832) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 1130512369261789222) (lf 1876163) (lf 1876163)) (node (lf 139654890127584) (lf 9076689887159191650340) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 13221601413) (lf 94568939094032) (lf 8560181070686570725444) (lf 13221601413)) (node (lf 1417261) (lf 98961684070416) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 9298167915131978907694) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 8707538817509052563464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 1008895937332641822) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717969971) (lf 7896017197248293535772) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 9298167929425630068808) (lf 16309215443) (lf 16309215443)) (node (lf 62129789829200) (lf 1044931879969292300) (lf 62129789829200) (lf 62129789829200))) (node (node (lf 5838725143) (lf 1008906378532012067) (lf 5838725143) (lf 5838725143)) (node (lf 9076626847213796245654) (lf 7896125284738862252062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 1130538755527983112) (lf 8389369941) (lf 8389369941)) (node (lf 16577896633) (lf 96767090229270) (lf 16577896633) (lf 16577896633))) (node (node (lf 319523) (lf 1135030262339436640) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 783720898799976492) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 16846094512) (lf 7047258149) (lf 7047258149)) (node (lf 3162383) (lf 118759068319782) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 123151745310736) (lf 130856380121168) (lf 9597689991)) (node (lf 130304007577765) (lf 1080973869248479248) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 9298077846437966217268) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 118759068073992) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961448981879765196806) (lf 10939433000) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 101716973740197) (lf 963856087936303132) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 9371954907919625748556) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662547) (lf 8560027918612425900046) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675913) (lf 1008916274136809539) (lf 1543675913) (lf 1543675913)) (node (lf 516147) (lf 9298239963929923944478) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 137998239399950) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 7231871364596804927524) (lf 1024123) (lf 1024123))) (node (node (lf 125906229436549) (lf 900805692213133328) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042021381) (lf 9371846803936382615596) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369543845) (lf 138003206406212) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 118759605272632) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 127557845778536) (lf 1335429)) (node (lf 1035927981531652258) (lf 98959536488464) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 7379508373079091216430) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 138005219033168) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960357789828) (lf 918820090991370268) (lf 109960357789828) (lf 109960357789828)) (node (lf 495430047025676302) (lf 1144037459110920208) (lf 495430047025676302) (lf 495430047025676302)) (node (lf 1062970472097415308) (lf 918834385179476022) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 1044909887320621064) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 1144008874291871788) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508519) (lf 1144001175226744862) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 9298240000213807661152) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 738671708118220820) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 414364153013288972) (lf 1144026468625399884) (lf 414364153013288972) (lf 414364153013288972)) (node (lf 9224227824150015983770) (lf 1008906378532012072) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305049) (lf 1130504672546062372) (lf 15101305049) (lf 15101305049)) (node (lf 17114783983) (lf 8707691955289546227748) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1044936275599687736) (lf 1409392645)) (node (lf 468405150323867656) (lf 1008900880973791248) (lf 468405150323867656) (lf 468405150323867656)) (node (lf 57729259970569) (lf 8855355985369596788782) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 1130537662861443182) (lf 16175145189) (lf 16175145189))) (node (node (lf 24740957921293) (lf 774708756708950046) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 774704903452196892) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 9372026953419035902006) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 7231862344203410636812) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 98961684070435) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 810734799982854174) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 138000521560072) (lf 1728715) (lf 1728715)) (node (lf 17114783959) (lf 9076861015148939018260) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966579343) (lf 1080981565829988387) (lf 14966579343) (lf 14966579343)) (node (lf 16980091037) (lf 123151745450024) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 1130531060959739942) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 1071946878650286116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 100066497314832) (lf 1044953873959944260) (lf 7231862348606289805445)) (node (lf 486421748125089828) (lf 1135006070465789968) (lf 486421748125089828) (lf 486421748125089828)) (node (lf 8560262138234951729288) (lf 8264961099116549947444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792478765) (lf 738665111048454152) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828891447050372) (lf 1080950779504255006) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 8855256896282189807644) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158341) (lf 9372081006510169096264) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194349) (lf 972885281047347212) (lf 16175194349) (lf 16175194349))) (node (node (lf 100615985488019) (lf 1080963973643681827) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 963857187447930910) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 828739301008433164) (lf 8389369885) (lf 8389369885)) (node (lf 16577798361) (lf 972878684648570902) (lf 16577798361) (lf 16577798361))) (node (node (lf 1368227) (lf 1144037459110920259) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 7527082324569524437036) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 138005085290612) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 1107982276497424422) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 138549404860432) (lf 1108013066178445416) (lf 10134610055)) (node (lf 130303739076749) (lf 963882476215304208) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1135006070466052148) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 1107982274484158472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222795) (lf 123151745310760) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 8265105201110486532124) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 1008923970718318676) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 792724803412082702) (lf 16309182643) (lf 16309182643))) (node (node (lf 30787802136584) (lf 1144024264971190339) (lf 30787802136584) (lf 30787802136584)) (node (lf 4501284810150732185626) (lf 1008900880973791272) (lf 4501284810150732185626) (lf 4501284810150732185626)) (node (lf 1843423) (lf 1130511268542185492) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 8560036937906308562980) (lf 2056435) (lf 2056435))) (node (node (lf 1026919682161262724) (lf 1080949679992307728) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 9298077842039919706156) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 1130537660042870852) (lf 7986815079) (lf 7986815079)) (node (lf 3162439) (lf 1098979475960266808) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 135254427172982) (lf 1335431)) (node (lf 31338833174565) (lf 117653515862032) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777927) (lf 9371756733043346669614) (lf 15503777927) (lf 15503777927)) (node (lf 62129454243881) (lf 138005085618292) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13422895236) (lf 963856087936163868) (lf 13422895236) (lf 13422895236)) (node (lf 105015240155303) (lf 6346391615862070296604) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966907023) (lf 9371864823832450269238) (lf 14966907023) (lf 14966907023)) (node (lf 69826438324271) (lf 1044953869933412360) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161191059) (lf 918841538044854318) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 7895981169550786134046) (lf 65424633258007) (lf 65424633258007)) (node (lf 1007711) (lf 137997836312584) (lf 1007711) (lf 1007711)) (node (lf 69826975260727) (lf 972868788909555732) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12684861581) (lf 123158389325908) (lf 12684861581) (lf 12684861581)) (node (lf 1024061) (lf 109956800512040) (lf 1024061) (lf 1024061)) (node (lf 876645) (lf 1044925283906158628) (lf 876645) (lf 876645)) (node (lf 17114718399) (lf 8560172045895129923620) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 1071975470918910008) (lf 4630683653)) (node (lf 7181033515) (lf 918829986595848208) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 1080959575597416494) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 6789041405042750504968) (lf 7449976939) (lf 7449976939))) (node (node (lf 80999653353768227677749252) (lf 900806791725080606) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879694508) (lf 9297933718055750565916) (lf 11879694508) (lf 11879694508)) (node (lf 62127843385361) (lf 9298077857433082495048) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718383) (lf 8560027917512914272268) (lf 17114718383) (lf 17114718383))) (node (node (lf 85771907383428) (lf 1008905279020490804) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418983) (lf 8264961087021922041886) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 137997836746760) (lf 1663131) (lf 1663131)) (node (lf 16577650871) (lf 738672807629848598) (lf 16577650871) (lf 16577650871))) (node (node (lf 1294492) (lf 1135024762163740739) (lf 1294492) (lf 1294492)) (node (lf 516127) (lf 1135024762163740712) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 101166881374235) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 1062968270321975332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 112163272884240) (lf 1044943972181082182) (lf 2617319431)) (node (lf 97318390292645) (lf 100061195714576) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 8265042163909842763828) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 6789149491433807593480) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204107) (lf 1144001175226966046) (lf 17043571204107) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 8265042150715703230492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 522464291522641940) (lf 1135019264605585484) (lf 522464291522641940) (lf 522464291522641940)) (node (lf 16175194289) (lf 6051207674188580175886) (lf 16175194289) (lf 16175194289))) (node (node (lf 118208171532423) (lf 1144014371850010678) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655849) (lf 1144001175227105310) (lf 3825655849) (lf 3825655849)) (node (lf 16980353229) (lf 118757658820620) (lf 16980353229) (lf 16980353229)) (node (lf 2007225) (lf 1062931982679932950) (lf 2007225) (lf 2007225))) (node (node (lf 29140078370853) (lf 1144046255204073539) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 9297969755648862617644) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 138001057972280) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 8707755006783841157158) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 139651063988240) (lf 9076870070726705397868) (lf 13355901063)) (node (lf 8707709976289488486540) (lf 1144026463994478608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 3984857050227617071116) (lf 8855446060660679245876) (lf 3984857050227617071116) (lf 3984857050227617071116)) (node (lf 139104396091565) (lf 972878683709046792) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745353871) (lf 131954482479144) (lf 11745353871) (lf 11745353871)) (node (lf 101716973625493) (lf 8855446047466539712540) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 1080987063388209236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415221) (lf 118759068123150) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3758260232) (lf 112163272949836) (lf 3758260232) (lf 3758260232)) (node (lf 1548443) (lf 900815587817930792) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1130533258775068692) (lf 17114587351) (lf 17114587351)) (node (lf 563017031415988284) (lf 891809494249029668) (lf 563017031415988284) (lf 563017031415988284))) (node (node (lf 56628003282983) (lf 774706000279355408) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026932878649893058) (lf 1135001672419541036) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927751) (lf 1130531063107223622) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 118760410579012) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 1062958375522631750) (lf 155653)) (node (lf 88859811084653856798556166) (lf 963857187447488528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 14496170011) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140924421) (lf 878296495806578716) (lf 1140924421) (lf 1140924421)) (node (lf 61026049810471) (lf 139646433132560) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 7527172402059630149686) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 972885280778911752) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 900814488306286627) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759972) (lf 819741997224230942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1144052852273938516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724904574675183108148) (lf 118756785913870) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1286299) (lf 1008918479804039244) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 900818886352863272) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 137998776270870) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 1098975077108449316) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3285391) (lf 7305793459875714990136) (lf 1335443)) (node (lf 57727112241161) (lf 783720896249823248) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 900815588623450158) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 1130538761970434152) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476787339) (lf 1134996726765027356) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 963856087935942684) (lf 131403519221903) (lf 131403519221903)) (node (lf 130856783528078) (lf 8265105215404137693238) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192090799) (lf 792711609138135052) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 1220629) (lf 1220629)) (node (lf 4353710855362368126998) (lf 783713202218582046) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 1810643) (lf 1130484879457419272) (lf 1810643) (lf 1810643)) (node (lf 13798732086116386390102) (lf 828743700665794580) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 279240221072211982) (lf 138546787287107) (lf 279240221072211982) (lf 279240221072211982)) (node (lf 8389107757) (lf 1144024264971190312) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 138000521805862) (lf 1892581) (lf 1892581)) (node (lf 2072817) (lf 8560181053094384680996) (lf 2072817) (lf 2072817)))) (node (node (node (lf 13221568645) (lf 89620801110032) (lf 9076861034940148318264) (lf 13221568645)) (node (lf 11745452171) (lf 1135002771930857488) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 9298122879135705120814) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 792716006916276232) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 89620801552414) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 8855220867485170778140) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1144024264971288648) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 828759097855115276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563219) (lf 1144013269854871604) (lf 2080563219) (lf 2080563219)) (node (lf 7010591510958326464662) (lf 8855337962174994251806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 1130533257969762312) (lf 8389402717) (lf 8389402717)) (node (lf 9372058511608756486326) (lf 8560036930209727168534) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1835164) (lf 1080987063388209219) (lf 1835164) (lf 1835164)) (node (lf 4228243487) (lf 1144046255204073512) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 16845766736) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 9076861023945032040484) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 117658683621392) (lf 9076861042636729712710) (lf 2617434119)) (node (lf 130303739125901) (lf 918844280247222288) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 7896125296833490157620) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 882802293115224072) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 25840603750407) (lf 112155286634531) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864357) (lf 8855355975473992138780) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 9371909871923351961676) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587504) (lf 7305649321597894688782) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963870386419851410) (lf 109964249694280) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639157) (lf 8855446048566051340318) (lf 12416639157) (lf 12416639157)) (node (lf 6510338135) (lf 1130538755796418572) (lf 6510338135) (lf 6510338135)) (node (lf 15638143161) (lf 9076861016248450646038) (lf 15638143161) (lf 15638143161))) (node (node (lf 99517413499013) (lf 85764591550480) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 1130512371275055172) (lf 15906676901) (lf 15906676901)) (node (lf 3195187) (lf 882806693846089784) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 130853695766608) (lf 1106053)) (node (lf 127005875364007) (lf 1144001175226662928) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 9298239971626505338924) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 138004547862608) (lf 16577847527) (lf 16577847527))) (node (node (lf 4899282953) (lf 900805692213452828) (lf 4899282953) (lf 4899282953)) (node (lf 279249018239107086) (lf 1144031961552699408) (lf 279249018239107086) (lf 279249018239107086)) (node (lf 1062962225558880396) (lf 8855337975369133785142) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007368015970476) (lf 972886380290555912) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43981606060040) (lf 1008913530458210348) (lf 43981606060040) (lf 43981606060040)) (node (lf 9002857885867424645268) (lf 1008893184392364062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272265) (lf 9298239994716249522262) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 972859992816402452) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 1135019267223158860) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 1144013269854748712) (lf 1400987) (lf 1400987)) (node (lf 6510313552) (lf 747687708499165220) (lf 6510313552) (lf 6510313552)) (node (lf 572024230805094462) (lf 828752496758816804) (lf 572024230805094462) (lf 572024230805094462)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 972886383511781432) (lf 1409359877)) (node (lf 57728185999369) (lf 918828887084204048) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 918829987132964910) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145191) (lf 1108015261108060268) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740152582155) (lf 1144000075715338268) (lf 24740152582155) (lf 24740152582155)) (node (lf 7010555477762724118670) (lf 6420241642551826022428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 9298167919530025418806) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 6125057699778824273932) (lf 16175194287) (lf 16175194287))) (node (node (lf 5704491029) (lf 1144009973803499566) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957911) (lf 6715425577628246376478) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 747682759421771784) (lf 1827019) (lf 1827019)) (node (lf 16577880279) (lf 1062930883168305172) (lf 16577880279) (lf 16577880279))) (node (node (lf 12819095703) (lf 1008923975214694486) (lf 12819095703) (lf 12819095703)) (node (lf 16980091061) (lf 1080976068271767592) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 137999850012710) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 118758262308900) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 94562496643088) (lf 118760409792580) (lf 11074183301)) (node (lf 59926403964965) (lf 963869282075574288) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044953874296258756) (lf 9371954891426951331886) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 6125057697579801018376) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 1008893184392585246) (lf 112711552966797) (lf 112711552966797)) (node (lf 92487031301390908245950482) (lf 8264952078723155656732) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 9371954905720602493000) (lf 14430134419) (lf 14430134419)) (node (lf 62129789796432) (lf 1062946278478807052) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 5838921751) (lf 1008906383028650038) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 8855355976573503766558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 1130484879725854732) (lf 6241820701) (lf 6241820701)) (node (lf 2023657) (lf 118759068188694) (lf 2023657) (lf 2023657))) (node (node (lf 352291) (lf 1135030259721961539) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 7895990184446622285868) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 138004279984232) (lf 7852630117) (lf 7852630117)) (node (lf 3211535) (lf 1044931881714122790) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134560903) (lf 123158389325840) (lf 135254426697808) (lf 10134560903)) (node (lf 103915728511117) (lf 1135017065582231568) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 9371864822732938641460) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 1044931879700856840) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961448981879698046982) (lf 13086916648) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740181) (lf 1008892084881096732) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 9298239989218691383372) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 8707601871202370748430) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825393685) (lf 1080973869248479299) (lf 3825393685) (lf 3825393685)) (node (lf 516139) (lf 9372026940224896368670) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 1130531059349127182) (lf 6376054815) (lf 6376054815)) (node (lf 1040507) (lf 7305658340891777351716) (lf 1040507) (lf 1040507))) (node (node (lf 810742502000967812) (lf 918820090991050768) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943860034904130) (lf 918828887621337132) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 1130531062973005892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195205) (lf 1044936280431722552) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 129756869034092) (lf 1597573)) (node (lf 1035923583015338118) (lf 109955994943504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 810743596075876398) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 127557845606504) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960357789828) (lf 89620667334684) (lf 109960357789828) (lf 109960357789828)) (node (lf 495430047025643534) (lf 1135039055815114768) (lf 495430047025643534) (lf 495430047025643534)) (node (lf 16040681671) (lf 7896125297933001785398) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574827) (lf 1062924286098538504) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3025491222364862709779) (lf 1144008871808360492) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 65424767508503) (lf 7379472335485979164702) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 9372026976508780085344) (lf 761931) (lf 761931)) (node (lf 1135041812513980596) (lf 972867689397911572) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537312397) (lf 117653516222531) (lf 10537312397) (lf 10537312397)) (node (lf 499765) (lf 1080963973643681832) (lf 499765) (lf 499765)) (node (lf 1843421) (lf 90170356006948) (lf 1843421) (lf 1843421)) (node (lf 17114783967) (lf 7305793448880598712356) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 2483134469) (lf 3277175) (lf 1062950674377605176) (lf 2483134469)) (node (lf 1400875) (lf 1080958476085461008) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 9371864819434403758126) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 792710509358055432) (lf 15638241481) (lf 15638241481))) (node (node (lf 42333143965709) (lf 774706001822973982) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 7895981168451274506268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 918844280784126024) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 7305649320498383061004) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626131) (lf 98966985932852) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 8855247890182446678046) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 1130504670667014152) (lf 2056403) (lf 2056403)) (node (lf 17114783927) (lf 792723704437309462) (lf 17114783927) (lf 17114783927))) (node (node (lf 14966841503) (lf 1080981565829988419) (lf 14966841503) (lf 14966841503)) (node (lf 1135011022027194524) (lf 131948912214056) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1892515) (lf 1130533259983028262) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 1098968476817162276) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 109964249595920) (lf 1062968272469459012) (lf 1105927)) (node (lf 486413501586505740) (lf 1144013269854748688) (lf 486413501586505740) (lf 486413501586505740)) (node (lf 1044953874296258696) (lf 8855256909476329340980) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930661) (lf 972867688592605192) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 918828892453707914) (lf 1134996726899245086) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282388627) (lf 7527172387765978988572) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 963882476215369804) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 118756651696140) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118208171532435) (lf 1080963977066709046) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 1008893184392724510) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 1130504670935449612) (lf 15101305037) (lf 15101305037)) (node (lf 16577667257) (lf 9076626829067826954262) (lf 16577667257) (lf 16577667257))) (node (node (lf 1400995) (lf 1144037463741677664) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 810742496564248620) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 138005219508342) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 828753596270444582) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 138546787147792) (lf 1108015265201700972) (lf 11208351879)) (node (lf 6936768500368374268044) (lf 1008918473160097808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59929625468997) (lf 8265105214304626065460) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823949) (lf 7231952413996934955016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911367) (lf 123158389325864) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573461) (lf 8855401011470265925660) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 1080981565829988436) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 828759097989333006) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1476558856) (lf 1144024269602144328) (lf 1476558856) (lf 1476558856)) (node (lf 1564861) (lf 1080958476085461032) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 137998642053140) (lf 17114603743) (lf 17114603743)) (node (lf 2056427) (lf 8707610890496253411364) (lf 2056427) (lf 2056427))) (node (node (lf 8412526040113556504708) (lf 1134992876326060048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 9371864818334892130348) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 1107986675215024184) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1062977067220303976) (lf 1597575)) (node (lf 22542605918217) (lf 123151745089552) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044231) (lf 8264961095818015064110) (lf 127008023044231) (lf 127008023044231)) (node (lf 57731139051561) (lf 138005219836022) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1006739467) (lf 1008895937198424092) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 7379409283991684235292) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 1008906378532257846) (lf 16040648847) (lf 16040648847)) (node (lf 69826438291503) (lf 1062968268442927112) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013723795) (lf 95668451049518) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161703) (lf 8855211861385427648542) (lf 65425170161703) (lf 65425170161703)) (node (lf 778267) (lf 16844980251) (lf 778267) (lf 778267)) (node (lf 65428660084791) (lf 828759098391986196) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14832345229) (lf 131952334995540) (lf 14832345229) (lf 14832345229)) (node (lf 4094074925) (lf 963880277192015912) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 1130531060825522212) (lf 942181) (lf 942181)) (node (lf 9408965512754617893054) (lf 8707745998485074772004) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 1108004267937939512) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 95663149137936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 1135002771931168814) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 792714907404632072) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000833945388945089052676) (lf 900827138461597726) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131953275027628) (lf 9371720694350722990108) (lf 131953275027628) (lf 131953275027628)) (node (lf 62128917192721) (lf 9371864833728054919240) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017710) (lf 8707601870102859120652) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 98966516703378) (lf 1008913530995081268) (lf 98966516703378) (lf 98966516703378)) (node (lf 135801968418967) (lf 8855256897381701435422) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956932425629850) (lf 118757658787848) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421687) (lf 972867689532129302) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15033680028) (lf 1144031964036055126) (lf 15033680028) (lf 15033680028)) (node (lf 1040447) (lf 1080987063388209192) (lf 1040447) (lf 1040447)) (node (lf 1990851) (lf 101166881923128) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 1071975469576732708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 10939432976) (lf 1062958370958999622) (lf 4764803079)) (node (lf 97318390292621) (lf 963870381587218448) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 8855337974269622157364) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 747672310303211528) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 25839664226315) (lf 94560953106467) (lf 25839664226315) (lf 25839664226315)) (node (lf 1482805) (lf 8855337961075482624028) (lf 1482805) (lf 1482805)) (node (lf 522468140014665748) (lf 1144026463994544204) (lf 522468140014665748) (lf 522468140014665748)) (node (lf 16175177961) (lf 6125057700878335901710) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782210711) (lf 918844280247222307) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 8265105202209998159902) (lf 3825639465) (lf 3825639465)) (node (lf 14832738461) (lf 138003205947404) (lf 14832738461) (lf 14832738461)) (node (lf 16443449529) (lf 1107967979624726550) (lf 16443449529) (lf 16443449529))) (node (node (lf 29139809902597) (lf 1144046259834699888) (lf 29139809902597) (lf 29139809902597)) (node (lf 680003) (lf 9371756731943835041836) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 138003206307896) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 118758396526630) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 711654507528044572) (lf 9076897092324469669996) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 117653516222480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 3984911095072614285324) (lf 9298167918430513791028) (lf 3984911095072614285324) (lf 3984911095072614285324)) (node (lf 132507057627309) (lf 8560117987306438590472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 783713206178758790) (lf 138549404860456) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 9371954881531346681884) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 1135030259721961556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329300565) (lf 1044931880103510030) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 237595) (lf 963882476215304227) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 918829986595848232) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1130534358286712852) (lf 14967038111) (lf 14967038111)) (node (lf 563017030879117372) (lf 96768029753380) (lf 563017030879117372) (lf 563017030879117372))) (node (node (lf 56628540153895) (lf 819741997224149008) (lf 56628540153895) (lf 56628540153895)) (node (lf 918844288368394372) (lf 1144008871808499756) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927719) (lf 1130533262130511942) (lf 7449927719) (lf 7449927719)) (node (lf 3178833) (lf 1044942877501489220) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3195235) (lf 14496956496) (lf 286725)) (node (lf 88859811120682653817520134) (lf 1008893184392282128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504451858498) (lf 8855446056262632734764) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577798375) (lf 14496784464) (lf 16577798375) (lf 16577798375))) (node (node (lf 2751602697) (lf 810737553593761820) (lf 2751602697) (lf 2751602697)) (node (lf 61026049810447) (lf 1008923970718318608) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 900819986669961270) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 8560172030501967134728) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9346788458504) (lf 94568939421740) (lf 9346788458504) (lf 9346788458504)) (node (lf 9002857885867424759956) (lf 900806791724859422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 8855446079352376918102) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549875) (lf 9076861011850404134926) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302683) (lf 1080976071694614604) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 918833285130780712) (lf 1466539) (lf 1466539)) (node (lf 6510329948) (lf 138003206029334) (lf 6510329948) (lf 6510329948)) (node (lf 2089087) (lf 1107982276363206692) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 882806687403638840) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 810742494416699408) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 8265042160611307880494) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 1130534364192292972) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624270987) (lf 1134992876326379548) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 1080949679992406044) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783495310) (lf 8855401025763917086774) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194343) (lf 6789041407241773760524) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704425491) (lf 1080959579020197934) (lf 5704425491) (lf 5704425491)) (node (lf 4353683833214512447510) (lf 7895990176750040891422) (lf 4353683833214512447510) (lf 4353683833214512447510)) (node (lf 1810635) (lf 1130485978969063432) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386390070) (lf 972878684514353172) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 423372451913875478) (lf 138551552344148) (lf 423372451913875478) (lf 423372451913875478)) (node (lf 8389107741) (lf 112155823800360) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 1130504672680280102) (lf 1925349) (lf 1925349)) (node (lf 2072801) (lf 8707755005684329529380) (lf 2072801) (lf 2072801)))) (node (node (node (lf 10000375941) (lf 86865915133968) (lf 891820483728162884) (lf 10000375941)) (node (lf 15772016811) (lf 1144009971319816208) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 9371909855430677545006) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 675614716265152520) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 86867056287774) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 9297942725255005323292) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 8265105225299742343240) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 96766419140620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691175955) (lf 918834390481076278) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 9298059819944828796958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 1130534357481406472) (lf 6510321693) (lf 6510321693)) (node (lf 2023669) (lf 8707610882799672016918) (lf 2023669) (lf 2023669))) (node (node (lf 1335331) (lf 1080987068958376032) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 1144052852273938472) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 14496956443) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 828759099599945766) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 117660831105040) (lf 127557845188688) (lf 4764917767)) (node (lf 103915728511141) (lf 109956800512016) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162635) (lf 8265060178308352278580) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091627) (lf 891809492369981448) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961376916589078724614) (lf 112161125400616) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64324987297813) (lf 9298077833243826683932) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 8855446073854818779212) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913395) (lf 738668409583337486) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870385950048390) (lf 963880277192015939) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416630964) (lf 9298167906335885885470) (lf 12416630964) (lf 12416630964)) (node (lf 8523620447) (lf 1130494775464869902) (lf 8523620447) (lf 8523620447)) (node (lf 1108019664322756792) (lf 792724804888477732) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 125906229502117) (lf 774704900767711248) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 900814489111822380) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 138001863278660) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 891813893100847160) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 134152230699088) (lf 1138821)) (node (lf 127005338427527) (lf 94560953106448) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503794375) (lf 9372026947921477763116) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 138004682096720) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605864921497911300) (lf 900827138327379996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 495430047025676326) (lf 1080987063388209168) (lf 495430047025676326) (lf 495430047025676326)) (node (lf 1062970472097464460) (lf 9298059833138968330294) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298226494919463764140) (lf 8560181037701221892104) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 1080958476085461027) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1080950779504033822) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 9372026971011221946454) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980549813) (lf 792723704303091732) (lf 16980549813) (lf 16980549813))) (node (node (lf 270231922305826828) (lf 1144026466477916236) (lf 270231922305826828) (lf 270231922305826828)) (node (lf 2056363) (lf 900819985864507432) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 1130494776941264932) (lf 15101321433) (lf 15101321433)) (node (lf 572024230804963390) (lf 972878685588095012) (lf 572024230804963390) (lf 572024230804963390)))) (node (node (node (lf 2483101701) (lf 3162487) (lf 8560181064089500958776) (lf 2483101701)) (node (lf 252224121671548936) (lf 94563637493776) (lf 252224121671548936) (lf 252224121671548936)) (node (lf 57729796874309) (lf 7896125293534955274286) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1108015258960576620) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 15944059559941) (lf 1144021518205829148) (lf 15944059559941) (lf 15944059559941)) (node (lf 8781505959783715651750) (lf 7379472334386467536924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 9371954895824997842998) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718443) (lf 792723703766220812) (lf 17114718443) (lf 17114718443))) (node (node (lf 5704687637) (lf 900818886352863267) (lf 5704687637) (lf 5704687637)) (node (lf 135802102669491) (lf 7379508364282998194206) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056415) (lf 1130494775062216712) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 1044953870738718740) (lf 16577880247) (lf 16577880247))) (node (node (lf 14966579351) (lf 1008923970718318659) (lf 14966579351) (lf 14966579351)) (node (lf 12684992669) (lf 1135019264605519912) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 138003206160422) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 1044925280483409956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 95668450738192) (lf 1044942872669454404) (lf 13221666949)) (node (lf 59926403915789) (lf 1008905279020367888) (lf 59926403915789) (lf 59926403915789)) (node (lf 972888033719779464) (lf 9372026949020989390894) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930667) (lf 792723703497785352) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774704907278172292) (lf 1008913529518686238) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282405043) (lf 8855247889082935050268) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 9298239987019668127816) (lf 16309182611) (lf 16309182611)) (node (lf 62129655578704) (lf 828739302619283468) (lf 62129655578704) (lf 62129655578704))) (node (node (lf 30238650327059) (lf 1008906378532118582) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 9298077834343338311710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 1130494775330652172) (lf 8389369933) (lf 8389369933)) (node (lf 2023641) (lf 1107982275423682582) (lf 2023641) (lf 2023641))) (node (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 8264925065921484406828) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 138004548419692) (lf 7315693637) (lf 7315693637)) (node (lf 3244303) (lf 1062946280223637542) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 131948912074768) (lf 1108015258624950352) (lf 11208302727)) (node (lf 130304007577741) (lf 1144024264971190288) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1008905279020630068) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1071953477465128968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911371) (lf 117658683621416) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025331) (lf 1080949679992766492) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 9372026965513663807564) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 8781388847497343172622) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825393673) (lf 1080973874818842696) (lf 3825393673) (lf 3825393673)) (node (lf 417835) (lf 900814488306286632) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 1130533258372415502) (lf 8523603999) (lf 8523603999)) (node (lf 2072827) (lf 747687703466000420) (lf 2072827) (lf 2072827))) (node (node (lf 1026919682631049378) (lf 963856087935844368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 7896125292435443646508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1130533261996294212) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 1062950678941237304) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 130856380661870) (lf 1138823)) (node (lf 1035927981061849222) (lf 112155286634512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503909063) (lf 8264952088618760306734) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 138004280311912) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960357789828) (lf 85767544659996) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318524510375) (lf 1144046255204073488) (lf 97318524510375) (lf 97318524510375)) (node (lf 13624729743) (lf 8265060179407863906358) (lf 13624729743) (lf 13624729743)) (node (lf 69826572574823) (lf 1071931485487497224) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 810743601377476654) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 7527046288075924013086) (lf 30239992635415) (lf 30239992635415)) (node (lf 761883) (lf 9372081019704308629600) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 8560027921910960783380) (lf 2023543) (lf 2023543))) (node (node (lf 12684861589) (lf 123156241842260) (lf 12684861589) (lf 12684861589)) (node (lf 499757) (lf 1135007169977434152) (lf 499757) (lf 499757)) (node (lf 1843417) (lf 137999715794980) (lf 1843417) (lf 1843417)) (node (lf 17114783935) (lf 882795692287361060) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 4630618117) (lf 3309943) (lf 1071957873766563896) (lf 4630618117)) (node (lf 3154485291) (lf 1135001672419213328) (lf 3154485291) (lf 3154485291)) (node (lf 360328107062231048) (lf 963865983540953134) (lf 360328107062231048) (lf 360328107062231048)) (node (lf 16175145161) (lf 6789032397843495747592) (lf 16175145161) (lf 16175145161))) (node (node (lf 42334217707533) (lf 810737553727979550) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 8264916049926136627228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 8265060189303468556360) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 738667310071709708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626117) (lf 1008905279020367907) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 7379517371482252951582) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 1130511267736879112) (lf 1728667) (lf 1728667)) (node (lf 16577781975) (lf 7231862349700968775702) (lf 16577781975) (lf 16577781975))) (node (node (lf 8191210140077751713934) (lf 1080981571400237142) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516151) (lf 138546787287080) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1130534359494672422) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 1107975676206120996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 112161125400592) (lf 9076861041537218084932) (lf 1006706695)) (node (lf 486421748125089804) (lf 900819985864507408) (lf 486421748125089804) (lf 486421748125089804)) (node (lf 1044953874296242312) (lf 9371765743541136310324) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930637) (lf 8560027915313891016712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828892453707908) (lf 1134993975838007326) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308953267) (lf 900805693018800156) (lf 16308953267) (lf 16308953267)) (node (lf 522468140014780484) (lf 1008918473160163404) (lf 522468140014780484) (lf 522468140014780484)) (node (lf 16175194345) (lf 1062968268711362572) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782145171) (lf 1080963973643788342) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655849) (lf 1080950779504394270) (lf 3825655849) (lf 3825655849)) (node (lf 16980386013) (lf 1130511268005314572) (lf 16980386013) (lf 16980386013)) (node (lf 2007273) (lf 118757322784790) (lf 2007273) (lf 2007273))) (node (node (lf 1466531) (lf 1135039055815114819) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 8264952087519248678956) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1130511270958104632) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 972878685722312742) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 139648916504592) (lf 1108019663248212084) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 1080976068271767568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 8855401024664405458996) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 7305739390291907379208) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480967) (lf 131948911853603) (lf 10671480967) (lf 10671480967)) (node (lf 103916265447589) (lf 9298122869240100470812) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164759) (lf 1135024762163740756) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 882802293517877262) (lf 2007157) (lf 2007157))) (node (node (lf 3758276628) (lf 112161125466188) (lf 3758276628) (lf 3758276628)) (node (lf 1548467) (lf 1135001672419213352) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 138003206012948) (lf 15101321375) (lf 15101321375)) (node (lf 2072701) (lf 828759099465728036) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 1144000075715018768) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 1008900880974118956) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 138001997496390) (lf 7047274535) (lf 7047274535)) (node (lf 3227975) (lf 891820490170613828) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1071984266475061352) (lf 1204363)) (node (lf 57727112241189) (lf 131948911853584) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 8855256906177794457646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 1130533264412213352) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9597722763) (lf 1008913529384468508) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 711654508668895260) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783528134) (lf 1080963973643927606) (lf 130856783528134) (lf 130856783528134)) (node (lf 110621361578709332567834670) (lf 8707908112678497615880) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161207443) (lf 1008901980485435427) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 9297933719155262193694) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 138005084799003) (lf 680011) (lf 680011)) (node (lf 69826975162455) (lf 96766956011540) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14832607389) (lf 131948912214083) (lf 14832607389) (lf 14832607389)) (node (lf 4094074909) (lf 1008916274136809512) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 1130534359360454692) (lf 827459) (lf 827459)) (node (lf 2089213) (lf 8781532974780047196196) (lf 2089213) (lf 2089213)))) (node (node (node (lf 9463472261) (lf 112161125400643) (lf 8707908139066776682552) (lf 9463472261)) (node (lf 11745468587) (lf 963865983540641808) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 1144009971320127534) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960491) (lf 6789068426640514777096) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017453136196747268) (lf 918823944785068062) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131953275027628) (lf 7379481341585722294300) (lf 131953275027628) (lf 131953275027628)) (node (lf 12396716473473078755400) (lf 1008916274136907848) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1974385) (lf 8781388846397831544844) (lf 1974385) (lf 1974385))) (node (node (lf 98966046916740) (lf 1080962877555081268) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015642742935) (lf 7527172388865490616350) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 138003205914632) (lf 1810525) (lf 1810525)) (node (lf 135805995245751) (lf 8560027923010472411158) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15033680028) (lf 1144031961552699459) (lf 15033680028) (lf 15033680028)) (node (lf 4228309039) (lf 1135030259721961512) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 138001058758712) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 8707908128071660404772) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 5637693456) (lf 1044953874094161990) (lf 1543626759)) (node (lf 130304007577771) (lf 1008906378532012048) (lf 130304007577771) (lf 130304007577771)) (node (lf 1925323) (lf 9298059832039456702516) (lf 1925323) (lf 1925323)) (node (lf 68726792429613) (lf 972868788104249352) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 17043571204103) (lf 94568939094056) (lf 17043571204103) (lf 17043571204103)) (node (lf 29140480991253) (lf 9298059818845317169180) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 8265105227498765598796) (lf 1761367) (lf 1761367)) (node (lf 132507057856689) (lf 792723703900438542) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782145159) (lf 918844280247222339) (lf 118209782145159) (lf 118209782145159)) (node (lf 466997) (lf 8855401012569777553438) (lf 466997) (lf 466997)) (node (lf 16980353181) (lf 1130531059214909452) (lf 16980353181) (lf 16980353181)) (node (lf 1908953) (lf 1044953870872936470) (lf 1908953) (lf 1908953))) (node (node (lf 88255274378863047984037892) (lf 1144052854756982908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 7896026213243641315372) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1130531062167699512) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 1044926379995037734) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 89620666974236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488437388) (lf 123151745450000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 9371954894725486215220) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 9002839845076273135624) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9346855575561) (lf 139648916504616) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996881045) (lf 9298239962830412316700) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 1144037459110920276) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329300533) (lf 1107982274886811662) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 253979) (lf 1008918473160097827) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 1008901980485435432) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 1130537656821645332) (lf 2089183) (lf 2089183)) (node (lf 4612235521360850026556) (lf 118759068303396) (lf 4612235521360850026556) (lf 4612235521360850026556))) (node (node (lf 30239724199943) (lf 900806791724777488) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412634141899923931268) (lf 8265105209906579554348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 1130534361642156102) (lf 7986798663) (lf 7986798663)) (node (lf 3211601) (lf 108863462965318) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p33200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x208e4198822a3df47bc7c651f38356058a8f8c045012547be0b88f12a3db3cec8f5cf8d02de394a88cd1191f2d47a61d4830aa3cf033409d51d5a3aa46ea8f2c5992261478e18891a4a3c3074c85a51df8082024a8dbd0850dce1ca48db87dea3bb1cec1a551db8e7614028ecc3df0801475e0208090a3ab03a43e787f6a3a714cc29684faa35f1fb441e8069235d474601f8090a39f00fc04951cd8622081a8e5c4a10a6613ea8d9c4870805167e2cf859d0b3213842ff83150ff246cc394513785f20bb41c95085839644da199c63b0cc90cbe31d908484db0cbc199826ca39306540dd51718c120f8421f9170a38f13bc8aa51c5853a43d28e1c05d2265463e1ec831f0bfe46948c787f8890b1214240853ca38315e429e51bf8bf61a828decfb3237717ec89843418e56170219dc33b06820e4a8d8c1711e2606ac8aa4fafa3623eba8dcc43b0c7146de3f48838a36b20f440385a284bf1a1c345878304bd46ce40188368fe3074c10b47b78f6e1fc2417c83b105d46c63af8faca35f1fd4899425d808e0654050825d019d46862ee91a0a35b072c02d91378c0244da8d5c337042d46a626f830f02cd46861ef91a0a34f091c1c95121a2421fb28d0c04f234146960e58603040d468e30590f6a3431114200519f805a44728cec1ab1dcd466e3fc918f040946660ca804701ad45fe8bf87dea32f13c48c8426d84da09741c95195832a07128c9c0dd001546460b78f3aa31f200c3ee514da29a1faa8c6c5b70d7946261379188a31713ac3138fb10b9209bc7cb9189890e034a275c5c50c4d139e27584e70a79461e8c08626a30b189c8c1d1312303443c4085117832a04ea281c3e1087a445a280c5010a56140a845c3df211544f6023819522790c3618f830ca2ff1fa440b8622a2fb108421c86270b923e5a8bdc02f00563ada2ffc5ff09c2102a1a6c8030f810d2e1a5837f069945e601f914685c70724171430d83960c328bbc04322eb01c404b517383960c4c1118207223e18a23e7c8330f9d45c6277841ea2df00440068160a2db00340b1430d8bee01941034309861a0ddc184516b8af2103427d50b580fa42d2392c5a30e4a201c41e883082d300fc048801701a505960b4801902c91c9e2f985c70dce1884408883b105e1c9a8b4c1d1009207b28b3c5690b0d1a4622c84a08d1b1a442d3868ca2cb1dac2a78514a2c717d431351618fe644ca8afc2370525457632086bca2b7027c067515987960d128abc5bf004d455608b8162a06f16942d386bca06b40cc81b86c12069454e83590670d8241a28a8c7e9102d453e2f190aca29b20ec3f9913083bf072401a824f03bd452e08b813ea293027c07e5147813e034a806d00b201a1b0480442198c2a08628a2c3df0aaa100a8a1c4cd0afa13ea8a0c3df0bd6100a89fc27704fe0904068513d813e0342414c83d105144ee0ea8241004d44e63c986bca23b017488e51378626081a89ac01b0b8144ce301913187b21022897c3d900d2102a415c825105544b61678392a257013c09d512983a618442e05127900a1ef2892c11f09ce1342891c5730941440e0359102a24320f43df511f900a20423fed10f0ff944761ec8409011e1fcc41d87bca23710d42148d38a2330f7c2239117808a100288ac5c10ee61bbc29e511387361de2888c3d707dd443e41d87f2a21b0c4c5c7510b8392077a3bcc76b0ef144260368092a20f1dac1d087788dd71dcc375510587ae172421783ee84bf097c1c946eb8dd614f2171c2e30b9600e40f05103847e029407e40d7822e04ea06ac0d5001e035a880c17f078205240d34515874a19843be447d8a8a15942c4447b88f6145423e41418cae1b2a09ec13d0022050204dc1d1008617a417e81f28133026c0068098a1ff013c1fe47b380161ecc3d850fd87a61e7287dc5dd07f543e62e581dea1ef074c19a8216a1eb074c3058214a1e71ca42ce8626a1e306ac0b1811f092e126c29e90ef838615640dd50ed85ae0e4a875c2cf068d43a6027813ea1cf20ec40850e5822e059a3cec7710f39438e1ef81d100a2009a416c5e30906100a40fc83b103d1ede3db882ca1c31f4c40950df8bd601441ff50dd8aba071286dc1990a7943660d58161003e03f23e9c83d0fa5435e08c83928faf0c0409f47bb8f761f5a054c18b01510a5e14d8297072543562aa90d388b2122a868c6930565433e3b882190c2218543ce50cd8c2a085a865c1d3043143262069000a18f04740b050c5822e0582861c4590949430607d82b2a17f074c30b8218a17b06e45a650bb8c9a094a3e4c8330f912076419881ca173155424550b7907a1fb285ac617042d42ce40e88330fdd42162d190850fd542c600480010b920fbc31390af8fda20f440948198b46421440c50ad8c821a2284dc23f055d0e8e1d1909aa1570d3c854c387056d429e0ea81d70725429611f827aa147117429e50a18ede0ec43428784a11b1dac846508f876e423a84fc3e307ca14f284ec0cb03ca09f284dc5530cb21df284cc2cf2129425e1cd839915bd425611f83a90725424e0928176a1230b0413d508f858e0c92846c5530ef5422e2f38400900b20ec3ec47af8f5e20142d1508982fe0eec0d450878b462044842c83b1009420e1cc817d0166064a840c17d0a8e0e640c8458d88b612222c5c58d0a22162a83fc45f093d) (ReplayFast.packedGroup 6 0x42fa79dc3df21bd3c4e2ad90a09dcf018c0348edc85f30e1c1c0834684bf0be479d806d01223ebc7898fad04be0be430c80450a16113212fcfad1f42097c0318ee705f23cec03681ab23020242203c5f507b2461c20351818022058a8bec7cb0fd53eb617c8f1308823eb2103c5f703960fc4103517b85ba063409e427f80de074c14e821484f309e41bc827ea1e3149c25250e78d5a1b9279dc2f91f5a43c417c8fad1e76019c8738fa0a2c31b043105125808a10f404b5119832a04e400f80cea1e3097c873c4410131426632086869f63068c0e14f9780de024212fc25f1f593e36022844c881717d420590e722c5097e3b1825e9efb0b0484a82c29edf0f2c84c425f84be1084789c09905f1097e7d7825f1f1a088c7d88fa10bea461212fcfaf1f420be47b7806f04be108421291f11f2d097e7b7825f05f244647894401822e43c212fcf6f0802097a3f6c0450121097e7c68fad02da3cec7d082f91efa1fb404c8f970a16097a3f9c06f0f811f7e3f487de8b3b088c2ce47d987a2070a205c1cb07b21f643f982072352102a88cc06f23ad43c61a18166a19b01048844fb588ba123a7d9c32b07253ec617c8faf0b86172488c4eb788b2123a6cbc06b0125365688f86248fdb011422391088f07059c00880908b2715ec87e4561844642141f8d11f0c4d0fbe0e983432199097e17c806d0122004400a91d11d6e00ec7d785c90bea0f646cb8d9502c6059c1e681af06723ecc3fa87f9107a200c3f6881507de0fc4310846508ee135435f8fb11f6a178412f85b70c8a190c89283930a7a1e0c2c9819f0ac13ece0e991b3237608543088fb2a1cb460c31250b5a3021892729c5330a090be67d68e531f5e0be411687631f193ede0a280e6907316043eec459093d085e0e98217042a0cac14b47c183a646aa17cc2f908031d8c7d642f99ca63ebc17c84331f2e0f7c7d6842d1f4210843e0804f080216948f58f3b09de48323e0d1ef1ca51ec61ef91fa85f30be47d644eb8dd614f408f84d0881309bc16142f99efa394c7d78d971b2a102417c84df09d213b42778fb71e7601640b78f8d09d620e47b781d300fa185c85a821506560cc414e816b052e06dc7898197037513ae187831f23c23dba17cc4091ca6458490591610812394c7d78d971b2a0be479d807b0f82462c7db85f309d63c4c016808f21e23b9c3ae8fb50b8e189c408883b0fb21ec430b860f1ede3ecc0e5828b04091ec62758f1300f60f8420f90f71ede072c7d7843922fa3e5c409881107ae172441e883b0fda1ec43ec83f1040a049c8c944eb80f63ebc872830f066a3dbc0e584eb040d1f0e1d581c48f83102417c8f3b00f60f847d787c30f8245ec3f488031ede205c3ee81cb0bee081c18781670022189c8be85c30b9210047cb519187ae0fc217cd1611f5e0be47b785f723163edc18684eb8fbe1fa440b84eb0c4d462e3aa916085f3394c8b084091efa365c6ca81d300fa185c85a821502d60cac14b8f13032e0be409e517b8f861fa440b916108120f847d781d300fa185c20f90b5066e45ea8b0ce531f1a458402a805900ae3cec8d88ee6a2c33e348f6840900f6458490d8e52a2c310241f08f7d1ca63ebc3e191610fd2015402d805900ae205c7b78f3b1dce185c14e841f043245ee7db85f322f9458620483e11efa3ebc3e187c10fd2200c40b87dd232201ec8b08fb70be642148be8f6f0c2e107a8b0cfaf0c2647fc8be85f10bee3ecc8b08f6e8b3f072c103459d839617dc8e644099ca63ebc7d083d90bea01742ce840909be465c20544eb8b8e462a204cfa11ca601742cf8f3b23363dbc8f184091ca601740b291c30ff2200c40a84eb22f646728e1d1c31ca513ae7d791630b923e5c02584ea88133ebc2fa83d9061e10248d251e3a42a3e828cdcfa10b3a167c79d8f7d03a60cd403c90f70422184414e84a28b3f167c7db8fa10b3a394c02e83d91f5e17fc8cbc7f910062054903918b8eba3ed28b0c29f043120de0e591bb0516466a2cfcfa10eaa1676729805d1f5e3e342ce8f6f0b3e3cec41b84f109be3edc1898838906f394c02e92131f1a16747b7859f1e76394c02e8faf0bea3df40b88f13106e005c00680731dce45848bd90e7231520de02e92188b3f394c02e8faf0bea0f648f184098fbe1fa4204459d9f1a394c02e8faf0bea0f647be81d32422137c20587f90fe6200c41d8815106e1ef48cb8fb722c616742cf87291e760c3c03c8211053a05c477392171e25465e7299211232e3e32908cf8d1ca601748f6807924221fa43e1921b82e23c4c90cd15503563b9c90bd19922f73adc8bd91bd81fe023a204c7fb0811086603c81d3068608628d9c29f237913ae1ef8faf0bea458c27585c323663ec290ace5300ba484e3e187e924231fec7d790f38bea44c241cc5f70396081c3ef87e9102e20e4879520983a64822907c0f3004d483603d841ea417016c90581d31edd482e02d80591ede3cec904c335216946468c88e52a40f171c8b152058bea460a8d5c6152355480e8579162a2a31f0c8a88624a4031aec87e517180f645c224dc49b0a7947fe1f0807b09f2107a8fec63b0d42201e2d18821107a201a8fdc04f080146de110805b0c0246da8fcc5670b11206e41e881a894f116429e44a3894614b425351f78ba6135438251f58346058a3e5c83b0f95)) (q (ReplayFast.packedGroup 6 0x3c5c01d811122221ecc2e980dd1f860824188875d1f21166e23685cf222200ec91842bd80c603ac87f910f10221fdc41187f5216e483491682bd0b36172431086bf096a0b0c882826f00763c642cb91948b373e7413782c305761afc36a82810c423e7c2cd91be857b018c07590ff221e2044080920d1d663edc3b18eb081d73dcc7b585f50b9244c43fa910f216e20448d2922d0c423ab48e18f7481c7000c0318421241a43fc3fa87f70ff61f1c3e788010fbe038c7548f9b1e7e3aac75d82bd01d6052410442bd85020a2c7e082bd1f7e11b426186bf05813aae04e803708de039c05e84c1034606342c281bc9d53108400180e321fe443c40887f70f9e1fd485b920d00c648b47558ea901d60a0414582c11e221afc2e486209d53068c8be81bb1e6e3aa40ca803b1e113aae2108eab22fa3af2758d22d1f123ac47c985c904de188435f82c281c743fc88788110ff61f7c3fb87cf0fea48340e5806307b201b4899922f01c648b475ec0e701d60274140828b1d7a3afc36a82c0800710847d28f6d1f2a17dc0308fb70b923e2c00181011d6a44cc91a8f3910223e9c402820905020a2c16086db1f51000e2108f6d1f4a3e547a08f3922fa000a7d3c31f0eaa3eaa001c5c900c217dc8a68eb5246a204c40890b70f9603ac073828100060aec882826f08da3e9a8bec1a3038616140a59236a29b01848be814522993d067ca8f6d00c2072c7d2806d226647d475a40e9884201142238f711f723e8c906806121fe1fdc88780910f9e204400b922d1f76462475c8101013a03a4140828b05821b547de4f119f3a3e7c15ec26f0daa0af2754cf371e824414137846502d1038e85b80610396068c0b1816522aa043c187820901c61ecc7888eb300763aa2788d1a500663c4291cc6db058145361eb80610396453291bc50d150d48d691686211f4e470e35f8408a2fb02748be91a49f6f172411186271026204485b8fb7234a01b48e891c2a46701b40485231a22e3c5a917c06d23a23aec04e80e70346058c8aa810f1e2e00cc3dc522d8b8a1b1c31051b78bc6100a7dbc061100a443c2ce90ff1e713cf604c842104be01c421e8f3d1dba3dcc7b591d11d5a46dc080809d234a00dc7db87ef0b0a1f2405e91f1831a07127dbcf6b1d5a46dc8f84f3d8132110477481cb013210f4038844104be01847dc8f9907ae474475c8101013a469401b91f50fd63cf43e58fb7001547d61eb809d234a00dc3f587cb0016039c08791f4a457111c7ca522988823dfa85ad1310d8a42d2913c4411dd1489637784d0a30f17d489885c9230d488e2e48626a4431554244521f88ca11b4069921d84de3eea8e1ceb51d5a3acc87f85c9221e20448b1514d813a00dc8e147cd8f9a03a2758cf911d6245347c4521b9f023de48a68eaea433171c31351a5806e469290bc5d32321205e3b18f7e8fa31f4440b52158b020f340db521386ea0d3a908c6ad094548362fb86031f49482e1678304a40f01148ba520185a2048a8ffc2d50245462e8c58f76a387470c8d2514d806e46942fa914ca3f701bc8c24eab9d563cfc79c8f370bea018c01b914d234947c601b91a5098218ae40087ee8b3318ac2cc8628a3df204431051ed8bc63ada8f5c583036d479622e80a8a1570f2c85551e388de44423e6c7cd0f9e42dc3fb91e5222147362ec86d10c7147160808eaea387002c3f5517da2fa039a8ddc06321fe1fdc3e780e7013a3aba8dbcead08de3daa8d9d0af235546c68d585c90076204c85b9190a357172431251a98c1e107a8d2c46f2209463e8c790fea347178c1ff519d80661eca8cdc52b0a6612828cbc5dd23b1464e1878744a31f1fec3ef8204a3173e041118f66a30b0a7c8b9c6110429450629190cea23315cc34850f98c2e107a86cc609083d433e29384a0a11f151c2c344eba13e13aa41ec5f722e520ee02391188ac317dc2b048378bf620da41ac051228120ce03990d8904b074c867480f80d60242200c0790801203618991b6901701a48c745ff87b217fa401c1c921f114563b58514832305f40c841a582fe06920d4c17f03511dfe3b5877e83c707240f141e1839207820c9c17d0325063e0be818e87db0f5c1f647e986a6423a0d3c17f034d08260e58208840b072c10242038396080a3c6c76d0f191e3e3b6878e87471dac1d1477b8ed61dea3bec76b0ef91e463b687908fc31fa43f047b98fd21ee23e8c7e90fa11ed640187b48ff3200c3fc4809904a20d2400c83310010b3641e82cc8f5b20f43d647c7907a1f1a005c83b0015168e40785a28fcf20342d147e59016168a3f1c8090b450b363f282cc8fc31f9c166423d8fc608f23d6c7e10479002e3d6800a8f6b1ed400547b98f72002a8c1c5b70d11460603191baa26701b48e845d180d246920efc5d103bd43fe034913285c708a417150fb87be43fa416c3df105943de1ef90faa1bf01e487b41238312048a37ac7730de909260ea8248842b074c10a421383a6084a0d0c185034107d60e881f483e707440f941ef83a207ba0f8c1d103e108460e9821087fb0f7c1fe440387be100a325c7750c95107e1f0841e85b7075c16d44d187ca13420f6c1d103d906de0c381b68f0b1dbc3c2508d874e42321ffc3df07fd0fee1ef83fa87df01e41f750bf8afe4802850c61323fd3ebe03c91a29f5b01d48e24fa180fa) (ReplayFast.packedGroup 6 0x7827dbc5d723c517ee2fd8fad8056041488e4fab8ebe41d27d4c45b0c953e9e16783489f4b06ac8e44fa383563d927cdc311171d3e6604a8ea1005200bc0f88fc4842f01f410b4f8b8bfa016c081828b011e3cfe893820484b741ec04a8ea104b63cfc83c8f991f163b640248f9a9f330034008800f012a3a847cc90571f3f10c48374f99812a3a848718f9a9f17408c79f9079001a02547508f8b1f313e763fc91309f1702547508fad21ea3c1c1408057013a03fc8ea9065012a3a847ce8f6502de3e2a7ced17120e93cfe00680951d420894116822b1fc641148118fc500a2013402490571e663b642198f3f20ca01747ce8f65066a0844140829d1e0e027407f91d49f3b02540b58ea09e7f0254750822d208a08947f1920904e305ac7b2425ba0f609c476c825b012a0234750425b812a3a8412d90791e7e3e6e7e282271f153cfe04a8ea11c6238b42ef81f30fea3d9479f8f999fc608847c54f3f80f23cfa3fac0951d4205bc0b5904505f63cca12dc0951d42021c0158e311c5a0894116822b1fc641148118fc504b6006403e807900ea41947b28f0702d602748c08f330fea0bec3e381ed0272092c0c680ba84b7099c10b85a503e607c4175825b052e0e4c198821084cf099c17b81ec9f2b185c10a4f9384b60e4a138c0951d4209c47e2822b044e41e47c5d0451f131d9483a4271812a3a847c5904504e23f8c1128f889f170254750822d1f13408c83c82691ed509c67188e2d204609c413481f122d216942d382eb042e0a5c00b821304920cc41c9427185ee09c27c3c03d084a0784870916284ff09fc4094f75859e0f2c1a44f6d8a4613fa7b5c5df03e1025604a902284e309c40f64f4180d6473a79fc60b0bbe3cf63f8821503e63dbc0f84f378bd607ca2cec38104f502562ce8fe3012a47ec79b84a29e7317ac0f84f378132110483a459d8b3a41d278cc26903e13c5e22180988b3b1fec2ce8f330132111c220844b20ae41948379079007643fc3fa90b70fa644148d284651db205a478ac24b04d23f1410f88029dd7010c0f648378af2430a3fdc421013116762ce906500e241d422091de8b3b01047cb8fe30b3a02623efc311040d167683a844720ae112c83c906f012a3c1c03185f5084244c43fa90b7234a3b643fd87df0082475c0368f650b3a411441b821f1f8a09a417d81ec906f018c2fa91310ff61f7c1028837050248e483d427f8fa6078204ac06b012a1fb482b409580d6024413f8fe3013202540218fc5043e41e4225907484ff3bac8228099084201ac7d6827f053a41e42f7861704223bb483283351db23d9403391310fea42dc8d2906e9dd702547758fc51e2301ac784c04301213bae114821b20f23eb47f1409580d641d47759057008a111c04a4eeba0ea203c04c84210882112c832907920de17d47754ef184960b0a777c06b0fd93bb603591d09dd700fc76c88170d8a41ec774d023054a48e2772c4210872415c83786c52355124e2fb822504090b7e3df87bd0fa620140f0910b040a167c1ce82df046e0efc1b9448d891a149c2494ee38cfa1b9276ec5c92406469275cc2ab22e53a8e013815301f9205e8d991a481d70f341a44003813203ac00192271dc91f3616e813c800703ac001806f0132108412f8091008a00fc7718ea31dbe461477787cd1dd6112c77447cd8bf61b142e4810f234903ae001806f0132097c40b844b23a203ac0808eb881d7000c40b806f23a2182c10a828101321124225842104be03ac0318f991d72027423780370f99099613286451d51205e12f881701321084001806f01d63b74223806323a2486a773c48708053b8608b90e89dbb205c7bf4eb58d8a3e0a40bc0eb080a000c03791850945166e30a82148413065418440eb8132205c22080eb0412000c210825f1ef601bc8c291d11f523ad436281010b353b6e12385c09d7f14ac29984a49d7b17cc7c34817800601bc12f88170202474475c48178006026412f820901d6205c7d14ebb866a0592298c5310a761282759c5af0d0d3ac62c081b69d5b1924754c0a1049103ae75480eb1f493aa622084431f71205e037842108823dfc8c291d11f7a3ae4362859ba34a11bc2cd410fa15e1882001c0031dbe000c7b38099021e112c0018f7e821f000c04c84211d52097c87f87fb0fbe3e04031810f1e6a167440b8f769d5716140e1410fa1fe1fd40e5806307b201b489991c523763abc0d1809d22aa058c787810f23393aa604c800324523dea3fbc3cd03851f3e03880908c5711b4882459b8c56130a104c209088248aa104cfa3087a3e62001c0990006112c1048ee8857b43fc3fe84c084130264001844b1ee20264001844b0842097c030820921fe1fd43fb90b70f8e1f3c40082bd0b363ae401f91d1002e006490f91171e2a3aa401d86df2222173c7dd4ea99e2a00ec88882c30b9e48722cdc1011d550af604c844908963e62104c0990006110c075c44b1f45038e22c848880070264210825f1e7a000c76e8eeb1dd23b9490684471dce3b8c2e491af234a3a8c89980e31db62044402910f0b3a17fc77087551de103a61e7839281c748b431091c31dd9000e79e80990842097c074844d00060f6403180eb0396483487f80e30fea1fec08090b70fbe0af47cd8ebb007e44cc8e88f3f002e00642cd8fbf04de05a40678465032a))) (q (q (ReplayFast.packedGroup 6 0x1242827d04f1d26109c82d51bba05639d421a9026a0df0e5c83751b98af2106425442b58d760ac615a8381056146ce39990be8a2b150c28a51a18cf212228cfc615042546762668122a32b1064348518d80ea08428c0c69922fb0f242b78790a2f711840545173815609428b8c5e503e13c1e0928f06a2a316c48c6514d8a9e1df2893c11b2449434606c90d0a22f01e4108510b8bca07ba87ac76d0ed6334a872c6990f1941f62f485e50f0941e63499075880a12a2837c23704ad1dfe330854f0efd419609284d8a0af106c25150458a961dea811c6930f213f8e10591588fcf1ed43f3466b8cee19ac2e04fc5877a1e3a7e0c3a10e021dea7d6c69902813e8e16783069f3f178c8ec4f9d8a66123a7c4c61104253d9610e8fcc9e67105c2e04f078dee0c1a191c1f906453ba609283089dcb01d40134ed98d321e4275cc07b21893a861e4878e9c5f04ac0c84e2d861638ae1c382768faf198457f47cd8e461e3a3dfc5e903dd1ef62f1827504861a1a0f6c04d03d913a60a1871706910b7e2ef81ee857b17748dc4289898e148212ec11905b501662fb805b092609742cf402980b23ba4014425d877e0a4a05ec4d5242d025603a8eb880b3025475080591fc60b7c05e821d0fae01347e240bd851202547508f0700ae097482b8031057a023c1a6881509d202f49119078817b3e2405e44e9817a01647f185f71f1241e205ed04509d20a2404a8ea11e0e015c12e905700620af404787bf0f8e0b7c0c681951db2027405e846f20dd13a614480951d423c1c02b825d20ae00c415e808f0f7e1f4c16f84e9009a3f142eb87cd03c113a604a8ea105be05bc06b8f64857b13a4783428984ba415c04a8f9f1d41097616f80591fc602547508f0700ae38ac717804f0fae41d48d09079057a3f14017828904ba13a604a8e2d1d410a262e5802f0bee015c3df87bd0fa6201440181e10926167c163839d05060a241b942bd80b23f8c16f804f20ea13a476c80951d423c1c2f588351dca47642329065084241bc08182bd0b0a46523ebc2df00b23f8c04a8ea1043a08841128fc5208a3f0483c44e99e6641e416f804f09d2422c83e85c700b23f8c04a8ea1044a3c1c07f809d0056015c8ec83fd0bd611947e287d70f7e097612e808e8faf0254750802b0f8e1f4c05e917b03c113a602c8fe3012a3a8479990790bee3c1c11284211f5a1ef440280570b3e0d3440a87d709d241123ebc0591fc617dc04a8ea1044a0b7c02783111eca189c08b85cb0b8e3f143eb907c89d301647f180951d423c1c79990790bee08947d6834d102a13a43134f3385be468483a42df812a3a8479982df1f453c5602481f085bf3ccc83a80951d423c1c71680951d4205ac16f44e98b86172c2e38fc520fa01447ce42df9e0e3e2483c9023012a3a84016805700b23f8c11284e9011e1ef440281cb0bee167c8cf906520de00a418787bf0fa642dc7158e2f1eca01ec27781672352004421c905723ea17248c88ed905be135478a8fc520fa17a40f846ed8dda0b6a79ec5eb00a23cf2870c2151ede1fc283dc04d0bd20c040f94fab80960ff2772c43923b1016602c90228fab179c201462984920e4a12dc64904910166014829f247100a683d825b1f5641e43ea8ee51f8a00a42e585f121e900a602c8f650faa00a476c907b1f5641e42f8825b012a3a8440a834d0c513eb6015805723793e8e0b890449dcb41ec7d5907921c241d47d1834d102a1f540148ed920f63eac83c85f104b6025475091ab0c4a415c2e1906f00a23eb477290649f4701647b287d500523b6483d8fab20f217c412d80951d4218a6314805500b601747f1906520de1b1440b905720ea13bc21c90f88c531f5404a8ea100523b64015825b1f4501663ea80951d4200a476c802b04b601643148fa3811e041483746298faa41ec7d590790be2096c1a6881520de1b143144ee59dca4762718c5eb1c613e7617e81f29c6301448ec47f5805617c408286c522a2023a3eacfab20f213a604a825d1d4109c627484e50a7900a67d59079012a3a84014825d886a41ba014cfab20f209747e285cb20f617c412d827100520d3440a862684e30254750805500b2016c02b8f651fc63c1c0d59149053a408a014c7d504b60254750808f1f5641e412e8fc50b961f54014906520f617c412d80951d4241bc36281030c4a3c1c409881100ee1f4c402880303c2092c16e883b1e6605ac0b882711eca41148a49209224d09763ea825b012a3a8412e8f0700ae1fd40478e2d820641ba3facf9d204509c604a8ea102d63e8a12ec049005241941f081d100ee027c013825d1e6602547508e311c5a408c134914722b6157424d811f04e109768118e311c5a09a40ca825d10760bfc17887f507263d940d681ba9f3b01241a68815222d3e6614584928fab0254750802f00623f1482b85eb204609a47cc4029812a3a8402e907b1f5641e42f8825b221600a4025804920ae3f142e490e520f63eac83c80951d4201742f88f9d1f5641e481186bf04b61f54778cef11005449e14084931fc5445e83d8fab20f217c412d826903e2170c313510ba0de0254750805d20f63eac83c825b216a170c2e58fc51e32408a85ac5f1216943d631290e18d8a41ba7e1c04f2115126e24b849a9f83177c7dfc2fb03e53eee1728fba9f7b175c8884fbb8baa) (ReplayFast.packedGroup 6 0x325c6188087076e07e4118822f03b209e413b80ab046a0434362828ea59f0ea41cd854f229a498c3bd8bbd1956312457d86f7010e07e411781d904f209dc1c381950615499e3498235051d2b365668afc8e7b1cf42e04acd98fa2b343269266959b1e84566529b8cc24a6a566d2cf159a31ea7d4c2431f512b361cd8acca59f31ec5eb865924cf0e6c93352cd87364532965c751217d2b368a68c6725922b3493e8c6ea5931574963c0cd1d6d4ace0e292ab875e033413d52678efa152c6374b6981c2499a57ecc7f1a2e2da429f839b15fa4a3e326877c95fb345c5b4928f0f564aac605916519d6157495c8afca5574acc31b92ad17814a3e29f839b0efa1dec32686f7251e33ac32b91651a2a302c1b286370ec61d44955528f8aba4a3a962c3cd07253c660248f1882a3054495bc56d034d4a462998488a29b195c8a64b699a2e0e6c3d5929116d14ac60558eb696d34ac4959863717820d8c04392ad1816459495c8ceb15fa0eac95f8caf256e2da418383051e7206542464b6982f20b441bf83ab13aa27440a18149029a2da4685857d036e036407780f5020e009c055813703414ab61b1808707524afc65792c303f24ab462652c3845e0764960d2bb06114afe16792bd860e4aee092817aa573154c84152b387364a82958c63707360d9495087630ea24ac4948c64d25214ac65e08caf25622bf41d5808706a227544e892ab1816459467592b725664ae418581a11e72012422b87cf08994ae60928173028605346858259032a123a959c3ab06fe0e1c17582d305a20bb495781a10156030c0648107004e036495952b798160edc5e08c4d057608dc0fc86e5256b1a4c14752b38d4a0adc7d4820f0b814abe1f985eca5572f04043835125564aba958d27d19fd4abe1d48bc1010e32bc9568c4d03f208bc0ec830b024a05cc0a1814d2512342a956c2b921cd4aae1d489d513a20e1c17582d104fa09dc05586db24d2041c57e80d9018e0304013841109454a46948877ca553170494e820d068d4a9e1c3827ca54b1be48da52a384f209f411f82c0a5431bdc948877aa53f0c0c0ec8254a53b1cbc39c85c0a53702dc12b529983b20b141825297859e32ba94ac19506054a4e35186a70b8103ae16780eaa523152c67f528f99fe49f457e528d8af21292945c0b723c54a2620685008d4b1a9435485c0a38715748e152058846481285ac4292169492e2fb924aa50f0e6c90e42178c2e085a7c3c5d71f0d3b762148edc902f10bc40b5187884a461a8dec5e723793b661e38ed8a3db11648f651618be24582942c5c7246d49762ea925c9c5f0e7c71751f380e647ca7ccc05b1f313ede01a8fb6a313012c8c44115830204523f0c1cf0fc10b360e782cc847b073411e47ad839a1eb23e6c3c30f994a0e2b990c2a4d30e9c93452818aaa3ada7dec03d1f7936c63068db083df17a40f7477f8a963f0215ec609057902f601d80bc8bff0e943bf406780ce17fa93ac58124e9497e2f3925ea4a30f849284f3980a23ce287cc07d21f149fe3b7818507661e1433f866d0a7a132c2e04ea1879215bc75081a70e2e050c27f4f07874e154c0c88f07211949f62a5812d24f70e9c0c847cd8ad61f3293cc72f0e72487a8dec3fb0aba46f293bc56f034e0c543c752638aa2498a93ac3d101f606da939c5670b0d47b68f6848a9dcb0b4477252718a5206826aec565211d356e6ae8d5b0a7948560ae9214a4df1e443c6851d06320dca936c56d0296069a935c4590ab61a142474ee5855e0acc04f8ee49c570ea47158304a4d3154c0c9526782920692930d261094949960278f9ea4c702d40c95261a29201dc24f51eb8e1217021a0c7310681120e09a913a86d70f548f5432988fe120c29e432786520dac193449380b6124a92fc04f080545862e29160a4bb0b9c0f050b580d242d28fbd0b723ed36562c287aa840b3654102525b87e2081292cc06b0941463e034918e870701dc1c15135803a44d292bc49d0559463e301918ea4a71a1c06586889dcf178c0258ee6a3ef17248884db18c821e4c36986bc9b370d940b24d8d8092494a6a0c04d22e134b602891709a5334b46948d408f6f1edc8fb4d2d9a5a36c410e8d9a9a5b08941158d8c9a5334b410f8d28a4ab1b7c3059246a4a7179413981f0a2e309ac8b852518312062c0e9807d004d493e10e808ea49b15bc0d4524b8b8a089431252498aa60e9c3be4f9580fa3e523fac4350b9608ac3fa45fb885617ea923c5d90c71491639984faa4870f8424f4383871a0e0c0c5818701fa12741575241830a061c0df523f8ade3a8291ec0b9144948ee3209128a4730f7c1f08452a46f17cc313523183ca09d28abc185030e06ea6e4d2311b9116f60c4818b0b7a455a91ac105109148c60c281870b2e06fa917c313170548ae558812d17d948a62b481a8a44f13b41a4522387c212a279ec61700fa3cf20f7c2fd03dd487e33486750b8148762a2877ca43715f439d815d09fd484620680fb2421485e1db83208c8f1dd4323853ca41b07540e982aca40705540ad8026a3eb0914159471387be0f8c24446678ce6199c2e0470b8e161c4c2e051e3810e04328eac5472105471622c91bd0911022e045810ca38706847e1848ca37b179c7e191d906d303240d042598a6614b427f425584b20da412a4e538af2394c254505b88b2)) (q (ReplayFast.packedGroup 6 0x337a123c2472645022e257808aa61f4c3c27e5377881a113a9bac1d906094dce1e986b7055e185496d421987aa160c7c4821925b54dc61c0827ca6df1dc43b78d16a6db0e64931536b977e07e46255369881a128a9b3c55d19d633fc33080b7095e4d961f4847a9dcb0dfc1c38ee4a6c748fc27481a6a6c31604356935ca6bf14942998490a6bb03ec861535b83ae4c829accbbd229a2eaa868d17d21a24932993c6bb264d4d5e3ba824307254d561d481e70e220c1297fc56f25fd4d4e937828ea6971cc4861517387561dac1b9929b058a45cc67353458cb208dc1295313819a4c4a99fc2d30e120c1a99cc1e70e220c228b9c3030aba07648b981a0a6530124069473181ee1cc2992c5530ef94c561e281a8a41f03e490752b383120b4484a527b8aa649ea94ac0f5267d0da609b8368a1d70d6c0fc8ef5231a3f1a86ec1d9060509861d48261252942ce13e86e104e92b361d4867703ce09f23ccc3b9046e0a323cbd0b30cc91e5609a8137004d1cae19387a115f9100626a91b0864f10049338acd15fa1e641934341979e4cd45f0432786820afc98a87170f2e1e5439987470e6a0c9c0e18771030e1cd410c839b229a4d4486e872b038a0eac1828f3926660e4c2d385e5038a092422e80c309211cae3b881870e561ccc9aa4afb89a214f21a0d3150f2e1e543a3874d0e9e0b041a0473181e2009a10cc219104a01d41b54341a62a1cd41d4839b0e2e1ccc193914d0ee2070c0c390a707361cd4395873104264d445768e2b256607940f38243068244d4048923895db1dc432686830ce24ca2193cd07189232ac997814d064e07e45de479b8a164a223ccc40124ce2b3457e87710d261e4c3cd879915da16a431a87110ece142c57d82bf21d64b4c1f984590386061c86e853d091213442f2811b061143ae9a2935303ee43aa57dc7110c6a1d9c285839b0752079c57d830506120b3c092914d255e4c92576cafd159a499c20087990f361e4c3498aed057e4d2c9a993390c321b247c48659179e2f8499a8b72a6730e6c99c87710ece142c96990dd0386061c9ab87c326654d5e169935585a213442535353a68a07dc9a152d387364b4a9a2cc0718920ee498ec237051d2bb63cd87930d260e6c3b88afb26964534576931d0c321b24160864d268a38aa9a8cc9718624cd45d5534585824d449a292cea63b0e6c3b88afb15da0b0498e532587364c9464b9345029a05da98ec1c3030e4c741d49341060a0c24715827505a2190434391e7808e479a98ec39b229a0ea43b8931d268a4d44326826304e61df41c9853f05e24b8a9a8d2b304c207149a7c55d1d6d4c761d487711fda07149a793510d0e098c139855d263a0e4a9a8cfef0d8e3fa29a7c64104864aac9674aeda29a1bdc57687790ef6193429f854b269b4b1c66b534b859e0d241a38611269301e410a4afb87521a4c62483b915f60b047c49342a68f1bdc3bd854b19f52bee16783471e0e07dc57d828f030a08d41c952af8d064aba9a2c359192d4d0e6248cab177a4cd60fc83571f8d100699a8afd159a499c85f840103854ca63be83410a7e427a2c9c38706f20e3476d44018e8e164c99483d301f649d41618400a6830e1c1bc8304a67f03bc013522387c6488a200c2b305620e1c1bc8401060d4cf6986838706f24cca99cc6f726714cee16986f4a6731de43bd8659266f152c5fb53358d762bf23dbc7b701794cce1828307009a07c2998c35917c14cbe1ac8caa9387270c4e385c0a65b19645f8532b99ce45946034aed8dee1dec846854b15d94ca635d81c3264f0f4c96d823f01f649d41f782b68b271ccc2c953259a0e453466f532388be192a990c2d1004d4c6e2ae931b03854c7e11f83a9030a1574066909504fa4c7617881a0a6371ac435b83d30ee2061c2c1909f262d4c660db923302ce01ec22853178752425485382d30b814c5696d81c2a62715740d053119b1a0c2a3a0c6f706151cf63a0873ca4cf2bf456687a124cd4c3e299849ea61b0abc98582b288bb116c22e82489db7429c76d8392a6070ee4981530b80ea1fc2984cb7322ca2eaa983c40308ad4c16139830aa6070edc60e530185a60e4a97fc0e103514bf6169830aa5f74a9c185524387c6490a97cc07910494bde84f913aa5eb1154979c44d008a48ca978cb7f17262c341dc8b689f270ea41758f92a5df012c20152ed803e059a975c6ef0b814ba60a18eb0a5bb01ac1b552d98b06070a958c06f0421499e958864d07360d943be85110a961d4467d9267217e0e6c96c8bf7193a30e488083b7046e07e45aa92dd051d499e0e2864d07361df429f87510a9642fc8ab83a906ca1dc497380cd0342070c64e8bb318720bb42c183d5076e07e41c992670f394b9e326877d0a96153c66b52e5875206140d082ed21294b8e0d081c4a5c3029412452d185d60e4a958c35106ca4b449658b650ea207141cd92d325b24ac432c877d0a96070c61c8c9d0b060f541dc823703f24ad43ce52b1810e15741cd8be1179e2fdc0fc854b04621df436392b102192d966038bbd195631241db823703f22da41478b6525bf1d4496ec69325b7160c1ea879c90571c1441587e4a5b32ecc5b992d78a964b5632c877ca5a745345f886590efa152c66b52d186ca0d4496582c1259e07141d4855d019a068417d8278a59f0ea49678ce71756) (q (ReplayFast.packedGroup 6 0xf1497f4e9785e20e4a73fc3a903ca04dc1814e3f859e1cd41a349c9818e272268ac06d02cd2bb6576809096d308fc15680d924991e0e0368782965300440b34aeda3a248c24e4c3a9032a030499083028d633b2473580ff1df5186e2108626851f04941854005800a2bb43588b2918960ee45df83630582312c5df80871a2627344e482dd06ca4dac5b4822f0462186c2e587ab04321d443ad8fd325b63f4437386930e060a3c413823b0f5d2ca65768bbf06c61ac40438365195a2ca44668b6716bb49d40a1817896771c5c349878c96532bb43588365195a0edc5df8363000a344c11f8087139e272c0e2818507524dbc68b83d3271e42549598b3b05d64c4c67484b5021a02ac13e864d25be1b2a358caed177e00140e28185010e2ca48708aed139e272c0e28185270632b41db8363010e001468983a926de345c1e9938f212a4acc1628b3b26264ce467484b5021603641b58143064a1c5c96d83d30d612cee092813702e64a5474b4b29977e0d8c1608e6316ba4dac9588fc695db46fc5768b29000a4b2c3d54aed965207140c28aed27221de47b793830ee22742576c1c5000a0b74395809916520e6c68a914d1676021c69a87ab03862bb465b84bb1cf12bb61d4818507a6429c2c1931f15da1a0c98d92da9a2b02640c28bbd1a2a4d1c043877107a639fc7318f7d2582398c66481d904d60bc4119931f1c7e186441a8cfb09aa46ea8f7c56b1db12ca659491bf800a43863c387aa9d2f050c1b54b2985ba1cac04c800505822ca41b18bbd173e12ec0448e689653001416081c5030a2ca41b28b5d859e36fc3d581c3079e1cd42c1879d06920d1c308815921c12ca600282dd0e560264160839b0ed60714981939b165208d459d80871a62070c1b987ab0ec21d4410c8e6d1ce6396418c8cab0c3e322a59dc3a926b22e7c989808925752ca600282c10736071459492e7259d2ca61d49313019a0bec13a4b0da2de48ca48fc2b9100f08fc27447c787a242523bcc36311e9001600282b9047e18760e184e987a24e1a141c0c704e900160028bbf06c6021c62583b90f42345c97f8b6703f60b3c1e6836505063424191c73b02ba0d22141c56b0f1e13a40bc41fb977e312c9b58cad0f9a0b2c684809925e2396c9618759273903760ec822e800b07141d4800501ba07ec14182cd86ca0b3c1cd8c39010e0d8c2a5877b0dee4af2141c36507520e6c1de82cf25fe1de4182830703b204940438363045e05cc0fb8143069647741a28717079a1e3c2b58b5c83fb01ac75841fb81ba00141d4839b06c60d9404387a125424afa06ec005059e0e6c0e283a911ea23c45bf83b927264bfc58683cd0b020d945d9854b0ef61bdc182830703ca04d439881b702b24664013913b22f500161cd86bf038a0ea49819391255a4c6474b808706460264002891f1246307461387cd18824bc40fe817b02f2049418f931318721e34618854b07d212bc3be877b086e173431d86f9100e46fa002c0870ed606341d4824b05ba2ca44a5894f19162cec65292f103f647bc9d2861d0216043414580dd05061e443c685110a3a1df43bd83730dce1ca441887c7059a46d40028651017d47be3b087631d352cee2b5878f02f605e409284e12626325c2a784af0efa043423b8436965307e43b18e5f1f124e52191c087064630743e68c4127422ca4466c56f22010c8e21086bf25fe0b2c4a5894f16764e84652856b0f1e1e4438f87190d360c8c1458107021602ac3908c970aba19f475b47218a9e11cc3be4323846208bc2e591ee8597108435f87cd03f208c411781c90b964e6416588cd274226ba165c7210f1a0c8c34e82cb23dd1c8638d872123df1ebc8f7539984761a6c147534d80f2394a978c763273a397a74bcb9325e21f345dc93a101322e7c0448763273a39ac5bf86e10db6397c9648bab095e042c1458e96a6334ab4981839b272207141d493a3010e4c6404c8e630db639e49d2934d184e12bc0bd939918614e9664584af02f64e6464b534d83f24e5472d53198c6e4c6460e87cd1882142c9a68717247e4e84594534d8ece1bdc8228c38a63318dc04383a925fe1de49618951129a2cec2c093a102f604949898309060e079441a837f05a21cc498c52c383f24b0a3bcc6f70ef61de429f854f0a9619349a653a3a7224ab40e283a917264bc43e68bb9274202645cf80891cf212bc0bd939917554e862be86370a16103422a844d008a024403680f7273f466c27e539da33e3e8410880790a014ab616e872b01324e440e192ad2726021c3d08c4d195e33340fc82311cb23e247d08213042246342c090c31cce169400683ff084a39929cdc0991cc64e5e0438089173d4ab616e872b01324ab49c98087272d4e660929312a72f1e846268caf03f21d8c36d8e5f272b3e848c684a2a55b0e6c9c986e10dc61e8495092aca7271e845e05383859e4d547b7877327051d060928740a7230d8c1ac8b92a71f2d9c93691b31a112da66258b6716d232b29b5d36b19594e361c3830aa52f0d6494b538b95fa0224666538987361dea130c18504c20e4a9c3c6ad21814e1625a86990d954e0e1678f6f07961dd495450dda1ba09429c0c60d0e8947ae99c91eb06114dfe1d492a706054df631b84548d631adc3589316a6f702ac05b81a10aba33a282bc6b9004e483c82b5379896a) (ReplayFast.packedGroup 6 0xe9411b876b25fe1f3434990c319bd43ae11b9165074a00141e3876b21d61a4c97f8951129a325c7268e3aa1d706c40da837f0756488c861898119ae152c3bd86f7277d242e16681c3038a0eac002890d1216302c1e390eb059e0f349db830717ee04dc09a85811d4a1cc40a1815902ba009c5ff907988c215ac26384e320f21e4278ad3bd1e2a0c0a875c2cd000a302c1e3890b121a070c0e28be1276e1f345ff8e3b278215f4002890b121a07140c293c521d604dc09a81990e623a94901846122f60e3c9e150eb800a4cc45f081c507560c1c16293c701b20aec87553c78afa00140db8143064207e498453c58afa0eac0c2819d032a0c1c184838b05a201243988ea501a6028c9e1c53d09ea466a9e0c3ab06fe4efe1838137026a1cc41c0857d035a06548bd802708324ebc38b874f0f1a13f4349853323714ebe8cd8504859b07141d58c4b275e0b345bf53af838a312c0028bcf038645946188921124a4ebc6268c1d0f9a310471dd3950afa11649df86d31c754efe22c855d1d6e12240ca8f3906114d8e2b783c926c54ef618185e9060d4d9e2c084a3093e06c4053532b879a4eaa972cccd07361dac0028c0b0756082494d9367015633ac0d092659d6e49948694d53872e08dc0ec82530c9a4d1475b932a84130eac97282511aa6076410450bb8aba0eac18290dd03b242ec75b53bb80f6059a9dcc3730fc31f842d150dd875602ac0ca90dca76f1bdc604933787364cdc3bd53b58c9a3ada962c2cf25894ec649289210756065406480c3060e0dfc1678c1d0f9a31042be9203036d4ebe00286f7275d4b969728372a75f312c5e78c39072e41129d5c3050726076411a8252a70b1df42a58c38a6eb0c142f29332a5334a641295359810e2efa875cbe121d62dca9a9c087020d4d0e08d813aa60b007c09d52ff878e4d4a3f3c20103fe1f9a97bc07302c14b96162937504a1456e025915aa59715f40db5095810e05ca7dec7350691396e2c08e5b07c21a427b2c46d1f793b961e38699052539c625d810c9cc314443c84e5b8b02430c726c7110e124a4a71ec581218538ee90f8417093d19ee1df83c7195d0a360fb828c85e708a47e640a78a72029c22f862885df396c72682291cc10bb60828e3a85d74b740134283983a31343e68c411d4a1cc48bd920284c3160c84f42138a9a0bd2002c261000a1dbc1d49241038a070c2af8213047e0f441c992b3214e4b9417682ef05d61d443b080c701821e14340866f04de0a0c17988f5262e4a54965802685e702ac16982dd15da0bcc1ef923b1dc90bce0438e3d1cca39b47398e71021a10bc37387b6842700141798005212a1a1433d864d038a157c0e1924104c21dbc1d4870f06ca1e7c3b0930525fe4d0c10981a1026e07f4576918d010e38d2109d0950c9a001433d8685038a1c3c3cf826126861dbc920855f260a4bfc1d490a70ec61d841b286810386031c97b82d1080627245768213042216cc03c8ea495db2bb47c08f651cd94c161d4837f07024bdc13a82fb03414bde1d481952609425600281c50abe0ea4387878495db4eac112822b1ecd272604c91d10fef01c422641af835e05640a992f6860315341cc82f5825a0642130c00505ea0714130830124821dbc84a82d325663dbc11f83a9214e157c0e1870f0f0a1a04337826b04de0c2409b89c912a21fda4e4c00505ea071413083012482070c1d4879f0e1e157c3c2826b061204dc002876f0752429c11f92b3212a0b4c38787850d0219bc13789c913aa1fda4e4c7cd0fee427c2be89b08fef170494a917b0d72009c385c20f056d0c0600282f304c10bd600281c304c20f44179c7a505810a0e11f8aed04c701ac03782ac84c30c04002876f07521fdc92081c503864254853855f04c60bd417981a104c2160484f42618ede157c130866f047e0a0c959929513921c2c965c20f05591fde3ec83018fee00143b79241038a157c131878104c30ea41808261070e0bcc13b4301875209e418081a084c7157c3b783a90f0a098c1c392cb26b20c22965c3a905e24eb2131c3a90726098c18247f78fee00141d481c50386157c1ea93af0e1e3c4c3c2864d25964d0e5bf8bab17824e145de52cb87520dfc0e193af000a1c3c78981c50abe1e1418282730c9a06c49d8934304264ac4305939125963b149a8c0ff1cc54d0e9c8934326a23bd47e384b527670a2c36553b1989230c49c884b51fd14ebe3d28004a75b09cc0d041fda46607f404852ff87520bac97f53ab9c9e087c72c53a9880620d40258274a74f050c93a42838752079414153a58c221af29d1c0c10151498e1d39262a737103c2515399a7421eaa9cac4cb0e5a1c2499d53938cd64c8e99185c0a71f116495e53878ea24b6a9b7c0fb056d4d660ca8274a67301e493a4e8b884a3a2a5b4c3c916d14c7e24e850095db0ea4576531b859e0d1296ec06d25b94c660439271261f07e472c52ff84c60e4a752c7311d6138e671c8ea5020a3be2973c6d709454b2e71c92cb1de94b7e6998dbf045a373271ace391c6a040473452cf88b212a2965c22d1df94b0e0368160a583396477980ff1d814afe6df8da5044234ca95ec40d255b15e424f527180da07f2918c579261d46fe04c93a10f063ac27c9c3a91f2609a417d9270a3770e4c29c80a8a1c304ec1814fd180d6024400780fc9efb))))) (q (q (q (ReplayFast.packedGroup 6 0x2ef41cb876d064d0da60028175024e071438787a5014e0d441d6855f0f0a1d8c3b082cd06d202ac95d81a086d3049c1d681c50abe1c3c3c2864d20de05d2166c64d057619ec6058be116e6301c04381f90d321f3414a86cb17fe040425a939d1d822fc49878487139105d6093879f014e0d946268c1d014e00140e182bb16fe021c3b187510f9a31042be8175081a45ac280853303561282093c0a706ca049a165d2dd012507ee2ae83ab06d1049e0e1812704320f5400281c507560aec0fd8c0918962efc9b58cad010e4c6472c91d723a24dec76041fb800a070c05382bb024e08643c382dd0ed6499c04c81fb07364c0c1658237272e396469883730ea21d843d08e731cda2d9418c9345043e2e4a165c09917c22dcc9cb930e83f72f3c5bf8c270f424e1c62486930cb2187c36441278386068c0538351059a19ec3d587630ea21d840938d17177e021c0fd4127859a001405381a3099208dc15d876b074a049c5e088f5172623c498492ff0b0211643e6869317721b9424f9395082e487a093c005014e068c16684c9046e0e9433d82bb06a2021c1658caf1cd6253c4a5876b05ba026495893a1194a32742b5854b0f1e1e443bd817b1b8e3f2c80986010e321a6c2e3812727710b2e053800503461324043916505760b740fc82cb15fa33ac3cc809901b24c3c7d086f98b021a42165c0a7000a19ec0d184c9074a021c3b5823705760d4416580991a624c3c739837304220c6c03c8e44899319ec1a88c0b17c22dcc04381f90f9a0b2c5ff809925e111768eb91d103410b3600280a70576313460e8b7f010e1f3462087ab0ec64e840bac0991cd5029e053879f02e90a0e266853c82eb029c0e283ab0abe1c3c3c28005059a05d41418237038a029c1d5855f0e1e1e1432680050f4a0afc33d845d195e0e5c1ac8dbd1b764a641b9445d846e071405383ab0abe1c3c3c2864d000a1e9415f876f030a1db422e839727560b141b9851d1b763b64997445d846e029c0e283ab0abe1c3c3c2864d06fe0c140ec8341872e094a193c69925fd0a0e0e28175014e0eac2af870f0f0a00143d282bf05060b3616793748507302c60386990c9a4cc47f98ff10c824e9435e86050c1e0d047f68fe723de1b2c2e384bb080d05d605381c50756157c38787850c9a00140e1876f030a2f3c1cb8175059e4caa0bac1c3000a31345e78397014e1e946248581038a06142af876f057e05d461884590a7a249449083ab0e1e1e143268c1d06b21f3462084cd059a4eac1c38327034204dc1414327924a2484064873127610b361d5837f03620c1c1668ef5024a3b14191c0ff02f50b361d580ab032a4a7a0bac0b7096a478c5bf40a7800a029c1668323057e05d460482370772070c2c183d5064e1cd471f879d03ee4ad2193c219195a0d649b58fc682eb029c0e183d50b060b3400282bf06461dc40e283ab030a13240ba82cf0e6a0b241a483930f3a4b4c22e8ead0aba13ac9ba934e82eb029c0e18219038a0b341918175000a0afc2648659074a1e1c16e877d0a9632741938359197e3f1c25d80892766042a264c175000a08dc8b283a50f0e0eac16e8ce7064e0ee42ae934709924cbc16790dd1aa60c12264ccc901120e946dd8e6322e64b7409b809282eb00143c383ab05ba301c1cd832717d212ec044810d0216453405580d917e20dac2ae8143034204940ba4323800a2f3c62582cd189219640028bcf074a4e12166c7a1014f029c3d5420983a2075c18240a783860b340538d17000a0f1c0e283ab030a082465682cf079a0b2467e8d090ad6131c3c8878f0d261c5c1a4814309c610149b34209800a0f1c60483970b021db411b89cf139607141d592ff06b21f343498d09272a0824674855d08b238ec24f92bd082e487c8e24209800a30241cb8237038a02dc10482570eae19340a3c2bb0dc9045625284a308be3cca053c2cd038a0b744858237074a45940538afd19d60ee495083a521764a5c97240a783860b344859165038a001408a83a5059e0b241d583cd030a0c8c1838305026e04d40cc8195099203dc07880a7028e438c24544c98b020f340db814302b2132486186d31d6d13261e38cdf19ae41e40a34323879a0b3c37b874706920d1c0d581d31cb6411466b42c9879a0c8a08ac1c3059a242c8758114828f26044c28026822b45941d281c5028e0b242c083a5078e08dc8b2811512a2253464e8c97194a152c2ae856b0efa19343c890bb1d6e1a4c16880c9269504562c083c7046e45941d2876b030a132406c81150aba11643cc926f0d2642ec24f838b05a60b44268849a899316049db42c98dee1d1c3bd854b132e335c64e8cf31cb60d64391814d03563d520a3d165074a071400293c1028e25444a68e3b192d051e2be83c7074a08dc3b580052786036408a879924de1a4c85d924303ae38ea08ac3c7046e45941d2876b12fe260c66b879906b2152c14982090d3602b4058877b0dfa1be43f381270992051c1648114a78715f41e3823722ca0e943b583ab036e050c97f86930d36430c4bf898319ae0d642a582090ef602b405886fd0df24f0c162832106e606043f353c3a1260c1a9e0c6f72782411464e53c18eb20d6415d8feaa1d7070c166890b21d607129dfc185213e15744c250eba2ca43ac0d881b506fe0e9411b93b7129a325c72d90baa76f) (ReplayFast.packedGroup 6 0x6409f4ff1801e007c09f4fef818e0682129c37305c2094a689c6eb0e29049e0938ce91812196c6894127824e195c9964127824e301a7d6c3b107253d5608f853c9e6f09d43208f338bca1a1a3cec021003603f239ac7350f390a46148834a864b0d541924f158c9a09e2780c57f0b821cf435a879c8273011c09c4ee98de6133416d4ecf8a4643c2739c3bd0f21396e26786f49c771d3c71d4e39858e38e271dc7590de938e61a992169c6b007c00880d09b8f103422a4d5386a632b21d0c3a122990a4606c82909a63169435e429183ee0a42657c5ab22fa03646574cff88b20a7c2524caf8d260ada626c6090b81307606c921486434224288877c85531dfc67f40a585520292098c373046a49d407d8143055a07dc1904129825204c43dc4bb9847e4294594c277009223d62ef81f286db08ac7f64295a6c60e1c3bd4291852a0db4148439f8aa638ba099c39f0a9a04cc0c8477b879243421e0c77f17ed05461e0815086bb014479b435786ae0d7462945ff8022006404844c9896a3eb2175cecf1cf203fc78040a79d8a4d4477a408b8ef22ca40694005838a022c05381c3000a2ee416184c90e1e0d9417544c981161e7c053876f038a06141d681c307a2429c2af800517721dec0d08135026e23d438782c324ea160426481fd213e08d41c385ff16ba01e417d876105622bb4960869316e62f045c983970eda0ef4937477b875a157c38787850586070c1e8877b179f06549884bb98f4a022a5b2c64309512d761d693750f0927267828ed501fe3a424a8c307009a0c1247ac1b3213e4a523e1c1951e291de600b800d01a51c4e2b783c9034d1aa61e492768b570f24926417596ca010c181408b8f86022c0e18175014e0b3c1b281c50596061c1e580050d5216ac1e583650d520b3c4bf89850e8e005447a8779068e02440438d35052d1aa600990a711e202441b180871a69049e3308ce68117049c0e281c326b2001460480a70116344c35486b719d11aa625a80b70219022e0539361177e001460480a719d202dc04581071996036493a86ad0d511ade3d583178b0603ec22c86bb0949049e0e181c502ea029c00282dd05861e8437086b7024e4e2c4a8855d03f61c4c3e6808711e20c5c5dc46b783864e4435b490d8826115218bc317035624324a8c08726112436901872b848a030c8f246b796ba029a354c58107564e8425284a30a4e11849dd8011026a034c0d0461d8dee3ba212dc40d041f15e49cf4175841e0d9410780a70ea242fc0ba820f26b218720bac20f0ec21d8c00281c3038a029c16e86a9010205d412d878722ca1eac9cb8087247223c45c98bab0f9a2ee422b8455272a0c5c1f991e103561a9415846a9841e1d4405390bf041e18763b181c3014e1eac1e880fb237e39aa18bc3d10afa06dc07a80ef03f6254401381352339083e0538005038a06141d5820f059e0f2c4bf83171396273c0e1898505d50c5e0e2820f014e00140e1831705d70bac16782cb07960eac0c285ab860e04dc09a81950bfe16ac99945ff804e4a5412291ba862f0bac1cd86f713920b3c1d583cb030a25fc4c242eb8796074c90681ab26350b2e0ac8fe2841f029c10787ab0d76029c10782cb070e070c3d59373183a4c32165c2cb195a0edc0028c0906b236ec6df8dbd03860e5c4e789cb183a07141d58185014e0e4c11a824506e64374762937b024a04dc09a9295004e3bd407f8e6302e601bc18b8fc68597307405382cb03860bac35d83872182029a175c20f0f550b2e1078c1d038a0eac0c280a7000a0b744bf81c30bfe0c1c1828137026a06640ca81d105d62bf462687ab0f0e160c395909f05964a5416642eb921a4cc494a8dbf1dea3b141c980ff048a398c17587aa8bff001405383ab030a25fc37b861d0d5231342ff87ab0b064efc65786b70e221c245e74caf8e8e4b6a626cdbf1b9e1964997461d8bc21a22107c20f070e1874053495185a20e2c0eb846503f64efc94a4323826e07ac184420f983a07141d58185014e001410789cb139e3024656839703860d646df8393046a4374762937b024a04dc09a929506463bd2354c6f7266d083e60e81c5014e070c10786ad014e001435485ab0b664cf2354c3ab060a07441838135026e029c94a91f505624ce4013420f838a029c1d58c1d030a1c44384820f0d521d645e7895106b23faa5e7c97f0b823b6c4a683591b7d083e38487110dee070c00287470eb24cdc1d2820f139341144cd420f814e30745e781c5075606144bf85c113922f3c09b820e9393071405383ab183a00141818b650022003402481a10a4a148c4e482b1036e478427d816698930e6c822420f826a4a548fa82b1041e009a60ec7d9014d2fc6122917a979f07540e982ae849f3fbc7bb824f1d892d9618193bd03e12bf62f28688939303ec0534985859e1c4438492a892ff1dd48d3494f8d661ae42e0494b8b5e1a22492c2350565242e0ac8153004d1dee1c384c981f649d4264807905591bf61838305009a035a18dc3c30ade48fc18d81a68d931dcc980467b808e012418444c985660ab41b4c6110fe1096e9ac9267272d0296052825a82eb021c5b94127810e2e4a053c1270f3e029c1b28174859b38d471c80ff02063b1a0bac175024e07142af8005075a029c38787850ec61d843d282cd046e0da40438bc11726)) (q (ReplayFast.packedGroup 6 0x14c36d86d7012a3f341688a170b150b461d587a500a6127435686d70f4211542288759106a0b4409b83088f3b16140e180530db6127435686d701ee06ac3ce42f795da0bdc6e68d33044a369298cc52f0a72127a977c1d103aa42ca962c08902f13e4e219904c979f061c962414781963b8c24640538b0a070c0a3858500a619f45bed2c90389014e0d581b101ee03c42c08187028e161402992431f26071437083a916fa4d6c9778bcf06054bbe0e882691da13e4e37083a90eb607145be8f9326b60c2c5e7d13d026a44ec85942398eb20c1a029c1ab01ee03c42c081470472161492193190dca3dcc5e78585038a3dcc0d581b101ee03c407d92ef2636014c1e2875926412f3e1d4875b038a4c6c029935b179e42cc0ea8ed080a704dc0638052a6433ee450b9006a63707446c681e51da14c663b087570dba38ac0f283c4a617012c8ec41938732064a981ce911eae05ac79549a783aa09da2fec5450a82269a291c5e50d1d051e11c85850bfa11640e281c303f615742c080fb0a46490c0a380f703f603c49ad81ab036203ec2ae83ab0cd23e7c97090d32606065429a81230e62074433c8302a5f729ec2558a6ea5cb19ec8a34ed187561e549ad92e490173a447ab816f20611e761b287510ec6084480990011cd63d3480d8fcb1da2089440545fd8b0a070c07d82bb038a06c42fe81ab01ee03c42c083ab0472490c97d922925de4c1c7e68a171cd240247f48ff91e963f242e484330f394c1e31686330eae1b7499981d7070e4c8a97dc2bb0f4a1d843b186e525a21e5495052efa31a166c7d352ed8a8615045384a17942e4bb450a52299e760fec87d85e706112e067f48e6904423f22508c16f1ead148e36e919709110f160e180f7078910fe017827e878b28440e242398f4210fc29187a526fa18dc3b1875908a208e41d48b810dc20ae477182d108b2123c24f82690b020c2494b91e685a30f7c06c883525d6100c18285ad0b4a0b3c168930b0e620bbc93983c49dc7014497d4b8187521b9477185e3275220d49a04239887e18dc228937d0eb21d8c2c28f390612013c5c0823905752e062c286e50bc648a420143c597020f1458952358a8615044bd522988b2127c728c5810385148e2919228887f4c3c21f807707c2161437186e1038606c407d80f105764b245be935b1ca2283c9aa8759260d39469ad83ab030a1d6c3b18f9308ae0c2c20185ad0f292df609b80c703ca014c9bf875b25f52bee2ad8488905b0b4441646798eb60c2a339c6730cf2100a21fc43f261d20b61c582d315f510fe03b83e10b0a10fc41687630eb2284650780f10385283e1d5935b060e0c140e88794905b10fc1d58185081a01dc2c286370dca115c41685e308063b8c2438e51034204d48f983e1038606c407d8ea51f2a429c5768d511a6648d46e247f58aba122221fc3ab0b0a04dc0fd87f5087e1e943b1875925d60c2418381e5058a0e1c16781c309d247847e68b7d0a3612cc78f8e6902e23fa228dca110a36283a5becb710a362df23fac6370b0a070c07d8f9503f61b9422b8f69106a1fd2968c5ad0b761a3a7ecc5450a8629e207ec00f001a03f23fad0131d9239ac7bf8fcb200e405c02d87f48a3b40e473d8fd7044a14727c8d05920ce10b47484e2d875238b27b9c5e307f53da62f192ee9e130e641cb839b1575395e2b481a685ef0bdc96840e98ee20b3c0744e519e723c2422b42ef9cae3da4728821f04560bba7b4ce57045a088c1774e519ca208947b44e579cae3dcc10d822705dd3dce7ec821d1cf9395e7c88f730442395a50bc4b90956285a7dccfb92632087c1158e5ea63339541128f709f733ee474d821d1fc14bee1d4804b009e4bea989c5f10c493f369898fc71f9a08b472c5313a62639b41118e62a62708941108feca623107c2d884d0a27f44fc13c8277008e4e32279c4f309354c3e2c281c4a61b15149c45309897232ea981c3ab030a4c06853932107254bc633e92c8a453149c24f4ed1a02639ac21690008bfb0eac0c285b725c21b2228dc3b9072e08dc28d85868a3b3f5c81d8ed1206240e481485fd102d0f161e292288a37146c28e8372a5db12cc5cc52eb8a8a150c2a08cdaa5cb0684013852502454b4e2b49088a58314cc25452b59fd639ac0b88f20a5433d34735816b1e414a7e2b285869e07022425c843681ff3c0c73d80ff1da14a6600b92ec867b061c19e81b6a2173ce4885916909193c561d39269264a02ac78a52178efe29fa856c5d921591f7e32692c88f3b016c3ef40238f3a008c2e0433d867a0e4a1abc35717260d4c5c54d539aa631f219ec33d242d4a5e00f801901f949de84f92eb0a79008e89a802301f949be24e844ca4cf075c012801b02c60d3a926c2db0725485e08e86f18de20b6a906c52522d547d62f08714a37f0ebc98950c780f2431a604c21f1d250a561e5829487830f046044ff39fe6475a8ddd1d700823fca11cc0fb038502b611c80ad04ad469e08d90e882630f440985195809a09d2811c511204545ce0ae9274a22b09bc15f50f1a1c61c5203fc15b083201fa875c39b0ef9438e39684cb09f543462bc81850aba116475b80c90186480c86883850a7a13343989195004d437639687370cd543462be81851d4a0654860c4cd02460e2c29e50bb8c26445283cc4af0219411633e92aa9fe7) (q (ReplayFast.packedGroup 6 0x201e29785390949199e2bc84fc8a5714ac960451d80f6107a24cc017001a033a241c6170b81014e0298eaa85634a3420f420987de13ea045c22b043a3f7a029c4830562082436d808b07521b4c3ce86d70b02014c2c2876309321a448cd84a124520f8c3ac874f1cce4cec94944998db60ea4369879d07c2393471581e725264e5428744838562082436d86d70da6022c2c080530ec61d643a784830d22269a241ce2b03ca079c1d4879d07c21044241929305e2396c09d80272276030413d448387521e74715830703ce4052158c2090dae1b6c24180530d5a1a9c04587c31f9a1614158930689071614029808b04120ac436d83a90da61e7435186a70dae16043ad875109061a448cd84a11ed24cec1f18e670b81120e2c2808b04121b4c5be83e100a6082435686a70f861d441b2875b0b0a022c15886db07521b4c3ce86d71ed2399c94982d3272a396c9dd91c485631b5c9be8457082248e436d83a90da61e747268b7d1dc60ea441a849904ee120c716420981160ea42c080530b0a488c86182b10eb21d7c3b1874f0412147437084a5094614cc99d86671ed2143c73391ea8ccf128c9cd84391cce399228ec08b07520ac43ac87630412160402992230b0a147440386770cce128a403c2b10ebe1b9217cc2f9100e10b42198ff6943739d42128e76900f3ff421390028ce740ac213902e8ccf47ac287451d87521d643b182090ebe488c9cd84a50dca19ac29982d31c750ac602985812186022c35f85850cce0ac437086e30572128c80b8807245219cc17782690a3a286c74d82231cbd286e11682211fc1201e25190170b021294293875b1ed2201c7dc8673942e19ca403c3a90b0a09a417d92e28563286c04580530b02439c2c28667218648a4158880720263fec7358efb2002015c8c34807a02639ac1168fea85631614029808b0cce286c40390170b02439c86182b0a3d74e5420b8e649ccf1c4473350e7a4460ea431686330e9a1d5c36e84a50f3a14cc99d8e649ed33b8c1fe4e6783ce17b2732c5c104864e4a50dc7610116201c2c280530cce160486184a509461b942939017264207141d482fb2759199e2c090c324460ea49cd863726fa129422b84110a66117c230883514361b84991875b1dc6100c9ad85ad0cce0c2a50dc6e5143619dc1d48f69106a100c977804f23d5286e33b83a90eb61d4499d866b03aa4ea2339d06b20ce3c147488fdd209a0a2c2198b7a85f339b473284251ccd07ae2d2841e81171604029858501161b4c25284a32446430c22f846103d61e943b187590d1e4b442f28309087e3ac40e2807b0f2907ae2c28053011607ac3698581094a117c86184a30dba0be43d2868f0e2217943b3843f21423ac217cc0530b02022c36990c30b0a07ac252845f09461b8436e87a506ca1a3c8f085e5264107ae3698581094a118422f90c32446128c36e939b08220be40f584570eb21e9434792d10bca0c24333c795038907ae2f1868f0f0207aa17cc6d30b02129422f90c30dba1e943b1868f0bc6115a0f5c3ad0ce620d4009804f25fa199a045c58100a6161450d82f90db61b8c86184a303d6022c15d927509de143a045c0530b020be436d90c31436161437181eb26360aec0e284a324ea01ec1e887110e121604252846108be14e429392230756439c08a89850f2a022c0d0531b89461d9c8509275057507ae2c084a508c2117c29984a324464e6c208932308ae1d3c3ac933b263607442e081eb141e0712991c83526361c2438885c10026100a98dc1c5061204dc50750e7830e429c1e882baa01f0eb43c2451b8ace3f12158d22905610be62c281c505f2286c2c080530756146c37290e70d4e1f0c7e6931b0e9e1d6480750d188c21282807c5810b0a143c26f880d21a2285a406cfe91cd23f24808880d201d4c6e50d80530b020eac28d86e50d4e439c3e18fcd05f24c1e80390131cd63bec21a81031429146e31987570dae4ccc91182d3260d0be62c282f9038910fe1bf837506090be631b90e70dca1e9450d8053087e1d3c3ac850b0d4e1f0c2c082f90d224bac28d47c39f1208541e681591d61146e1d585811f9a0be4250845107c6118479c931b01a60c1416682c50a350be62c0818707c21254208931b141e1f0c054838105f24a6475847c38756067441687c2a6370eac0098951064640561699292887f18dc873842105ba115c22a8f391f2a3f3480390131cd640547bf8fcb0b8a17dc21f922ca02f3e8490a90f89447016c41e4a1ba61e16040c3805307561d6c50d86db0576488c86184a5094649d41e885270a72118410b807b056e429c3ca838706164ca40d04a1b8ec61d441b287610eb6160402987a1202e1ab47c48a1b144643462ae8eb7032a1a442ae81fb075616040c383e1092a1fd48ec8e310b5a0c2c868882c9447401c73590131f96089450b4a1b8842115c9d08f3915da401c73590152026406c77d8fcb2032040c02b85cd040e288c3918a1aa02f1d8437242b18562405c7358ffb20263bec7e58433051608945bd51c59cd63fec80a901320363d3477d8fcb00ae173c219831f044a081a89fc01f0022034a4d3c45508a21d6441a8e2a8f3b07444d34499875244fa1e2c7631b950b462af878480a716140e2879d00a6127424c86d30b0a0eac16881fb0fea15741ef83c50eb24df48e242d18f3a) (ReplayFast.packedGroup 6 0x10143ba877311c61704317c605263104ee2ef803b1bce1fec3ba877303a2112c09d86c31be237043029315231e36a22e9cf191b81112e20286d7263104ee31b88fb22ed00ee99287fb0eea1dcc0e8844b0076177c09d846d1fe62e6209dcd7f0077112c09d803b264a1fec3b7862f0bd21b542fa85d31c2213545db8ba70cae46c22e9c62b215e174a36ace0b1c4611b426a8ba68c5f112c2e7813b00764c941ec87fb0eea1dcc3b7877103a218bc36a8e0b08da2ebc47488e5176244445d6864f0b821fac36185ef100a38843d791290c1a36cc712871b0ba11b56317844b264a1b5423686c717591b5622585cf0ff6371478c8d59266242dc409927e8c5f112c2e7813b00761fec35f86d50bea18948d8881309aa42dc315862e8dab1afc22585cf027600ec99284050ff61dcc0e88e0b08da2e64474911108a21fbc021881d03e2092c19992931c41112e09d93250ff61dd43b7844b1c1a179434386bf0dba382c2fa91b109aa18be70487591c21112e99287fb03a21b5422585e90c5e1dd43b9876f1c32385c343862d0c6e238c2e0462f8a7214bc29485351dba38646c68d5a889704ec36a84050ff6112c30c844d1736135470d444b82761b5499284050ff6205c22584d5173623b4226862f230d1b5609d93250ff61d6436a8817089613545cd88ed0c5e461c70f462f8eea1dcc3b781d11b1a17946af85c10c5e1a1a40bc12506fa14a4055846f03422e9c0968aa28dab4c943ac813b0bea358c2378817174e1b1426a8dd31c661b547144d6382764c943ac85f50ff6112c26a8ba7236212d450c4d4da2524c622e9c5f50d8e46aa225ce291b1a358a09dcd4d009a4c9420287fb0276112c2e98d591afe11445cc84771afa38329c3c5df0eea1dbc36e86869fe723a48bb45d39b1a38342e98dc49aff1d7c70445d3a64a10143fd876f1e3209a42ef845117462e643308b6e889704ec9928dc5089635640b4c26902d1112e09d93251a9a3fcc706907b1c22174c3fd847726622e6485b8d7f1026112c93f8e0aa66300dc9984ff3809a35f68b88dc4827735346be846d08de3fcc09d52058d0e1b4498c51878bbe461c6b04ff3809a177c7f98d8d230f3c646e74ff39ac245c46a8413b88de11b47f9813b0132461c6af8d2100ba481493f51879b1a37846a2816f2332362a09dc04d080a11448c385ff0275461e237804d012201540ca91871abd4e168e88d609fe741ec20287fb0ede3efc17d85e51c524dcc7f984509afb353499288e90ff62e6402684050eea1dcc0e892591afa114292cc5390a5e4964048537f880a4c626bfd32511d21fec5cc84050eea1dcc0e8844d1afb177c8bb4d4d9a9a1d8c6bb4d4da64a35d49bf8d770eb235d420287fb0eea1dcc1be876f071607446bf830726e607cc00a80430092170469284511a9a17ec3028d7ca6ff0df43b7838b0bca17a49de8d7b1afe11b45d38baf0e022e1a9bdd10f0eea1dcc47185c10c2a43fc6d4537397462e6c3808b849fe7010c17d8ff2a6cf1c6c8da535980d2158298ac7750ee20a7c9d24fbf809a3efa8d6c22123594afe3b092bea5fb1d7c69f51778c6217023fdd2fd0ff645dc2108e310ebe4c52992c5390a52122c6c68488a64737e469f842b1c114bf697e87fb22ee4c8a990d3251a72109469b52fda2ee1fec21092fd264234e297ed177084210cc21692fca237446c69d842d1bed4c6e8978f3aa2ef10849ac917726354d669ac935b08424d9c7188deca6d74d6c6e6512f8a7214a4696912f091d4d9e9ac8421086a38c46f346658c761b04332531ba6b2108498d5359a6b210bc219842122ee34ea9acd35b26b2350c2109176a6b707442ef8c4ca6b310c470553298ee61dc43099328a44f478491390f8a6a34cac6ef44019bbe375c6f18d710d8e1002952c0310c55120e3ba877307c2120a331c81b254a198a1a1c4f106854d3e3628dd086871dcc3b8861506861d12977d2d525de171c6e952ef9b8a10d49778624a69742bc2ea534785fa1c5257ec5970f551b5636a8afca6471084991534582e235e2626c7750ee60f84626533d809209a48a3533987c242ea99bc02b005a35328bfd17f23594cce0158105011d463e3ba87710d7a0a048c7533188ee4442997c6db1b6d4cb60b78d8a95fb1dd43b7826b15f94cae0b78d88a65313b43a25325885a10cc6f253239c624b42990c425263738c469b53159a7e37e42138deaa60f37ac2178e08a5fb38c46f252ef8d8a370c971c60f1ba14b563ba877303a20f7c2f585c0a5a337ec6f684271a854b062e485c71be529de9608a950cc229da960c65b0cb229e293fc5c9084a458a2eac5f70c4d08162fb820483c715a42c44039807217540f1525d88b6123a927c02f249d44be1348f388c07180c8975239877a15ac3c7522983b60d847bb4a6ba45229ac2558a76a45312e42598cb8a44712dc25e8a64a3d72e840448a1e96ef196c5bb51078cb2441a8e2c5590341439e1cd92d4a01f1c3c80742b18562128a817c5410a8a2eda71fc3651c7d405601c925c97e303cc5f84e5b85b2396a123c6b3048d400e017825e80b3089402c440b80d2102a7fec55f24fd3a8e0398ea29fef0eac3ca935b06153f8639d84fa9c9b13bc28e4c21877a0ee41db8c209c773a142178e9a9c5b39a410e8fc89c5714bc2504b7d877649b24d3c0e12629)))) (q (q (ReplayFast.packedGroup 6 0x492c6d2403ba64a00ec05f8e0c807700ec6f380371bee4d6c70585c90ff6019c707817522c1019e04d8ddb006e37dc9ad8e0b0076379c2e487fb0eea1dc4307844b00ce1afc35e8dc504d20a7c6ac8dad26964cc2033c03b03a21dcc3ba80371bee0f8430785c103d2079c9ad8e0b0136376c22580671c22379c3fd85991026204485b80bd1aea05a42fb85f31b5a384c03e83ef1b0a05bc8eb8d3a82d338446f390b7017a35d40b4874f1c1105a66ed8e0b1c22379c2e483d70ede384c373816923c236b40e5856106261ebc8588651172d05a61c2838b22960d2204dc0371bee4d6c70580671c2200ec1258de71a3a1fec3b4809b1b5a478403e830f066e384c0b48e0f230a37120b4c5f30dce17241eb863b0d824584393881310221e2440d90b7236a20bc33280070e5211a423a82892321026e01b8df700ce384401d8de7013607a49ad8e0b0b921fec0b48175902642dc998860282d3175411287cf1a75026e9ad8e0b0bee072c2e483d707c21fec3ba85390ee60e44297852903a242ec7df85c11c2635d430786e7017a0cbc7074067806e37dc9ad8e0b07c2379c3fd87750a721dcc1c8852f0a521dbc0e885e9090642ec2e085ef0c1e383c36093471c2636b42e483850716376c1a38223062645fc5c78d3b0882382201dcde7006e37dc9ad8e0b0b924c943fd837d0ede0e2c0e8803b1ab205a47068477266242dc40980671c2217a483d85d103de1efc2418baf16e205d46d68659249634ea033cde70b924cc485b881308ee0f5c04d8ddb22c2383c0f6844b00ce3822225c22d0446371469d91fb1b5907b63b78baf1976382411684411a7505a63ba876f0a45026e3b18e088077379c3fd804922d207c416e85e91c2200ec17d8d750f6e1b9c3a88e12807700dc6fb935b1c1601240f885e91c2236347068de70b920f5c99287fb0ede1dc46ed803b1c12019c5d18bc7088214342858d3b177e2edc5dd856702de134c271406780ce1d3c7094067a50a1b9c2f9881100c7018c5b888dd0ca21eba031c6530cc223943d74037a64a019c01b8d591b8a101429c852f0ba500ee6ed822d1a7605a46e24037a64a00ec03180670896382c202809b017e00dc70685c90bea1fec29c852f266242dc40986d303da0bec6ed82231b5a45840f98e0e8da7172499890b7102611dc708876f1aea13545f68cdb0cb2188205fc13b1b8900de125806300ce112c70585c90ff6383401b8e0f0c761b0405f8d5908ee1e5c99840bf80ce02fa01bc067006e180e6ac80bf84d2371201bc0671c1a092c031844b1c16172401d84050ff614e42978385006e11dc99887ef03e61f246d682251a76010c7888d6b013a02fc0c69233036e06ea04dc5c90ff614e429785e91b8a04ec78c8e0d1ab211dc99887ef103a174412586651c1e07cc6d682250446026a2e8c5e903e207bc0218ddb045a34ea04dcd3b0136376a225c4052632019c20286d70eea181429c852f0ee21af425082a51b89019e0319325080a1dd429c87730a5e1dc40e8937f00ce177c30285c1002a3dac22586d70d7a128404a82a501f6373c1c2877108da264c5b488c288971dd43b786d10d0d019e031806708da11bc2258e1f1b1a357a225c6d326fe018c033846d08de1b6c99284050a7214bc11c8e1f1ac2174c2254067a6fe018c99286030daa373411c8e1f0b9e1fec98a8db300ce4cf42e88d5e8dab180c99284050ff61b5465c84510086203c03346d5a6fe180c3699315264a08e401d84050a7214bc3638db5044a351478884a08da7112c9bf4603a6fe1b6c6e6937f0db6112e20285390a5e128404a8da50076089422545d3809209a48a384a08ba346bc998444b9e2234ca11cc7750ede3cca031d325080a1dd43b780631bda177c11c92051bdd08e60318ded1bce10143ba85390a5e1dc411c86bf0d8637c46e0860508031af415284a084734dfc32680631bda177c6f393250eea0e3c3b9837d03a218142e0801503e208e46ab827b08e61b644c5423980c637b42ef85d280cf101429c8e2a80c7379c99287fb0bea019c6b480630ff220546e0813b245a37ba09dc7750ede1794135868e80cf00ec2028f111a6e08946d48095263100ee99287fb0076379c0338d7320f604ec6f685f5258208e46ab8d8d1bde1b1c3128811221e018c89e8d6880c7018c8794239807604ec6f680671ae601346f39325080a37048b88def08e61b1c5d686db263104ee01d93250eea1dbc2ef813b1bde112c343406780764c943ba876f00ce37bc2f286870da64dfa033c03b1bce4c943fd87750ee61dbc3b881d10c9a04ec6f685f50b8a1b1c312881100ce238c5d18b99174219842398b6f1aae09a4372823926f644a46fa86031b5108e63fd876f0bd2079c9b98df280cf00ec09d8ded0b8a17d43fd8de70d8e18944088805024a10143b98771089a114403385a50bd208e46fa84011b5217442859192880304943f98343080205b46c14239807604ec6f685c50bea1fec6f386c70c4a204499284050a7214bc3b787710c064dfc6d481f3812a1282033c13b080a1144021844d007637b42e285f50ff6379c36386251022443c992837d0ede1dc41c581f30daa37d40338d8326fe180c6d4861121be08e2301d10f100a0f640e585d10c061c7439187af178e19445d846d5880a04ec3a7844c82771fec0e885df0276) (ReplayFast.packedGroup 6 0x164484f430f87c20f9492242fd858e0c92144c58b03e707cc1ef8288847308e42c342fb856204cc4cd42f787be0f84227801d002a0242158c86d000a24f2144d269249202ac326848d24fa25ea11cc5670aca158c1f083e31382127c35589b7097a219a0f9c3a70e4249a20f6c7710aea427a0f4c4bd0b1505d6109896482d3406c2708f4c827710d42e480312222448402b410fa34a10bc087409b86623eca047c6410c8a0aca033c5a50b5e1a2a031d305019d015e02b8103086a023a028c5cb0c4900ee1d28659243900de3208d310d0d00ae028800724a23cf2003c02b000e20d48978dc4805b1cdc27d402b80c600dc003802b005a00ec9ad936b1a5a387a01dc03b000d00b6003802b006e00b401dcdfd1a5a370a016c0070136074400385eb0906369400392d50c1e4d3c1ae816903a217ac241861900ce00ec29783df0a521dd429c8391217604ec17e802b006e17bc3fd805b005a023c1a6881525dd05a600380371a8a34b4699413b827634cc09d802b000e4b540b486171b8505a609d802b02d24dac6e14169827600ac6e1800725aa17ac1ef87fb0eea14e41c8852f0a52074485d860f269e36fc6d2805b107a375209dc02b006e001c98d8d2d1bfa10e470c402b800e026c2028775000e0f7c3b985eb1a9a34cc01d8037000e4b542f7835d0ff6373c6c68d51005604ec033911c827718146e892bf0bf500ee01b81051b9e36346a8402d8c32001c2f587fb005a00ec6c680291af620f47df8de08077001c2f587fb00564cdc7df803a806f00dc0b48d3300c705d4031403b9abe353c6b28a231aa900de01d8081000e4b5409d816926d618bc22a803682d3026c003413b8076020400392d50c3200dc20784548077001c01d809ba25e20d201dc00725aa00ec3088037087211142f7835d0ff6026c36385c500ce1894408910f1b8643fc6d2409b800e00dc2228dcc80cf02041c78391070a0bdc96f403b800e00dc21c9318806f38c4003c03700ce3e5403e80bd006e4d6c6e681d1006e019c24185c323c204ec9ad8007010200ec3fd86c71b824a9485b88130b324b7c19b8dd50be61882033c09b1b8200ec09d87fb000e00dc9ad809b1b9a1b1c95290b71026019a04dc13b006e4d6c003803b0ff6026c6f680310b9e11b488887ef100205a43b787710982130c2c286bf0f5505a601b935b000e00ec9928103020a35b499e8d5e813704ec003803b264a1fec3ba87710d8e17140b48da90bee089402d924b0136204414088050b3e07a42398d571e324cf42d28d691f3237c436d86bc83d30c3c01b935b000e020499287fb0ee22e645d88457265237d4391850b175105a601d813b0d8e001c3fd92a5216e204c9258169045a369c91685f31b721d546d741698ff6001c09d803b0d8e4a9485b8813249611b49928bad235617c4997413b806e4d6c1f0800700764c943fd87750ee607440b4813b1bde387c018846f1ac207a4713860f0b8217a471481ed1b6a17dc112805b1b9e4cf46b78103011e0d3440a921883db04ec01b81e91c4e01f48c28dce83d304ec6e7813b006e07a46da8f950d26025a0f4c13b007605a46f7846f1ac200dc9ad8e1f000e00c499287fb044a3e2c6b7933d1b9d04ee0b4803b264a363409d81e908de35420f4d325051105a699282fb006e4d6c99281e9000e00c4040803726b600ec0f68457264a1fec2e49105216e204c0b481f304720cbc35f931283e717240b487fb03e617546da41f38b9205a401b80070ff6074424185e91c524a14014875506864cb46f04169806e001c01d93250ff605a41168225027637846da875500fa46140148e270be61b1431041ed806e4d6c00393250ff614e45cc81690276387c1128db51f2a185c03e9185053a0ac20b4c03726b6001c0e88dcd1b9e08942f284831b4900de992803702d237f409d8dc282d300dc6f281691bf600ec003808108a24c943fd85390a5e11b49528b99216e08944098dab03e645846ff4169800e00dc6f28031010200ec99287fb0eea1dcc0e885df03da37f42e7846d22221fbc40e8169049607bc6ff86050b8225843af844e83df1b0c1994169806e379401d81ed1bfa11b400380310ff6173c88887eb100a177c1eb87750ee6074416f8f6b002a1704303860b02d2380c6d58e01235a0bf46ec41eda64a4e1a003c037000e4d6c0f64007806e001c0f6cd3900c7010c92c4007a64a001c0f680631a8a04ec699406383de018c70c832f87c24c943ba877303a2179409d92e30b8107be99281ef05f737bc144c13b1b8107be3fd85f100761b142e48621102642dc8d28071264a4e146c6813b1aa1018e038804300c507b6003932503d3387c09d8dcc800f05d400340bda30a025e14e880680c7110404b400783d20f8401d93250ff61dd43b981d11a86351c69b85c50d8e183c1eb846d0b8217a46a481ef1a420a249168813102242dc414862b017a0fb40038d250cc616840f68d2f1a6609a48b482dd05f61c0c69a822300c50a266a185f70be634bc6a5807d230a1f0496f8b990e9e115a0f7c6c70b8a469485b88130c4217dc69781ed80fa461469941e980761fec0ba8d431a6e17c469981e91a42469485b8813245907a63499325267a201a0bac0430f9d05a62f786050c0e182c6ff8e031b5618ec37381cb0f5d02fe3b18e168137089402d820480cf)) (q (ReplayFast.packedGroup 6 0x176436e868880bb37340038d9d0012377c04c8d43044e00bc02e8db300b601942f780971c4a42143ed87d31f76388c3ac8e16812f377c850932a80cb002404c805d1b66001c6ef8d9d1a86089c1c2838b0b32389403290a11b120d147cd40658012377c04c805d1b66001c6ce8d43044e166471287750a7214bc3b893190db61834200405d9a864d4402e90f909de385a02ecddf1a860174003837d0716019404b8fc3060a43a204bd3451bbd01966ef8117268901766a18dfb00ba37b423a81711af201948cc8d5e80cb001c6ce82271c163edc890933280b347ec04b405180820682004c0bf00121d6c2e3400980121d443b18e1c801302fc2fd8601001201940ff805110261752028c20300a202fc2fd81ff0bee072c02c91b4840717ec30080bf0012019447040518bf61d841e28601017e0024032805103fe0c6418e85f70ed21dbc3b886e70e36189c66988110eb6201468f8e3309260a141cd837280b317ec3b083c50c0202fc004806503fe1dc45d285f7000e189c4088815100a0d34249869b0476383c6cf802f00ae0162032c007044a08ac6c74051801202fc30087610bf60f1400380511b3e36dc2e5805b040d014600480bf0c02001c101805b00ca01443a88da2840717ec0ffc7631b5d01962f8800700b6167c4028811250a01443ad8da080a3172c1034009802a026405f86010ec217ec1e280070ed234cc69d8d2f1a8e34ac68d81cb0bee1b142e5821f00a242d440988111a7242dc3e98805103e0a2c69180770aae027c1028009000201940f088031a4e0e7412590a11a9607fc10182850c5e0a048a482bf02ba1b8420f8d450b6a3d94751804b1a6d18be3b4877119221e2c34d91b50dd20dca0ffc39d0012072c0ff831d058e18bc9b3869e8c5f18fc1b94205800e34ac10f85f700a2204c3e9855700ee204440285cb040a0a043a891491a960c340d58d268aaf001c69587750a7214a43b78d21006a077c4018d4504961b842ab868885170a2c0308204817f1d8405f46018ec202fc3b185cf8132180a1e2c3c50db61d8c3ad87510132173c15282c08b8f001c2e585c71b41173e29c852f0942001c3ba87710c1e1af4140862f0b9e18046a58d2b1a4634bc2f985cb00c2087c92d46018c02172c017822b0cc6204431e8805092636b2331c5d50c4e17cc6dc463d90222054402834d0926015c6b34601800e363c6d08da3044a124c88f92848b9f001c6ce8e0b1b6638946b6860100c2350c10e81030b9d18be70b93070bfa180e69f84351c1117f603887ec8bf717ec1e286db262917ee1e28097263117be88d8e0b1a8610ac6fd4097812e3e522e9cdb31b5610a46d645d18ec613fa2e7cf3f249d171603891ce8b73011488445b385ca2e122d0c38507160d1c03c83488b330e141c58717068e44322bac4171ca515861c383790605155e34685e30915148e73b8e7d085239e2269c01122d911ce26984731daa11b4769447388e611dc82644d3a0d23b5c237905489831d6478941758bf2147c31e84d909ae1a8408886e7104246d43d985cd006611ea00ac01502e908e60448e82802b130400a823910f61e940f489dc802b130411c89e30a8a0052260c4c10ace2184261c5410b0d13062b385870a82162c25e85fd0f4a26821f1c56707c315142c34015802a0f841f185870ac6127a087c5c9021d11a62b38ed887bf12f48fc43258ace0c92179c3c924d906f68c581bd04360bca19bc0071b310bde1c78336856310a421a8e8083db38b412f41bd9f8e087c7f64015802a05d6158859702e9005600a81ed037a48d48fc401583da00540de885b03e7150c939401583da159c0de80150d2612cc356891b078e1e420f6c0150f4206f44c987a10b1612cc43d41bd802a0f8c1ef81f3037a12243fa80150f4207b429f9272837b0f7c1f1801503e6193433e81bd05ee157424580ab250e2444356906f12550bde45488850a8a0e943be41bd8b0a47c200ac0150b2e0bdc00a859703790cde0038276837b1eac2dc85b3037a15cc35e8469038506f62d985b90d7a0f8c1f084a10ede0a946e4909f0aae0cdc23481bc88eb4c8496841ed83da278a17bc239056100560ba82b10d2616e42d982390d7a05d415884690472005417b8975117a0f24187446987c20f8c2c080fb09410c3e2b3879084c305c478642399d56098429f82390f420c3c28584690b1508e611c858a88d311a443884b912dd11a625e84b710a9112e53584b124450bee2168e8284c3061c3b8826085630bec3d282b083e7156c0f943ed811a05ea158c3ed05610e461c886731cf9111609f81a087db273c3bf899a85f70bec1ca82b085f7271c17d889f07da27543d583bd066e16042bc88cf24da26c21f6c7710f3e273c8a692d9277d0f961d981a0874f0b3c1e78fbc8723286c216843320490d0e2708f60866f1dbc0c2855f213d0cbe1e78e3e864b12cc2c441f387c60f7c8d041ed83e622ba0bac2f7002a0c943498175030a15640dc81ed117a45f44ba4175802a223c1cc801502e905a60b4900081cf15c427e401d8f96039a00ac01508420074049832e866315ec29e430f8afe0c3a197c3e107be0cbc7428e8d08463a42197c3e107be0cbc215843120910cbe1f083df209a109c82c43258ae6490a144c4331d1507360e681cf06e507ce14482fb0b2e16540f98e091c0e) (q (ReplayFast.packedGroup 6 0x963d387bf004a1f044a0813311491f063bf927b110d00963d381b9004a1dfc46a88730f821e8c4ef47c18ade074c0ea88cd134e2564494873d879632ba012c1b90026009409f87a70e791efe0098025027e1e9c3db812f03721cf642888b71282152c3d189430ade3df448b87bf127e1f04480938922ca173c39e47c187360ae41d7928f0f391efe873938921d6240432b91bf0e7904ae44a812b12691ede096812f110d1e5e46a83d112511e56009802503ae0744870478b830a1dbc1d990a68f1314440d347698e8642fa39ec9310e0225da398c37506891c9e1e582b68e3b02dc05a8abc8e2b01cc03d91408e0729dc5168a350cae28da335c66b1c8e3d440b88f0a8cd719ac720816f1e4919ae0b6816b1cf10ace159827f055903460028a68802f005c00680d08b2315e42068690898b0b3c7f1417594c205d46558591193212cc262459182ea32ac3358cb10a8a16442ae86d3a76a43aa335c1751956162c259866b193116460ba85910385198e25c858a83c7150c25981e28b2313142c88a6102ea32ac4aa86630966326406480c300ba4a7c653459194c2065405581751956255493a8c1f098a198c2598c99237e03240618be3072e08dc12881d9193e19ac658927327121dfc65986f718aa0dac07b85b2898b05d42c58caa82eb05d43d38cb082eb327c2a58597037216443b58b3d077605fc530895712a61c0c36987a319663df42b785ab034e037c06d840d191a3a842fb923f22fa131464c8521095e0fa40ba46d38e06164436987a319651b4e59e8a6112aa3df460f86d30da91c0e59e8b7d194d1b56251869322f91b4e91f87170a0213ec8b7811f07e11ad6285916a8d4b1594261469f899a055427f4673803e006400a466b8abe1dbc0c28955193e150422c9167167a130c2c585810aca12e429e8ca7191a133420685ef078a1a42332c55f0d0a4b1a331c541193d18f620686668c5f08fc06080f322f518ae1cc819088f30fa423c43158d6a1abc02a4311862a0c447e943139e9e0c4c7a1462385460b0230cd19b22d516be21484bf0ffa43ca101c5af06ca0b3c2d885a50405180e095818e8c0318148e645fb8c82183c02a45f78ade173a2f7c3f50192122a2ead269249202ac2e9c64d2501173e1e485ab0f2203642e3c69325050c0e1c5876f06fa001c18187148b83012c77384030bce1e1200ac015141d16ce00a8ff68b3f0054732459b802a3b422ccc0152601164e00a87948aaf00544854529802a3c02249c01521b9120e00a898488eb00544a74115802a0452204c0152525100600a8ea487e3005490743c5802a1cc21aac01520ad0d1e00a9294866f005498b431d802a3b6a186c0150b250b9600a938285c7005439e428b802a49e213fc0152475081e00a866a8407005495441e1802a3ff20efc0150d49025e00a929c80bb0054901405b802a487a02cc0152275015600a85c0804f0054013402f8bee016c2e58227005e01542cf835504fe175202ac5f70b96089c1f8403d8dbe1022004c03d0e9e0a2c0f0800900ba016401e8055013234cc21a8dc480ab18641be852900aa174c6d68077086a025c69740558eb2171c10380070ede1dc42fb8afd0d7e1b84311881310221f4c40280550052368c70981df086a35947a08d4a80ab0e2c1c28347040e001c18680551b26378c6c0901500e606ac8628d7080ab1dc43b78afd0d7e17dc2e3800707160df418282070a5245fc8428055012e080c6a482e51a550a2e004805d00b2081c01e838507161d3c3ac8347051636946df800707160df418282e306be2e0a171c3131ba90a2e29c852f0ede1dc457e86db09490786004805d00b2081c3b7877117462e940f083e3173d07862cb803c812f477c17191cf03410166004809700b24d24308828a80b3002404b803d03c214e429783850716016403a84a085c7165c0e24097812e0a7c1714097807a00240f08099007a001c1c5837d00121d64182805d0c324b7c04b911b1709025e3ac809685c70024145c03d03c24c62102c04507f9078630b838b070a393491340598b360d24108403d807a0c7402e8009000e0df41c58d991bba172c11481e11bf2458c40987d305c635dc7e1805883c301740038d9900123774114803d063a0a2c0e9837d0716120c2f38059860a08145c2403d863a0a2c0e9805d001237746f583c5090600f440981e12142361c0b7805883c3001c6cc8ddd0452172c91b8e1c807b001c6cc803d1bba08a42e590b70fa6078419b8204878b001c6cc803d1bba08a42e587730ede37e47c3916305ba081440990b70e2a0cde2f08e190c56382202cc0591a7d0c762e7805c80b301646e5428b80ba0264301805d0012001c103876f17460df41c5828b170a0c1437b8c4917350a2e02e80090ee2081c5d2838507160a2c5c783470e761c5c91c8b9c851700241a98ddc844b1ea40e24207800e08941038d92844b001c11482231b1d081e114821f1b4d08166ee82e51c35017604c805c83ff07fc1028bd30cae2f62102c6610cb231a20ffcc6b17b6196c640405d80ba07fc97e42039a96001c6958d35070a0e2c6978347043648ba0ffc05d03fe0024371875f0eae35fc19b8203264610c415e8dea8407001c1c5837d060a377470d82270b6507fe02e875f1b9502fe3ba876f0bb21a1a04bc0071b7e36441728dd280cb) (ReplayFast.packedGroup 6 0x23bc1b985450b124a1c1268103045d078e01280230d5a070409582b903a6075443b884b22ca215c9b08459108a32bc1e582a110a64a343e6886483831e84012412b804a1e8430189df0046180c0e981d502561f6446a8caf119a0f2c4ac412b8046180c1de81d303aa159c3c88693025632bc15b80fb11a904ae0118603077a159c3c8869310e60a041e582a10f2e25640f187cd131a20dc4dc40258c0600946ca812b00464c9c161412b80460f4c3b880250b0a04ac0e040258046180c2da85ad0b7e075c01287ab248221a4002877107a60c7419981c1264e0ed2199c0250c061eac3b8802307a604ae09582c2804b180c19988050fb223540c282c30c060ccc3d189df10e6009401180130036140c04880870b763dbc46689588667180c3d188af0f7e0b0c199854b1352180c199854b0a9e144445780230f221a4c31183cb05421f3c94188cd128d1f3e1cd92830f9d188e0e981d5195e2312281c50311fd16ee0e98d2f10c2086c10f8d350ec2350a281c0230c0623f428183330c460a84941854f11cd140e0e981d5115e2292011c02305810cce4618740825706141d790a680471e8415d86030046277c09585bb131e153c9c490eb0dee19344008195100622f2011c6030576206c0118333125222dc4e58567119e08940e0936d0a8e263433e879103261a4c0558502919f24a445b89cb0b762634192c543064922de4578f7d11a90cce30182bb00460ccc45787410b7622dc2a788c3a71243ac37b864d100206544018024916f22fc7be89188667180c15d83330257089493d908d024a1bdc401812a86670aec19985bb819a19f4400433380460aec35f824b038e16ec48c8981107e151428d930d110a43ac2fc86e70b9a1a6c40c83328b770ebc0eb81d10a9e4e2487586f70c9a20040ca830b064a22dc49c40238c0621cc01183e310d1008e2dd85b50b5a16fc457857300462114389917d02961a4c4328ebf0b2e3a8245ec9430efe26a245bc77f132d22be0dc87408fb320140dc89ca8a0716b475b848d1072157428187d9025522a62b98e50914b32bc45848a1875203a2400c1d503a20ebc13e460386a6180c3d3886903860f5443b85671001227e1e883de913b074c0e887da84134784104433f8ab61e1202fc33f06720e4a005c11100be002a44ac2d5233922462f58fbe911f14942069211228220cc27e488785724292168c3b305a10cae008800d02cd048e19a832b02451e261dd878921cd22162b38e729103155c93a487b81b2050c107481f9e4e05ac73d448386ca120a296c52d103d0c0e3b983028bdf15742f74289885e0a223e1c0950f8521c636890ac90db0104919469f8afa1a7a339c0110ce50e9e1b283a680730b9c01c430d87020c321bec17515a50bde1be82f690cf19c47d44861800e34aa3f3c3b70261094e1ce82528397072c3f3438d8eda4bfa0d7c38d035d120e1e58482822b15e408a485d9ee63da23e1c6110f85167e204859e905b0e24416485b853a33fa294c3cf0a510d562da835490ab0e9494d42e586ca0b9203fc0f700fd0c361c7830c90a3068c755484f85ae1bd2420c4b9097a2e8241ec3b31e261a1406691bf20f64a8a417c23f2089205e0e992668f1702ac066926904490f7e3b78fac86a71e9c3b7878b07620d4c92090a686a71e9c0e2882907a20f340d887a5105e0d4c3d3881707bd0d4e3d287a7129a20bc4e889210f9a26b43c583b10b7616d435e83530a4e4a32417c78b07621edc414481f8a66125427d478b8f4a1e2a3ecc05300091e2e0098021103e033c3c587a70fb21e9c0e180130042207c0698459019e1e2c0c2819d03361dbc2dd85b50f6e06d40d886bd1d7e14f2301c7a70c0520a63d381c2903f1e9c0e2881f05761e9c3ec878a903f004c00d80910f4e07140e1878b03620b3240ec50725111866206861890370ef41dc892c8e4f074c0ea872686a716ec2da82810d7a16b42df87a7138625344e880050d3224e41a991ef135a206c365864d0f0a1d643ad903a903712ec25a8969271e260240bc78b0b7616d414086bd103607a44ec85670b1216040d88816903715040f4899c87bf0f444938921125a213c1ef85411239205e86184b3097a261a402c741139504ce37f86fb0b4504ae112812b02651f1e98f92da825704ac84041338e82089449c8133132d1d0611287c7004a1ea43a047c78f8e08923a0c74106020ea44ce83a3120d200e0eb81d123d11f1e18089a28e83075c0e88553211a1d04315479589361034004422590820894450879503d222723cac8a5044a1f1c2dd85ad0026008401287950752220434480cf22ca4a0444847c7908222840f4889d004a21fc04387610026006c04881d303ae07446948aed05860b040dd87c71a8634ac10f8d2e8f6f061c3db4801898621723fec4050286138a193c76d046e0c9a3fdc1b1226d1fe62c884d08fe70eac8e247b78ee20f54853412b8f6e04aa301c78b03890f9605986028627157c1f243118fe60c441898f4886230c7c1888fc68fe73fd41888f4e8fdf1e4436185888fb73ddc731821d1f8d1f3e45f914d11a11f2e4ac890322ca251a3e4c18d03751cf60d181ba804b009449a80250f4e1cf40dc89a3073e225239ec025118a21740e981d50f4626a47be88cd123a1cf44a447c18ea20d3a17ec72305f91efe1dd83bd11b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148211cc1470f3e274a0bec12f0e45051e3d485bf0b7605f411c8551028e122445d45518aa21e8c0dd87a70bee2784354854b135508e60be8147047222ec5be850912cd08e62dd85bf09761c9a0bec23902fa25e418085fa8aa308e40a3895f0913022425d855082fb16fc2dd84890b2e06e40be84bb0f2d05f60a383dd07b622344b387a30f4e05f44b9897121ea15ac31f4797828e02242a8c3d707b21542244c147001212240d58459030e15542b98147001214f4266848903821e2c3d68509076a1e5c2808db125011eb622c81870aaa15cc0a380090a7a133424481c109961e2c20b84e5093a1e5c86a91ed240e013c01088670f3b0afc950479787ae012c06582bf1ff512260c384590aaa15cc29e878b25061a4420b84f506d61af42d3864125024c2c244478b88b215540c3857324ea03ec94186910d72147427a86d3801214f22ddc7a310f21b4c42381b90b751b4e11c85f710b116fe36981b90b7d1b4e3d189db047226242fb88d284731e8c11c45519d224164903904c892743ec7d591c4847308e40a381b9092616ec2a884af0e4d124e0dc878b112d08e6369876d04721ea44cf88d30ade1524249478ba6da217a369c2390da51c9e1eb83d9011210da2dfc5bf114507ae1fe83fb001a07aa391c08902f516ee2dd88428b7f0c044cf45518602223211cd2cd0f4e1c8c2df856f0eda05fc1ee83db0472229c2a885208473051c4b884ad04721c9c2cb920710ea0224748472787b2165c82c4239828e25c425683d707b2411c1eb814712e212b443a823900e2051c04984650d7e00fc02091c5075e165c34684728e474b343d387a313c11c6e37b82d08b7f1e9c96687230b7e1c6a391c7a7259a235a2dfc5bf0f4e4db443a45fb8372224a2e7c14d0fd1051e2e781470bf61e9c46b871b8372229a2fdc7a7028e0c044d245bb8602217a0a3c50d0e36051c2ea936d060225e2164c2cf0591051e2e787270e4616ec3c581470f52228a0a3c39b229a224c26f85fb0b9e21f42b88591035603c407b877f21ce4e2487584fd1112220c37b864d099a051c00d478b8b9e1e2a2ddc5cf0b761e2e0dc87a911a6439c87588b50c9a195c96488c08b77226c3d188ad0ad60ef43d488a30b7643ac70286c30f211d0620686672462083c26584cd0dae49bc0e983f703811c9e2e785530a961c8e44b81b9118d1c6e42f85cf108e06e418088428b9f1e9c2e7871b16fa26ea38dc5cf0f4627842dac56f079216d406c81a88dab474c95e45cf8f46173c2b785110daa22b418089aa8dab1aa4369c7a913b51aa687390eb122a193432b92c91321173e2e7876b092705fc24945cf8f46153c2a589ab0b9e25e231fc5530a41188e1dd81a68c071ccc8b545fb881a226a2dfc657249116ee3b584928b6b103436a45b3a46607422d6c08706c205ea26dc4db0a2613722cfc195232a04fa2cdc1bf036d164e0028a908b130ef43b68237072e0dca2abc23f06ee0b5413b88870092006a294d30919d1140e3be854f0a963372249c3db07ba1482241c66d004111d603b90d88813086c7e44401808a11248cb422186564422068c0d118b508761108e7b043a3e3a110c21b044239521f8cf71044e3f5a1f5c04d11e90f4e1bf90a8878b0ef42b385450fde4a1a1dac5730fb90d4e3208b64868f1bd42928533091e20d2009c01311010cce00985fa862b004c18a42038026080a18fc01318990b9600985b285c7004c2cf428b8026166a126c01324ed08960098592840f004c99c41e38026155a0f0c0130a51077e009849283af004c24141d5802611d208ac0130229074e009840883a3004c20041c780260fc20e0c013078906fe0098346833f004c172414f80260b8a095c0130515025e009820680bb004c0f0405b8026077a02ac013012d009e009805c804b004c02d40218026015200dc027002704ac01281d103a60084009801b01221d84576412b8256004c00d80250042024444e412b86c60092058c73325b500960588025115e071409588ff004a1edc05888af11e240bc47e83af033e066c46f91650da6239a095c0b1004a22bc47883e311f9009601280b186a62122012c0b111fa22c401081d503a204ac0a788df004a0ebc2a782750f16239a0a7d16511ce17dc47f88eb0a96439c3d088f8825722c4478902f22cd02c63a081be804b00840e890eb0c9a1e7478a83af10fd008e11b8ee48043070401180250d5a0ccc3df81e302560ae43018021044a236448992b9115602c44de856d02a206a44ad80d90e4d02c6012845900461ab40eb82a125190086356833303a6004c0ea802101a609340a78caf079602c43e5414f922645944c740b182fe1ab419987bf07361dac35f82810b5a074c00981c70b561c4c91f917d0636037c06d831f029e17e438d83730c7e1a8441087ad22ca20fc3d991b512ee100c05883eb1d850cce0e981d507a24dba126c8bf22ca22ca112c12b03c6009401186ad0572180c9b0824d11664ae411283330542075c46492390f9a1c5c40b88b883af15740c284590b6a16b400985bf03ae4af4004831d03364764869433388b24a0c393928d119622e446487230a35093601284590256078c01186ad0572074c0ea8caf0bee0f2c150928d06661f34126890886670f8c4a6424da47e0ef42b781a70b5605fc1cd876b0d521f3418d831f135a) (ReplayFast.packedGroup 6 0x51c3f147ef828e46d22d1c1470b451f960a387e48f5f051c3d747b5828e1ed2392c1470e49132604287a909911fa6571916515691f8612081e28f33042c39081068993132404243218736038419046cd99c24594600469b87760ee4593465f83722b0a264c4c901ca498c28cc30119a9132607284c90a322d7c6218f7d0f46343a28cc39b0f4645346178ce51efa2d2a264c0e50f4606e457a8ac315c6132457c43e7963617dc60243a5a5023e7c86a438fa4c6339218dd26316950a3e11b885484a7022483c4251875215dc0c382510a7a4d0c183830b0ec209a4791425185820bda0f7c14703b21b9c08686cd010e17cc843928483b3022473841cf874a4b5a0e5c1b9010b02140728d09000a31d43bf8cf283030ee43b590e70cb208dc883851704a5021618d81c50386039428c858b096606040424183857220ba0c0d36103961e1c1c7408581ca07bc2c087a10d3602146238567098630da042c1470aba1514875864d01c60f9c75b80ab0cbe194c98686f708b20e6c3b583b9046e09440ec81c9051e159c3c8878f09861a4c34e86e7039e430c3f28181030603644048799020e0214394428f8aba151467c877f09860a3c63c469b81ca12cc0e5c3e319c9021604281ca83df1e840f792f107c630120f7c147096615146178ce512fa0ee42b39389250e17343c8878f0d3a1a6c0f786e710310e3e9b087a119c906be1e68eb1035e078c29c838f2745146618d80e5038a070c2c584bd096633842c087e11802146462180fb062e430c68786931109146622c855d0736151411b9389250e1bdc3268eb701c602ac1f38cf504a21dfc26181d918ee0a3e28c83ab105a0a3c26c47e18a8a17023efc36306be2e22339c1e901c90b2e0fd83ab059e0d947d182cb0ce608940df872a8637039418d81e91a1906be0f181af0fb311849d1431b86361e8468847cf8772457a18dc56706351f2e9598f6f02cd1f1e95c926317dd0b8625e84b319c1073e0a383c7046e0dcc3c8878f04a2073c374869d05c220aa3dfc2cf1e0d1ede34986ca8df7021c0ed8e4e8aaf2d847be8c448637130c67b4113812e155a072c0e50f460714072879f150e2a2c18d80e50f422a2428890e7250e28c43268657259229ca072c31b151a159c54387c701ca044c4f740e586362a342b38a8701ca06e4502431b8f7e2a1c3d380e5140a1efc54387b702262a2a143c339023a01e40b3412989d63ac2089d27d14f903964288a870f462a3437d8a3f01ca460454440e58f9e051c3e58a8d0df628fc2b783c90eda05fc431839b0e2616ac3c7879101ca17e4143869b06360dcc08986e9025227bc9788a730a9e43ac9c485cd236a20c43944129828e423492481290b9a1f823e5ca8d0df628fc51883c90b5615bc3c891811512036434987cb0f9f1e9454547cba2ca29cc94183e3150d0c6e1e4876d02fe0c6c1b947bf898629f237dca8d0f7e1bec54588510f4e2a1a37fc41f0032134237dca4d072a0a0443186fb150e17dc539914d0f522a2237dc1470ade0f243c8878f0bf24c3494383c50df61bfc8fe4129828e154c9c490eb24d249ec31d809d025204ca3dfca8d0ade233452e83cb059e1efc9b147c78f4e2a2a3dfc365220229723dbc1b913dd1ece96d849d06d51eb62ee83148f2f1cdc39680208e4f1a043c240a38146006a36ac57d030a11642c8853d0bde13340e0463f8ad639ca2edc57d004e06da2dfc7c706d516ee12c928c8ad310343c8878f0d261c5c36a44db8766136c8de85690625148606180c900350f662ed85d905a10f5e2ae84590b2217bc95e807300360c5404f91ec8473438c22683f303a5051e11c83d7028e0f642b384c31329136e0278fc31f3e0b421eec75905a10f5e0a383d90ace161c2a0885f0a420ef42b387910b161a4c25c938f12c5051e1ec85bf0472051c4d783d7028e0d8c47943d7828e070c26d8125028e0f5c1ee85bb13321e9426c8177138a14440a18ed924ea248a2ddc4db024a051c4e6899907ae0f742a584d889b7051c4cc85bb127621ac3bf89cd0626051c4cc812f07ae1c8c4b5850b09b63ca437b85699dce0b421edc49b0a090f662df82390ad20f6c0a383d9139a1e844eb81e910e90f660a383d910d618fc96687a110dd18fe42c87a10a8a21bc01d884d0b831f7c87543d98b821c9c1ec81e90c7d0f662a283d90e661e8485f90eb0b1607a432684b913124b244b682bf0a164322393c147000a24ec3bf89988c7f1e844da45c1a59a051c2e087a113890f6e0a389d307b6264443c85c18966162a1edc239137e16fc2b489e113561704380894503f6051c4e983db11b61aa431f88788d5313340aa8135240118fe0a389d307b6236c2be83d707b23c0c4b9840d03821a422e0c9ab028e274c2a283d707ba135a2b4c79f0f4a276c0a389d303d221e21edc56907b516fe0a381c48a43051c29089990a92260a290c5410a8625e21edc17f07b60f743b585450a410a561618294847308e42df929f0a8a217c4d281e90f4a267a2dfc239028e26622a8c3b30abe1704189804f24be100c2f182d0847308e42a881470b7624ec097835f02f5154611c814710d6021c4794239847215042b58586847308e42df85508bf70f341b28fa68b7f1dfc0a385bf0d4a24ea2dfc6a50b77051c002886a8aa3051c35289cc84731a9411c44899bd2)) (q (ReplayFast.packedGroup 6 0x132c19082d10e1a0084063824307ca0c4a385c72d0e8e174a379c585038605540ad85d7018e05740fb8313024a1b340a181768b370f442cd46cf899613fa366c35906be315a360c50121c61d1c39b85d283ef16140fb86650d434bc43d5469b8c7a0022339c0cd0f5619f4246465f82b606ac013865180b24792260cf130d0a15f426087470d3e13fc874935e850b46fc0e18685019a15740aa90e920b507de2b3876d0b0a070c93985170a82150c9758c63077a0e5473986930ca2050c0ae81ad0356324c1638e3906e607dc11a8285056e30b2328c56724ea30b476c87a519b118a60ad815500b218a2327c0c7004d0a36146834e8c5305541d78027027e03040d085270151189e24d84fd0e9e0f6a2fcc0410625175e09f801b01820c4a2e9c32105a115d60c1883c815b030405644c98a8213222abd3950a321cdc35385748a33025c17186331ccd13ae11f82b904e913a628585688993150c66e447b881a114a1f3ca850efe29521f2c04d04f90e760e0815b071f009c02c87d88713026c0d4805b055d0dee00c800d027d0a7e00f81190c5109568ad80e2828f07bc841412987663c4c06686852385020e09987a70105047643380208107020c3d2813281db2fc400d40ad818e006a041c0e5023a0dec0028c7517fe0e7404183e515e5020e1bd80e5023a001463a835f17fe341c099829f1a16020c0e1814708b212ec66385ef0abe06140028c750ede160429e8cf3025e02b4620927501f61cac08f869100264eea056c00518ea0e7411b869900460e3406c8103194a05cc1e692e88107039409981c3000a31d41ce855f030a1dbc0d185810106337c22c80ad188249d407d84eb05a219343658693218502b62c0855f030a1dbc11b869900461b2c1c680d90c9a329416883cd0251020e05b865b08f64a2c1298109021a41bc05682550d961b3c2eb808301da1a5c3e8862686f70a7c072837b097a343c2b384c319e90dee14f86731a1e47e42a08cf4864b0dac170c72b03c508c605b865b04ad059e0448e6a823b07140e1816701ca001409982e1107a341c0a3805f0239059e09982e1107a03940e1855f030a0c940b3805f87620f440c2823f03521dbc31780fb24ea004c02f80c7056e154418981d5009a0f6438686810bd9059e118811d830a08fc1e883df01f649d408e81671a2a1bb403c82d1055a09bc1b387df05d50c961e8823f07621dbc80786c90d0219bc01083d1047e03ec93a81d50e161f2a190c6810cde0082170c13301ca0b041708d071882001463a835f0cca337c0a3829f1a161a64365864d05a21d6c2a88cf31fca04bc23b8f1d032a3b12170c29f01ca04cc33982e08637103c01042e19a1e19941928ce0853f1e7c09942318cca0b820eec5a92305072e29e86f309a1051e25e9378826704cc042814703962d840ee85f71a2107763d18084839704cc04281b915ee0c0467b41478266051c5b080e519c602140e587a31a2207746018bbb251612d43d48d0c83bb04cc072856f220232a41e5808526da2bdc0c283af047e2eec04383630b5603643bd8caf05720a7c1058d0d096a043405591c50946201c8eb82171cf1072e3d185571a21051e09980e519c6072c9b68af6828b15bc966854f21d64e2432e86511f8a45f42fc86e7063504ce0428133028a051c3d183e703ba1ea468785f716bd0776873854b19f217dc5a94147810a0514099814701ca0c5c11881b925724d8457c83bd15ea439c81181dc84a3152c87542318372175455a4145826602140a387a3028a09443d4823086371a8441187e284630e6c072831b0d1a1b348a68bef169619643c485ab22fa48fc0a180d90d261c5c85582c3175207dc043836304621b14805431b8636459464a88cd16950c6e5ef88cd1635094607281b90f8e1fa20a2cce522ca3012099c0e5010a051c09987a3028a06ec0a29275028617545528087045f0d8c0bc41dd81f64a0a0d4c77321d905160dc8145259206a4326869321d614442a5879119f106a60dc92c92506193406c90eb0a22152c0d48b5282670c8404281470f4603943d481dd04a204cc2648553071e0c6c717838906f623346328f0706ca32520eec185026505161de83bb16c504ce11f84c912fa33846728b4b22fa23342d587130d261a5c34a8c9501b2036c06f81450796067c15b8c65175207dc1af8087046208bc36081dd22261ee409944c98736153c8a690eb271226cc6878b5f0ca219748be923f119a17e4373872910121f92190c147047e0c8415c84e88643021407281b904a24db428c425195c64b3457a4147810a1ea40a384c9010a09441908c43179a439c2a58c36864303942e987a306420f9a2e9c0e508b215cc34d8c0116be08dc07089a70526144434990eb24c2174a190d0e70cb2152c1908b5284a3051c042825118862f341d1865e84a3051c26480850f4617540dc8ab515ea2be487381ef8a223b620a3c0850f520214264814703de2c9c2fb87a3188d07be0dc85d51585051e0a384c901ca06ec964864d21d614442a589a716a5051e26480850baa021426480e50f460ee422c85730aaa06e444c8af515f23b6434c85110f1a4e2487586f70b9a193432792810156032c0ec81ef15b21b1c2868aeb0efe2b2c1d4882d04a20494185830704d21d84809400b828e002a099c14702651ee60a387b88fc7) (ReplayFast.packedGroup 6 0x7600e87a1006d00762c2801d038501862ae86d4803b007401b873325b60dac2bd879b01ee127428285250996133418a80ad23da1ca2019c0732189007601b8585092200dc2bd838f0e661e848d9801d0b0a433432881c3022e46cc2bd879f07aa1d7c0ae815b05161d8c4128137009a0bbc5098a210efe286200ec585073a149435a8585073a46fc1d7824b08961c5400e84ef0b3645041429148803b14940c684fb1e5643bc0ce81ab03463b5480b8f05006602747ee80bb00c200721cec3af0c5206821c7c585073a18a401b839d071e158432887a1237e112c1d781a121de06ac04c89c88ca31ccc2bd85850ca213d40e18771030a4b6c24a90da8ca31ccc2bd84fb0386193e0d5919a871f0e741d7858509de0e3c314859b834245040d590ee871f0e7401b85610b0a070c866811723661e8439984df07aa1d7c145815d0eb21d8c026821905de21041c745618b0a124620681c30a161ccc2bd83d509210e7601b87330af60ebc2c285610c9e031c1ce8505233613342cd464f8af6068429290ef0f6614122b0c0370e661e6c3d087290a331574066926489230574142869f075e061427d91d30a4a06840d583e5026e438c22982db09210e763d981c2871f0b0440642d985b24672145c39d03a1024e0af81570035014604a8560806f00dc049828b14f601443d28a970962162a164c7370e150a2e01b809325da49ca0efd3a702ed014601b805105160f9a028c0510b0a1eac029c09900a502a61b282c880a316140e1850b006e024c7ec805105162a6453d83e7272a02a439b9389250e1bdc3268657152e146412d8ee303bd0a2e01b828a8153142c0548285075e0e3c90681a081531a7c2be83af036e140412c864f0702105405681a101520892028c03700a20f9c145c0931fb249ca028c50b006e024c7ec83af0d520a2c39d9273153229ec9438657152e03dc0e080ad00a10a2e2c286a90a160ebc0d881ab0a02193c03b80ad03420a2c3d5464f8a4a3db2314c2850385166e0e081c28ac30b3c1a745578d0619c401044c18ca2006a1f3c3e7153112469ab86e2803b00743e2441d89862a0213fc5450a822a0a049c6650b0a1a8201bc585038615f401b80cd01261aa40fd865f0b3646fc2ae83af272a13040db83810ac24794112827f082a10748ec91350ce2116c248427f806e46fc04980cd098216140e1857d0d5207ec32f81b70702479411283af0b3615841c293950aba061422c8591259e14f48ec935f04fe026403f44c1812600dc0fd858503861aa40e041f78e1e3c4a01bc5850386024c35483af03ee00dc0ca80c1018e07042ab87d8887f1d8c280428b826e0ebc0c2807708260164364852b012e09f201bc1f70b0a070c04986a9075e10fc01b828b0982155e2be81b706fe1d643b1830685170ebc01b85850386024c0fb843f0d520a2c0e184c1898207940e0428b8afa0ebc0d0852509fe13f429381b706fe0e04054855708320a2a2abc3af03ca39fc3a5830a806f16140e180930d5204dc0e08585038607dc01b850b21f6024c21f85570f5500de2c281c301261aa409b81c1006d14ae0038e96806f16140e1857d03ee024c35481370b3610fc1d781b70702158420186290516155c20c84fd0a5600dc84846298152096423187968ac30e040f38acd058209d221fc6a90afa157c189870f201e04dc2b0850b0ec607040db843f1a821dea2b0c55f201e19bc3408797272a0c8418981370e1e1dbc354857d030a1b0412c841d0c12089402c87670ff602a20fbc1f709de16140e18285035615f41d78561219e068217dd04f05120bec82345618b0a024c0e181ab071d07de2c2809303861aa40ad81ad03560a140fb83af071e068429383e503ca13063d590b3070e19e42b043e582b6009c02c80a8871f04dc0ef42858182193a0fbc55f201e19bc3408797272a0c84387876f030a0c4c09b822500b202a489b91d30c121d9a049c093237e03342c281c303ee130435041f7812646fc2c281c302aa0a14874867283bf056c0aa838e812707dc049850b0fa2162a049c1f7075e16140e183e50c5249d404980c70f961f443e381b10afa1eac0ef81a10a4a13fc3a886f283bf0ebc06387cb001206140cc90fb009a42cc1c3824303be1cec8ed8f95069d077e36687e30a021d343a381df0bda1e5a3f1c4170936132c04b82e30c6617b43ad90308f8f024c2c281c30c5207dc1f287c68f970044206863d0a0214943a6845303411f1e2be81b70702485406383af0b0a1eac859804306ce1f1a049c585038618a40c28093033a065406087cb00121f643efc1c1099a126c33347d98afa06dc1bf919d0036106410747cb881a18f426681c1041d024e2c281c30c5207dc2be83af030a111490d84ff0c7a199c20c80930f9606643e887510cd51f4625c84b319791f2e004849b0ea21f1e36680fe888b149426684448c530f943144453a1d2010422946e38c6218d401046298b0a070c0d58629018e05740fb83af0f56014437181a1018e3b3c3c4c6db0ef7026416646e38b0a070c3d5891f03560574866804d0b0a1eac16686e30db6128c1b3939d21421d9c17786f7261a2f1a028c57d081a223c028937c87cb1e941f2850b0e53112c2c546f3813219aa1f2c58503861bcc1f245d7882e1cdc28043e58afa0ebc3608419082e1c2c34f84ff0bae))) (q (q (ReplayFast.packedGroup 6 0xf2c10142fd829a0bf2255c58b08961e7c285842d261e15449bb8043101d10fe06c8ebf1d41102e20584b925da161a205c4c319690e0e1c1858b096612ac20587a5003a29b428a8a2a88171ca41c1c58b0966103428583830176102c21f92d310f6395a21fc40b141a159c27443838a1612c425993a1087e1e7c1c1443f89660f9c3fd85670ad110b69b485310c1a1862205c3b9077a0eec59543e787720ef45234383803a2a5428a8a34817715e4206850b21c61ccc3cd91d30c324af405d80730d5e1b8c35a809085bf15e49d742498a86150466c41f5861619349534167981e195c6084115a72a1c440104109808645d2029c225062501260fa804d00920c4a021c03f0bf100be021850b081a00bc9be824900a63f4412d4053881a09242858b0d26f900be2c281c3008600bc2c2805301ee03c42068579038a20cc0d883ab0d52089427e821d0f36074429287470cf60682029c0430a16103431440438b0a070c0178053021203dc0788043005e00742c281c51066059c1d5855f044a087438792e50341042601780530086061c00e8585022a04240e2411582ce010e0178805008604540c384970832014c2c2849d01621eac1d680f1001200740e2855f044a09c40d09179254104560218585005e106402993950af22024965836b038a1c3c1d6837f05a202949468ebf022a11842e882252779029681b8332808700bc02984ef100a112c803402f805e00742c29241038a070c02183b30af2042441981b109fa14cc37e80a5093d04262af879f0f4a15e431484a323360f74033874a808716140e1802f100a010c12481090f55092628586370af64df2084c5790a16438c21081c30e6602c410c85bf062a450c0ad85c30c6a0d9c2f481bd021240048098fcb26b2406a084cfc71fda102c7f34043805e059c3d0801d00860364084421d8ea210fa021c02f02ce1e842c281c3100a15e425092e7233613f40d692eb07ce14a40f6809900863ffc8048e69085a1eca0f6c7510ec6474a0b3c5850386201426f844b0f561ccc10c81ed1066059c2df41ed8e66137c31481678ec61d6404c880c805f20147d0802f0706127424b840d001200742c281c5038620cc0d881670f4a157c1d9844b093613cc13886fd25c21914168875b0eae403404c81ed06222e520b3c02f093a16140e180b101b21bca017c167081a3e844028579003a137c252845f005e1e9410e86e50d1e3dcc2f28249037a026450b90091cd23fe421987b28493059c01787a5100a10342c281c301624bac3b190070a520f9a10ec7610ebe1d343ab809905be203410e8a16805f00742bc8167094a117c23082491d9e3afc2c281c301620714920840d00123e84402844b0f560ecc2a8866b0f0a1a2c2d483d90bca097c355809920123fa47e48e691ff210cc01746ab8ea21d8c2e8869f035a4932335c7070e1a04520b3c40d1f42201400e88170d561e9436b92eb07ce14a440c80991f9a0b343358166903314a43b19006902f12542068585038a49040048805089620242af8271200d2026206844b0b0a070c40287ab06d613bc80346f3803a1034084d2eb02120f9e93983e6821314a497591f9021604243798089016e2faa335c83b0cd5201600e82ba8ba31d442e845298b0a12cc25c852918b21dfc65a4113847e044a108c6fd04210f961f2825e9007011420142239e5e088c78d4801815a06548ce47e5896e2a02298c40d0a6210342bc93690fca466c3a547fb952e12c453d4741a37e03343a047b59df6040c73546418a664ab2222c6410c0a1b4435e44099dbe3bf410f8ef287cb3f2410f90088663037c06d87b485af140427d916f0889044e10581131b920e4a089c2d7041a044a108c771066106de75881550bb611841f240438afa48540db804302b608445c040438afa48540db92b12466010c12f84091fd11cfe265873e8fd3117c94646f38de633723f2c40d22811f8e05681950ef7055c44a46298af2128c25091d308be18a239fc73f109d1bce636877f19e118a6306913884f72ca413d43f18c52406210ec77b043a0fc229bc5370de51f5602287d48fb3097c3ec822904363f7a3ecd033043e3f523e5c5a51d65177e29b86fc83db03dc2eb82151f9a18e42ef81ec8f8f062486b4017802e473a3e2cfa1231a3e24108919f2699059e0b387b3970a2e8c3bf8b9a8f5b3c847f5816d1e991dee10e8e5e8cd713bc20c91cf0cd51d2e32386bc8e871064280474184ea1c547df4727a52e03f409f471584f6179413a470b80120e4a0afc20b02be477237ec5351dd20e4a36ac539257a002227ec5050e9e13f22f4c7670bd21b52379c4cb1dd24d5c01046d5a1e21d9a360c37b21891ad6226804508a91a861d4909c8d070a0c0e34681859e1cec1e583650dfa3e9a309c525252115ee7c6857a8c0f184c30384548cf30fec2f3885c8ce71034918466f83ce1c4431a92ae8cbf1d0c2df46519c6209e2314cf2109aa3fea276c4ed0f65166e11f889e8473142c2bc840d0c6e08e49c7457b881a15e43a0802701e243422b0c15b0981146602291a289830704177428383120a0a248c459093e47b418a439da36e09f21c7c3b10e1a1c9a00ec01d261d0c861d886310eae0c843c242ef8982031400d428b9c623e7c13e418d88aa113c2ee84028177103495e93770f5a115201bc519237d) (ReplayFast.packedGroup 6 0x61c11d83cd04720efc54a8a510ede1e7c1b282cf075a1c3c0f9802f067e28d4326839727550efe3d2858514a602a4042c08504fe4a7a11cc1e5047608e40a783bf0f3e10741f18c82883b156c1b282cf0e1e07dc5ae43bf83ca08ec11c8585190202a4271808484731e941df82390d4a31ca11cc14f0cc608e21dfc14f0b0a02a404283bf0d4a30f21dfc3b906ca1e841e6929f0d4a144c682858108b215943c8851b0d261c5c24f87fd1f4d08ee0f2823b077e2a543cf8a970ace10721dfc7a5077e1e8454c43bf8ace130c541423b83ca08ec1df8c8107c61e7c64143e38ace13aa1dfc3e3029e07dc3cf8c21077e313c2b384b9898630ea1dfc4b9010615946ae929f0b160df428987cd077e303a25cc76f0cc612e46078cd123aa018458044b98cc6159c3c884c30d264e3c66043e3829e32c41db8663199e0f8c68c84b909c71a9468044b98ee2020c2588c0d23aa018457f43e38ace1f343c880830d264e3a1dfc14d06b2138c0bc8405020620e434987ce8633070432990c30d2219d4199423b8476053a11cc0830f4a08e462f423b84761e943528ca10f9a1e84682423b81061e8433187a50476159c2618239198508ee11c8cd283cb079411d83bf063230621dfc3b90a8a1ddc2c2929f07c6021425880a9242a15f45ec8c8301b20f3c349915e863315143bb858501524a7c042423b83ca1e840a785450eee161494f83e3010a02a434741e58d3a15140f28a6106fa420c5f181fda53e12c20f2c14f0d3a12e42a287770b0a0d640f2808509620afc35587870ee20f5410c80b10e661a4c0fe8a4317a2420c56286a903f601840e88c2902864b120fec3b706b24a1c2a293890b9a0794258839b0ed608043b181fd146a0efc50f41fd83ca12c42c28777010a053c0fe8b7503f23f2a0fec54521060efc55381fb00c207f48f58e6a840336ec7e38ff5039a080418c86e706e608ec39246ab8eee365234ec7a1097215143bb8585029e4a7c04284b107c61a7451c82390cc62faa34ec5850eee151494f8085029e1a7435586f393ee0c0454246aba10608e43318ae08d3b16143bb8545253e0214354814f03f64a1c32686538aba15f422c81c11d6e128420c8520897312e462a87a107c6315a25cc7770b0a12e43d58545250e4e242a2929f0962194c60d856709863052329c3b70a8a1ddc2c2814f253e02143298bdd0ace130c5ea46538b9a194c34785670f22146c261869d0dce1c1441389330f5d1a3e52a82390cc6318225cc7710f4215143bb858514a2053c94f808509622f648418acf0b16018425c8c5c8cf739e473e842f1ce901d603a84a28cbf0ddc90946038e9a4b6a2f4ce3b1d210ffe02783fe88d701ec0b142e982d63cb2121cf7304850b1e16382e886f30de423545e586ee1cc228fcb8b058e2e4a278cb3b0c3111e629e84cb03a90a9e1c982a7069d0d0611b834088d7152427884790a3e11aa23cc4ad08f10ba61af82e880930ecc2af907d00910e1e1c382b385a60aca2a1c1db172513de3c09374879f0f3c39a44f1895a4d9223ac475094913761638588852348540ae8290899312942518461082208921bcc54907d2193438d84dc8493141c9bb4243906a09f20f2c545253d07860a6814b1671053e017879f029d01461b282cf030e0144450824326aa1c240f0402f83ca09240178ce509924a7a124c379049112ce3e68b3886f31e940a7d2eb029d0bfe1b287be83cf08940d040eb8752061c1e68365059e3e8c4a8830526ae4d5417f805501d507962a1814f805e4a7c0414051830e22841b280512681003e007800d018e014a028c77107522f3c12083cf059e061c9ab81e703ca053c0f192db00a20daa122c2450bd107ce16783cd030e0f7c12083a926ae07ca183c38706f20c1a075c7e101d511ae055846b0bc9112e3e3813e83e70d94387935512a201540f18fa6805f00bc8d981f30896092453d81e919dd09262b38587049207a4976444b8f4a07cc00e844b25d6161c2b384b2889707cc301802f1d564bac93a92110286161c2b38c9b06b2112a191c4b70b15080e1b1835f170d057e1de83bb16a1055e39d83cb030a0eac1b28203059e4e542e8815f12fe00840ab81d7277a0c8c00d8305048a0bfa259ccf117ea00ec677444b94f64b1465e435b810e0d6c0bc42b5808602420f9ceab005e07cc00e87a10afa49d43b490bf01f613c427b820905860ad20f9ceab005e162c25981f30ff6112c07d856726d214563498e7283e7162c755802f03e6484428a460d8afa03ec20b84a883bf04bc0ef46039d5645cc01745f9963a19845b545e9879644b22f2d0650625044e00381128ba30d947ba44eb898631c21c4c23f09d6455c38a800707110efe1df81f9263915ee141801a8ad3196c3eb45318cc23462295c6570cb62c7a255c15d0ef60742205c40b016a02dc556440ba47a27a21c1c71d13ee02e451c402f89560e0c017840b25d649cc8b38b508817162c1c1802f0a5614542b3840a8a5700bc2558585273102ee1cb839b17e500be255858b070600bc3d080bb25d6459c5a684b7167d00be2c587a10e66112c3cd815d005d12ae3d284aa8a530ebc3a045158fa24bea279c18921810e0e2328382814b454405244ed89de13b2274c15d0cbd0bfe17f852a8787142c30142fd87860bf219cc339218d12c600e80828407)) (q (ReplayFast.packedGroup 6 0x742c94005803a001201dc01d007502162b689a68077150c5f0402f871e008200ed30f029e00bc01d8eab26c2079400e8567010900760f2814f003a03bc0f48c8283cb0074077814f0401044e22c91c0810b007407784c30b1612f4638401d829e00bc00e81e500750076428814f005e00ec0f985671ce61a4c2618085003a044c234857d26b9044e04280ef029e00bc01d85850476070a042c1f30ace130c428814f005e00ec04187cd0b160f8404281fd022612f46804085829e021425e8c9e822707f425e811316ad07f65408a03096e299c22c927501f617bc17041f3829e07f418b814f03e607a43bf8d1883fb07f4428828d0076053c01780ef04750a360a7832516d908ee8b9805c83fb020c2b284c303e7053c68181e9150907969b08eaa80bb15f41e883b30ede15740c2845900c249d42cd82830a7a136c0ad805d0dda1484265935f0bc20c72089c57501f649d4395815902a6078c290804305860b3204bc3af030a025a028c23f079606a402d8050812f18bc3568051857208fc1e581a90c1a0834089809704ed00ee01d87a503fa07cc93981fd1d5601440a783d6807700ec2b381fd097207a401d856703ca07f62c281c503fa053c01783c71d560b7411d929f010609fc349830e84ff16040c3883908320c8a11dc14f005e3aac16e87a525e207f42b384c304fe198c22c8581078e014428b85450662330c11b84dd0bde32847398589079a1a4c162878f218608ec38b80d902a60a3216ec1fd0ace130c13f814f005e3aac02882dd0b0e162c2a284bd1a021994024851b057e17345da43238fba157422c86d50506105c29e852109960f8a13fc3230f4a07f42b3827f0b0d0c8e0fe856709863b6454041fd80760c8c755805103fa1dfc2a2814f0cc64a7c66293a119f100ee0fe8eab00a21dfc191814f1a0600ec25e8bfd08fa12c2191ceab00a207f43bf814f150907f62c281c503fa3aac028814f06461e94682854706be04bc2b2872301064e84669432383fa053c19181e91a310c8e3b7814f005e3aac0288323010601840f48d0319a20d7c0be4323829e4a7c2a081e91a0507f6755805103fa0efc0a78e2f13ed07f60fe814f005e3aac54c80e50ede01843d28a6f06462a5a0fec56503f9151e0a784c31a0907f60a781fc87af31443bf8c3e877f053c2a38582862f2a643bf8a84829f0efc7558051062e053a1dfd30f0f42194c1df866d0efe053c2a28663253e020c33a803b07ae330233ac3d717cd19b61df86530efe151433690e715010efe33a879f077e020c0a7866307ae07a466743bf83d20efc94f46758f3e2a540a78a830d4a0c8c04183d714d9194e16e8653029d19b63bf8a2e8ca715740c2849f237e033408d90e921a5192e8d3849e8b9b092c91487630b99184603681628c1b0ae484d459fa0ce097c1158e908b07150457843cf8b060f3a121cfab048509069b082408b371ae430644ab879a12aa2bfc1870b350c6618c8c168433031410c413d8b3e04f22bcc1870fbd0f6e2bc83da88a7114c09f44918afe12421b9c1570d01017e332805e853f062414f423d82fe0f242d5823d06e517360ed82c31efd156e32c8cf087af06142ae849f099615fc3b8845905061ccc1eb879a81db1484076451b97f22f2c76c8bfc8a27050c311450f9d7e02948cd44f7870629ea186c30d0c9511e62bc84792371059e0b38bf4866315142a08bfa847b0cc411e44eba3a61844956424583160912077c0ef1d550e1e22d86e2864b07a450642e5a3a6122a165c57908b21a0a077c0ef029d0ace3c1927481df0b7418c936101dd07de215905e83e31ed480340f58a4a3e72077c2dd0632161407780f5074e07140d581fb064903d60e282cb0e1e1eaa077c2dd0632161407781f70d6d03be16182dd06320c5c16e83190b0a4c3c2ae81fb0f561c3c80781f70cfe03bc2c2930f0f561574807867f056607dc38781fb09d60b7418c83d105ba0c641c383ab0b0a137c287809903e20c2c0ca86b10d4a162c3f28a6681df03bc07a81f105c90ace16e831901f613ac26f82dd06320f442c2930f0aba07ec39587ab0e1e403c0fb867f05661d8c3b081f105ca006493a93bb25e90ace38783ab03e213dc9a082b289d7161416e8319010606fc0e244e39eae138482c41bf87a21aa40fd81bf0e56176a253c5a90b4a1d12130c2611c9111a62348b58893f1dc42bf84a688d32d5c01d8b18883b175c31c43e3804a3ada1e2c09f00350efe2a285411a010eb61fa90d28017002c7a541f38a8a07ca18cc0511d5506f60de8eeb1f9909062c08f950f861f7211dc1c11c7908e62be8318843309048f241f38a8230f2042ca850f9a296a028c05103e602143cf8a470ace07962618a3c810b07cc02881e5010a1e7c100ca4b14aa150493940858f3e0214041856508d207f62c38541150902160a7855b0f3e403c336867f01521e5c234858b096e29bc3cd88330b2101460f280510a8a07cc042803b03fa2892042c39b0a8a1dac35f83c50772439c9c490eb0caa4a7c04184b1057e289c51c80a90e6628a410c83590402162c3b187610d8e404a028c1e500a207a4529405183ca053c0f98a4508d22a6404284b100a21594531908f06b205344fa9093237d02160a7846915320ee42c28a37010a02c4349915f0b16036425b859114d907ce0f481e583ca) (q (ReplayFast.packedGroup 6 0x176c0cc819d0c4e142c004419d801e1cf48a5863d001215e2077c7690da902d60aa856080ff02d405b81d880a7014c2a2800f0d061dfc3824053838a003c341879f09860ef4382812f00a649d439880ef0e4a067403f847c833b1e943cd86510e2e4392077c00f0d061e7c029927509860e5439886650f4a194c3288023064e036490a873480ff0de43d2865080a7003c34181430e0a04bc1af8176801f01fc3cf8053001e001432885450ca6439c2a5870480a71e8403f400f80fe1e8400780f101ee03bc0e286a9015a014a077c1c5001e03dc0788005044a19442a291bf01534b34392400f800a19440e2807f000a0dac1ea8285036e07ec007874680ff01fc93a81c522e606fc0ad800509861cd439283590eda02a407780ab050a194c1cb819d0ca2196c12b836f06e20b0c3f3419d80fe00140e281bf0e4a49d40ad80a901de0a143299165029f1e942a240ef800a1c941d581a1062614fc077839b0efa45943268759110e194a054c19517e2089203fc005038a0f9c398939500fe157c189870f201e02ac326906f0ca6174c1398285082e0874184407f8e620f9c38286a9075602a439a84c3272a03bc1cd854b0efa06740d0807f0ca6053c19381fb04721e1203fc6a9015246fc05687c50eb201fc9d08098833b03bc382854b073602a439a877d06b21cc42ae819d0e4a1d648b293a10ca611f42b281f503f2023406e43e787ce130c398857d030e16042c386a9026e07041f6876f0abe1e9480786510d321e3438b850f0a7a118400d802708320b7a1f6c6a9026e070438283ab024a02a439a80ef0736152c3be864d07da19443ac8699064e15742c8838d0ca608d48f3828b20b50fb6054873506b24e8423e83ed0ac91606180870487f30fe430944838cfe120a190c4590a1e2bea164c2c90abe16043cd840d0a16055414290e306260c8422941f587524e2487586f703e9150681a854120861b1c8204541a06a1504362903e8a831b0c81a42d387520b4c384830485f710a474d408b84be022c6048e5c83ef10d40fb42b186ea4dc2144c54105f60a2415847af84e24c423cbc1e102922d2a395c36306b22e422a0c2fb0a8210c42118e8e8a833a1c215904a867f3e7c1fe908b067d055e2a0879715ca42f40ab8b7d19c1055e66c85410f2e2b943958ced0f461dfc67783c902ae326446690bc82af1e5c57286510152055c5a68f7d18651e5e1808cd88e571e9c2a046518ca228243958797037227ca3cbc30115011e163288a0903721caa39ec4cd027d194639e8a950ca21dfc540473d8f4e1caa328c3c90e561cf41b286510286052c07285090e76476c8ee8f751f291cf6530872b119a1e8c54b46518ca21c4c54b46518f461caa30ecf730ca1171e17980828b17162c58e861d037207643d38c0d0736084c5fc458b96fa30020ecc58b0f52162c4f38797157a1e9c55d8f09077a2ae49668ab10b8e2ad4559854b0efa193412a92810b2202ac0ec8aae8b8f162c39e8a9b0f2e2af42b587850f2206ac2e347978f46162a3c2cab90ad649d476c8aac8f030f2433681cf0d01029622c85732232029425242558aaa0954940440b881602cc560477b8b4a252a2adc55501c509861308f528a630e0c0598ae882cf059c298865b0ab514c62988cee8ed72ac432c8ae68a5714ac58b8659169d17e62fc8b4c8ad32ae42b48ae48ed31cbc3bf83188eb31cac2a286570e491d2e0bb8125237e0c4c3a3c725259a151233ac3e30a8e4cd438a451f8aba434a1e4c67507922cd428f81b9159d147e1808c70803b007428f40d1803a03422d7c01d0b5d0d5e00e8356824f00740934741803a4e4239ac01d14bd1cc600e8a408e5f0074625472b803a2a3a394c01d19d11c9600e8a748e3b0074629471b803a325a38ac01d19151c3600e8cac8e0f007465f4705803a29fa37ec01d19ad1bb600e8b548dcf007464e46d5803a30e235cc01d19f91ade00e8cc68d63007468446ad803a2d0a355c01d140d1a9600e89368d3b00745eb468f803a319a341c01d149d1a0600e8c6e8ceb007463d466d803a31f2331c01d18fd194e00e8a328c5f00745f0461d803a301a2f7c01d17ed17a600e8b8a8b9b00745bf459d803a2dca2cdc01d1725164e00e8bbe8b17007455b4589803a2b6a2c3c01d13e1161600e8bc08b0700745d94575803a2eaa2b3c01d1779159600e8a1c8a8f00745cf44bf803a12fa2a2c01d1521150e00e8c308a830074673451b803a33ea28bc01d16cd137600e8cca89b3007467544d7803a345a261c01d152512f600e8c0a8973007466444b7803a3332258c01d196d11f600e8a6888d3007462d43e3803a309a1f0c01d17d10f261f08c8307920f8c9368c7687c700741f08c830ade31ec2cb88cd18aa1cec2d5871301b2050c28a85ba87c300743d18c7a87af3e3c81c821f1fad0f1e6e6822b1a650f0607d81ba80a319dc8ab8050877f08fc79b90a4871f176484c433189b2187426b43258ee61dd4010432386ea167218bc071083d0c3e24b827085c345945a481cf16990b7634980d90b750aa600e8c7f0552345a162c01d07822f5a146c5e9051a419c2189052851b10d47c9423b9cc63fa40828ec480eb3e8403a90ca84030ebc02c80ad04e907f600e8d5283e700745279217152107a6397884e83cb15cc29e414f803a29d48b28a3281df) (ReplayFast.packedGroup 6 0x49d48b98143037e1d049624027805a1e849d081c500a6003c0178027007e06fc0338089075e018424e921500ea3ac41c08243014202641b387410cf5028622286d904f501d6013802d274200fc0078053038a00bc0df806700c20a1424e878880c3014c0448525005a4e842be806103564502030c1ed0cce14143aa873b01321d04291403f805a009c01793a1014e0714029800f0afa061c0df8067075e01740d084ab07fa0a14060803f00ea0a0c29e801b099610640e9863300c101d6299849503da0264144403f838a029c1d781a1070a14e403a4027805a4e8401f8009004d01d605381c50afa017414284f303a100fe0078053005a00bc9d081bf0112149c2be803f0d021a3c1f484af0216036483a8436807f003c029802d274206fc1af803f02fa1ae201fc02f0a7e00fc7e086fc807f003c029802d274206fc1ca80890a7e149c2be84af0efa042c06c8253095211dc2028436804f00bc01693a100a6003c2be8187007e14f401381bf00cf019c33683190d1e0a3c34e406786be1c8c0978176804f118405381c5075e01740d08027036e106424b880106fe176a030c099058d00fe0e2802d2742133429980a71d7e4ab40e084e509ea00fc02ec3af1fdd00fe15d8099254100be01681c50aba11649d0857d030e002413f82830a7a1a8c35384cb004a00841fc8238805b0714029800f0afa061c01687ab0ee20f5439980b123661a4c017803f0ec613b402e84590aba0a0c273849f03a2132c064849080bb019c030872f05220172033c66d01a21a3c1e484af028100fe01781c500a600b43d5877101621ccc007857d030e13a42df852d028600fc27a853d0aba0174030871d01a20d6496240618efe146c1d086fc80bb137433686b903fa05f201fc02d0f5646cc39985bf035618a2017c1c5005a1eac05886af23661dc439983d5014e003c2be84df0842103428580610f360f0c87191d302ba4be429283150dc603bc2e1802f075e1a3409382bf203a40147e78407058a087c1a0402f82ba0f540c3821103420a14756402d814e0714007857d030e1dbc1d98313005a0f4493a917302aa0a1402e8551005e103428590e305b60e4c4bf80a10dc6034c01f847a805f0714007802d22e601742a8927502b6029c1898053239e00bc3b1875f09de0a242348707049e12e4258812f096a3c92017c02d24ea056c05381c50626473c007917300ba1544142815501f60f44055855f07661dbc2be8187005e472c27a853d08be125433582d10c9a1a2c2d483d905b60a341c9846907c208d41ca8256805f00b493a815b014e071418991cf001e03ec1e883b30ede15f427c8751067a128c14c92b4805b029c0e283130f3e157c3b7857d030e00b422c80610226032414184db03820c82016c0a7038a0c4c1d9800f0afa00bc20b8737005a0f741328067018e0a1425584fd05be06c42ef402f814e071418983b30ede003c2be8187005e01d4206850b0592438c3bc82bf01fe05740d681ab05b60e4c7548ead0fd103fe28582b5254100be05381c50626157c2be815509e60b6489f845f005d01d605381c506261e7c2af876f030e03fc0ce83dd0e9e457488a807503560c3c32083da80eb07140299215094601d40848224833b07140538313033a18a420c8109015a0afc95a419d814e071418980f70356473c056879c81ff029c0e283130ec61d6c168911501fe03dc0d591cf254103fe007921506cd029e07f83cd001e0d9c05341778d721b5437e828f0bdd029e05380ff07a20f340ce8fa100a6003c1bd817723be0e041ba8125038a089416087a5042908963a08e63011219d210ac74105764bc41218225011219ea053c0ff02ee0f540e281ad014e1eac3af83d90839029e029800f06f605dc8ef80ff079a0f440e283670e820fac0d88195014e1b7c15882ba83db199c3a98504833b03fc0d680ff0afa13f40d8919a82ef03fc007857d081a142c0d684fd0a0213343a6845281ff07142be819d0082013c0bb80ff081a4e8423d90e30c6a1b8c3ab874d0f3607b43d583150c0507b62be831081ff03fc00781f500a603fc0bb819d008e013c020800f038a11a4383824f09721dfc26e855f0f3e12dc86984b1096a07b410a80fb093a0f8c34c906a842b272402941ed80a615f410a81ab094207b41754215843a40c2016c57d005a193c2eb40ff82ee06740278041051a1084029821502ee06740238041001e07143ab82f9082e491c07f82d1093a180c3d542f980a61d343b0850102ba0be2188c1ab06a60b4217cc0890e8239ea10ac053033a01040278177008e071400787a5051a03fc07d80891cd63a4436f82bb095e4b24394868f0efe1bf207fd21506ce1d0407f41778a160024285819d024a003c10a8eb1028613bc17c824f02ed0be690a804f0082003c3af82c786ce1d041c84215838a066410a422588d21c1c38a84dd072a1c041634215830e0c3c285819d009e01040928053001e08543af80fb05820892127c35f08d1089617c84690b5a151a10ac1c5032e06ac07d819d008e0134007837b0afa089431687650ea618cc10a850523ba132c2ef87410a6e008415d86450622093c31742258a160674007822484e70d7c2f441bf88d206fc3834225809e010414481f588d21c1c3d281bf8efe13720dbc57d09f906760078ff1038a15f40c3914b0e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x9c01b8cc5039e2faa042c02f004606b2017c7a30091008e02480db0046032c057802f012e0214024855321064db40fb40db805e012404b8f7d010a036c48281450bee2f9206dc049012e008c8b285f70f52055a04bc0d1012d02be0fa8026810b034404280978092008c0fe40858092025c01380af019a02140fd83a4810b012404b8027015e06e4042802f0046317459781830ade269c60940af8092025c0138085005e02bc4978c59037200fc59740af812e009c05780e3119a07d40248023019502be0248097004e0614004802f004606e47b780af01971ea45a240af87360ef43b6817f0ade269c0e681451845025e01782150baa0122042c0af004e021401780d10046032c6678b470ade269c8808c2b012e038a065c085015e009c3bf8b41005e008c2b789a7220230940718097198102be3e480858092021410c80d10602330a042c04903720e7c013402f804619443d48048804701240178555004602140fa8027028e1a141d880cb24d50216011802f00921e2c0fa8027212e1754615812d1db1008e011808513fd008e0178023004e02bc04281ed168d02be024802f0bee04a2011c02f009217dc05783bd005e012406d81931cc2008c024802f015e036c2b98693218603649a940db815602cc9408685162902be0178049010a17545a34085844200be1de876d0092084c0e8802f004e0e649b6895d167e15bc7be82110f221e3c84481a721061e9c0c981910d2e1a5406f80db197602bc088823d24921ee437486550b4500be0e88213009200bc59f8f7d119a308c0718cb50f4e057465d877f18b100be0248213010a1e9c01741d183a20122109c0490426074653292cd03a1084e02481b9042a009a011c049142a008c5cc936d010a009c0dc8b06804701241108b070f162dec34c821316de0e5c11b8ed9071a15ac0718083183a008a109c04904422c1c3c58b7b0372009c76c85110baa064c5d180ab24d5051e02483990f16084c5338be7028e3092096c511032204b4661412983ea04a458a83970d7e01240c2855500121e1c2b980d3044a2c8401180d909b60c82112c4590766061400484db0fea122c326867f015603240618257046a089407187cd01060b2c14184790a4108961e5839303520b541aa8482844317dc02441ed806e07b20fac1b9009103463d380498386088425b804901c61f3400786b6809311f400281f50386034423e8005038a088425b81270f5600b404191ef07c6017c1f080490586151c04c86fa84431e7c26e80d10efe1c1a10cc1b9004d08569b684b10f4e4db465d927d19690846013854d196907f63d48cce83a31e9c53641ad99a21ea425b417d96fa27e205ac36304e5021604280b5259a05f43d18cd282fb15bc5be86231f8a39cc844808302861c5c34980d90a1216ea0aec18506ca067c0be40b5a59a1374042c1a3105100fe7be8144805f2d1c9668b3e804f009c56f87a70b11009e01381fd15c1009e01783bd0b1202142848027157e1e3434c8210804f00bc10a8a9d077a02142c483d10f1a1e2c93a80fb0d262b54013916503b100be04285890e2e085454e878713d61ddc1108abf02ba2abc05a803f005e2b5201fc3810b12142434f87a9007e06b40d88ac90a02086405284190d42006a0aec58902ba038c3bb9097064e084205ac085042a2a741108abf0e2e16240ae80e30a121a7c3bb9097044a2b543d48add15ae00fc34c854b15920e343be82350c9a1a8405a81d0844b27ac2c48777005f1ea40174221842a2a742c4878b15aa45949668aaf123e2b720aec0850e76085454e808502ba1ddc01f85fb159108564f58f7d111616240a285f715a902162c4808504231ea456e408595b207f4570856b0b123b6404292cd157e2a743c58ad483fb1e8c2c441f78baa2f92042c56d13d602149669089157e2b5406c85730bee430c35d8ae083db2c5432c90eb0a962d020f0d2bb237d038e0718c8f0e2a1e8c648839b190e152c38a8c8703c206e417a8ad081c71e9c38a40cb81c6032c19f41e1966e15bc38a81e116fa3f147398c890e2e142416e85aa83c32cdc2b78512837f437c0df86170c2a13aa0e0c7a103821e8c0e141c18f4600b20dfd2091f5e0cd40df81c108aa07b40f08ebb037206fc7d781c108aa07b419a81f703fa2b841cc8213198907f63e6808283ef07dc3d38c8e83ef295c0dc8ad10aee498c64281ab0d2107b67d781c108aa06fc19a807902860da41f791170f464b6c87e86ad0ac6188a0f0c6b70e2a1f3425b41c1866a1e0a0dfcfaf066a10841108112836f02443fb8098833b071c177417d8d7e0a520bbc73503861e8426187cd001e04ca01dc03b0e39056e9b082ba828315ac0a0415582aa1e9409341559f621c3428b8155024e1f343d084d682ab003c3584141801e0392097c02d0105049e09386510792159c033851a824f001432841139f2207dc17d8e8c82131e5c0f08c9481ff0c9418e40efa03a1b0c80f40d38aaa11640f240b18162034c5bb8bae81a7196432b8b708163055c5ba86611785029e03a85448143003c0e14075800a19b435c8067825e16b2030c00f0105014e125853109ed009e01384f5242a15f411f8209056d00fe56f877f15ad00be017936d259a2b7a017d36d15b9009e00784a30356165c918400f801e1e94016400f805a4e84029800f004e) (ReplayFast.packedGroup 6 0x554098814d0e3a1dfc3734131802a021c05a8178803b0d9c0dc8015024e00740308083026212d4347871b0f9a05342e784d91c721c5c0fc90bf0a8504c60dc80b506ce005400e808700c23fa473c82b3058101860dc800e803b049c05a85e90aea166c00e8395259a164c09882c305820184993858480c31f340304131876e049c6de8dbb001e04c404185cd23de1e7c2c241db897a16140ed8662853315547da429583da07cc0ab427385d209ca148d04d1d22073482c428f82ae07cc328428d83ce165c74e428989f61d3404242879c0e066470a41f583ea0a1c0f381df1cf907d68138e7903ea40ca143ce75033240aa0fbc08d03ee3a4a142ce9d03ae4182104c57123c20824073427f83ce415213dc56903b2196c3b54273a0d241747268f5a84cb3fec80381e71cd5098e04481ed02150986044817884af06247aa406588b60192129c23f07963dbc225424f88b24af46d8881c80eb01d42c9424d83b600c2125c3cb047e098a122c571087e16aa11ec5710a123f82116c4e320d9084e396840d1b8e1b8c359907e81c7071c06980e30769084601b81ba82e3121c0b841fda1aa1f2a0b8c6dd019d05be87c804882770b3400a40698372001202bc07123a100c60008f7e804f065401340018b2e092c0008f7b0882393c02b807700623ddc0b8816f1e1e3cd40d591c68063015c1278f79049600047bd84411c9e00c43af8f810b92097c0348813216e469488282111d5e119412584411c9e08f479a8fa51e1e1d7426a8f8480d3015c03480011ef61d7c7c0824f1ef2172412f824b093a3ad47c185f10425015e034824f1ef2092c0008f7b0882393c018875f1f02172412f8edf00ae0d3440a813b04961d7c7c087551d7a186a09dc24b0ebe3e041278f7900023dec2208e4f00d2097c09d82451eed01a612580011ef61104727875f1f0208b41264001849e3de412f875f080a0124129800300023bb475740018ebe3e042378069012a3ad400040698ebe3e048d287eb221e17d41258f6700d207f2129c50b0495093e12584471c9e1d8c7bb816f02e23cd478780051dc1092e3af8f810496393c0cc825e849b1d8c7bb424b8ebe3e0412f81df03a23de49038f7a848b11bc757817102de3c3c8cc8f34847b44f40b58f0e84733d4c81684e120790896112906283c3033c02780ae836f06dc06740f9883e0122079c0f30f521bb2079c0f304722d62079ca0301f22c2c5ab8363010e03cc58c92cd03c22d2211cc7a70dd903e611c8a9e81e706ec5858a030dda15641b1808716ae1e8c3d38b5b16b20ef42b9865921d60b842888ed90f222c9434990c301b203cc07c810b020e1b140558233005e076c59942398dda1e9c5ac86ed14064db42ea8b48846b183c28e4225868641da110d2cd15510866346816700a63b3210ac4210c41084e2108624842310848c841fd884244c2011c437004507de30f802283eb10cc01141f3895e008a0f6c4bb0045079e218802283bf10bc01141d78856008a0e8c429004507362138022837b109401141ad8846008a0ccc435004504a6094905e80a70e0c0294001885200020c9c363212905de15c817683233eac30e41838da20e3a0c0c7a7000905fe1e582a682ef0f2c1c4415d864a09320acc325066d053e1b1835f06b22e0a0a3c5dd07fd05160de84430fb505062c1877f0bd104e60538592825f0214024850707f504b639686ce82533d7c2709072822b303458e890f028a303a06bc86d022e1434094807b08ae013c00d80d71fe215640dc9155023a15c408a876682531434042411d822e058439d9154822b1c440c5841309ea045419284630a7902260448022822714ac2fc4111881601fc5e440ef8dca037c32840e3899e075206fd00d01c603ba057c0af01bd040e7348e6d0d8a39ba074c4cf093a0472071d00d0d8a1b1c81040af815e0982029c05317e9025e175809705da3a9a06fc81f04c1036e5088e9081a3185c3058048819f0a3422b8022819712b401140af82da05bc72140a9860e1662000c4bf0b5e1ffc00091f681434a6419580ce812f040c0808e36811b0234011408588aa044c011404988a20a240114005800a0052016c3e90045005604281c5005a0eac0c28705002a03a43cf87a1074e0cbc2a2812700f2152c0248137026a01648738652809300b40e280850e0a0d9400a879f0a8a152c1d58fa30dee4e2200ac02d0e0a070c00a86f70e1e31242a2401589860ef400a8731009200b40e280850e0a0d941d580eb1f46194c0cc81951db2049c3d285450a96459487593b50e490056016808506ca0b3c0e283ab030a0f2c4bf81d712a200b40428365038a0eac1678305000e09141b9801501ca13140ac8143256e1aaa042c0a101ca1c1404285450a96025c3d0812721ce194c0548735038a0d640a680cd0e95025e2618097024e02140bb409780921cd435f91010d561f3409740858e6a1e7c26187cd00c2070a024c56f010900b63418705005a049c3bf814e805b070c05784c302820ef435f80490f22025c0f986930e6200b493a80fb0afe0a1c1e940af8f3e07ca024c68306be02840728b7d0d5601240ef87048093194c34187310092049c0c08545024e025c3cf84c2812f3b648c0808582821aaa024c7a503e500be1d581e6804f38d409c4023804600bc024808501a2334c9668cbd0baa)) (q (ReplayFast.packedGroup 6 0x340c03383c8816b002c1d78041238a156402e80610122092c13480990a1a01c49198083037202d40be822d0ea21f6205ac00b008246fc2ac805d00c2024412582b90ca20ebc8e28269101e02642868071246606e406080510106061400191230a7205f4014826d01fa0f5c0b68222805304a410f86c71fb600a42708f4680c3002c0c281b9047e0ebc1e58041237e018405c808506ba02d409391c50182014413b82b90106043c07c8b7d01e62c240338b3081f3002c1d791c5096a03e400587a302863ee45e28713161d049e981846b05aa38241c9410f801608fc1d78041237e018405c835d0372020c7dc817c81f302bc3a8834f05aa104405640b580160ebc11f81b9238a46fc060805104ee0ae405a807b260600d614a8035002902e6005850d048501860058041237e156402e83af238a002c0dc83af018201440c2823f079606a42ac81b70092163c286806104d202d400c807709a20adc0ea84950bda14f43ae87490b4102d61e583af047e061405682d50e15018692b82ae80a30f2c11f8d8d00a209bc15782ad00c2426424e85e3009101060058185047e0f2c1d781a90372156405c800d018e0134020804f016a09f48fa80f9024e043c3b080cf0a1a01240fe841e821f002c284873b0a02033c304810e824f002c269832d0a120e4c29a823d019e04762ec831e81f3002c0278041001a03e4269811d0a121d9c08787cb0c120b92087c00b0492491a07cc00d0696477439c80cb0e9a0782065c00b0ea6143407c40b987960ebc0c280cb017103f61eb822904363d12065c3af030a094c1e5838b22961f02061d0d5001502e6129914b07160d1205bc00b0b2e021205ac60d00b619dc443409d8ebe1d84057409780621f6c10d82271cb101d60678f3915d901a61ae83eb019d01868818eed04e9017e8038043820a3b2201dc1b90a0e10342c880f701f606ac12780390ab64a0412a804b098100e626680e6806b032c1474023850e34f200ac01500461e8c53d4023806a292400a80231402233452c82cf06ca4d8c8be83cb14761ea434c8650806b00d453c87a7002900d63bf8a70804700540dc89ed060229c200eca7913ea02e451b4013801e026422686b52466203c10784a3010605a43c984a71005003e04c86350bfe110c0dc874d001e020c3088168801f20748b5861923a648cc26580fd03aa4af2005c1c5038600160dc8005003a01a4030801d0372003c3d280692216005400580ab00be18dc0218087020e036412086f915da10448e8400f83720074034910b006202d400580c30192065402f8127006a003c041803903b61f3431f91ef00761a4c1e681e3002620e401192a10b9a3e543b18144807300740dc80690f3e00d6885813902820b141268780801700740dc855d00ea0c4c04b80b7027600e405b81b9002a043c76380971df2027400e8069221600c402f80b502621d8480485cb006a01d478f8367242a020c0e4855d06263adc35f87a10256076c80880430e3e0f9410a833500162042087c097003a06e400a80b700d2442c01880b502621d8409d855d00ea0c4c01c810f1d96010c10f82411d8100e63d5803921a5043e04b80b70372017c00e801500d2442c01880b502621d840808efd06ce4854041813b0aba01d41898eb70d7e1e8409581db1dfe010c38f8409021e3e5c1fa8ef682633b147f481011de902de00e806900c1025e00e855d00be0eb404b40a7889e1d7c0244097803a06e440781ab0aba01a403a8eb7002a025c05a823b0ec64a8204bc6e1058501d600e806900be06e400a855d030a01d41fa813f2376046c04b82c3059a029c0d983291d6d025e00e81b900be01d40cb80690aba061475b83f5027e046c08c91bb22960fcc00a8669016e14bc0d981b5053e04ec14b813106ae0d9c04b413180aa0d3a05bc01506521b84053cd331b8a04146a840758a3e0072034c1b9003a46fc066855d030a4bc433290d30c961eaa02fc01d0aba017c0669265237d017e00e805f00c3056c161405f837200540448099016a398c3b18e6a808717a42c1877f0b2500760348061003900e696e87ec804717fc02185b2803b06e400a805f010e020c00e83cd016a01d434780230072049c25a810d016e1a7496683af0262029a01cc6a50d7e1e943d0866d0cc6153c91c91650e321c7c31f938921d618ec32e85a30fde1eec409821502f600e411940238d1e0054043809903e605543d287a10cda198c2a7923921d6043423b802309c209820aac015010e055409340758372005402f807500ce1bf20aac1f70ec239e203ac05f010600740aa81b90f4a005403a81b9002a1e941ca819303e61e84043854f22ca4e24390877d02f21bdc083864d0d26036416286371d9e3afc9cd81af03d20b8c02e804d009e17b20c9c087021a02dc055810b01b21e943d081790d260f3475881430326049476781a1075e0b120bcc63f0551055602f801d0372005409384b502aa1eac09c83cf0cae1eda0aac1b9002a049c25a83cd076604c62af8015010e042c08680d90156068409292e90325017e041801d079a06e400a85e90aea0e540988127259a164c3cf858523de15ac2e68e7301f6017c349859d058624941184131837204c43d28592826306e40a0401d8372007409885e90b36003c04182fd0f421612098c1b9001e06e400e80830d7e) (q (ReplayFast.packedGroup 6 0x26c093804b029e465c838414f824e116400382710281053670f8def0bba0c7a0a2c145029a4144014827e829b07ac0a2812b082e053472690fb21ee3cc40b58f62829b43dc838414582563a2474f85dd07f61774985809a825704ac0148e9c82570664095814d029e07ac8ab8144829f0664202915709ca053c70680d2829f43ec1fd85a504e505360cc9068828b38340a0c09b01a6012c8ec85a90b4a1bfa095c19920a1048e0919068816f396c39f816081530ea405440618052018405b90f70281036e028803480c3018401480991ee6033a030c8a900c200a400485d90dba01043b086870306190c7b9809908ea04ac8ab853d09ea00d406d40b7805200ec28c80b68283026409c413d805a413209dcd97018d04e614881391d0a06b474641398522075c0f3904880b7008402d830c82533ce441a80c5025104c601a915302ad04be003818b2145043e8be8693021d04ae818902903ce39ea01dc03b209a41240e89052807700ec82c81bd20cd00ee0d681df20bd002e01d800a807300e400541298532002a093c55b0015003e007800a82470a34005410f848a002a071c0e30015035e06b800a81ff488400540d381a6002a052c0a5001503f6124800a81f30e9400540e78f16002a068c4930015032e1da800a818f446400540bf8fe6002a05ec5d5001502e62fb800a816b471400540ada506002a04dd281001501e68a2800a80df42e4005406b8ae2002a034c507001501862ca800a809b156400540078aaa002a001c00b0ab2061411f83af000601bc22e8007238a46fc02e80ad009a0f2c0d4820d05aa03fc1c9853523fe048c1f78061017202f417b406180161434004404d8fe2169420180d0800f002c2ac83af00de11740358003047e01341b380070a1a01843b2816e800f002c1d7823f030a026c10681b923920c940038185047e0f2c1d781a902ee09f42ab80bf0bc6033a026c00b037201ac03791550ab20ebc22e8003047e061403c814f079606a4106804d016a0cec3e380ad018e01a413e40c7801615640c280b90042190c26881e4817317642f08766816b0e2c003832506921d340048457075e178c019827c809b002c0018079029e08341e581b900d601bc8aa8559075e117411f850d00c201341c580cb06910136005800300d643e41e58559075e01bc22e823f030a094c3e380c7009a02e413e9255009101e60058559075e01bc22e806b000608fc03c850d00c243e407380b501a21fc2073cdd91a6a07346eb40b580160f2c2ac83af00de1174001823f030a1f1c12980ad0172013413e925503e901e600581b900d601bc8aa8559075e11740418003047e061403c857323c243e41e581a9239201a413a827d230a0a7440384a504a6190c37181e080f308e430a87f11bba0cea037c37b0016000c037807904160d9c1d781b9238a165c019406b8016000c1d781b90ab201ac8e291bf00ba3e5c05a820b00f20d9c2848032816b002c05a87e30fe21694305812e816b478403e87e280d70dec035813f001606140dc83af000601ac05680b9053615c405a8509047e013413e80e7052e0f7c29a8773041213fc27d91f5066a04743b340e7801614242b880b5230a0a7419c8259094902e61d7823f027902d630a873b0fe101ae0018019099a045c03587f10e76002c2b8850909fd01ae00585710c2a185c2824033a39202ba009c40d0899000e0058029002601ac05c87a9237e00cc05a8003029e039c07c8035206103e63a6861881cf002c2ac805d237e033c042840d07f902e6005806b01ce14d43b9877500121b8c06b80b881cf002c00181b90d82002c05a85710052000c1d7823f030a04b412e839301ce02e6005806b002600a405a857109fe1d341d7823f0372472405c80cf03c201a41ce40e780660ebc11f811b027a0a8c75f4033801602d42b8806b0052004c00183af047e06e40c280f9006604b412e80fd07260a84073811b0279039e0058559030a126c07340fd8016000c0dc8013005201ac05a80f9006614d434d40f9801615c42ac8185015e4bdc2668795051102e600581b92392002c05a85710052004c00183af0372156486a91ed0f62084c20682d6816b002c03580290026000c0dc809302ca020c05c80b51c920534596835f1cf502e60a58e4916fa02d605a80b90f9a283205cc0870f9a2c4a05ac9fd010e2c12049c7a3001501ae001836680c3002c28683af0172013c066828a8027002c2cb8003029e002c00180610ae60ebc2ac845d00d601c4348801280c3002c2b983af047e06e42ac818506ce02642ff8b0d08ba01ac03884a104b6128c29c808305460e4c378823880a31ea400540418f4e002a001c00b0f4e000a014c5970015000e0058041075e4714060855900ba000c3f180930a121cec3a1400380160ebc02091bf238a02ac0c2823f079606a40dc8083000601845dc82b9005202d402891e2816b00543288b7d01234b34505402982fa014408680290111018601e8183055d014614a8029848e1b8a001c00b01061e8c1d78559008246fc8e280c10156017411f83cb03720144030808124660264048880f049601c415b82b904d202d4086800300522df4033cb09096a2c3a014c00b0a1a019c07c836107ae03cc3a8875b044a00a43808b6a81f30f2425a8b3080cf002c349850d029645f407e87510052) (ReplayFast.packedGroup 6 0xa43b340b18efe2df4079407580a2055c0458b51169e15ac91c8ed90e2e2c8c2e880750efe2cc2051c0991d2101d600a804101e601d466d408b81162d440a88c9a811715ac26f810902be069c25940758346024c02080510776022c05180751a064b3466e8b7d010602f457880b10d2602cc2c881ed006e1b2c32c8bfc816700a406c849d034a050c8ed40b1815a4e3c06c8262814703cc048cb7d010600a4087408b8292022c3898d028117440446685111a0a439c87592cd17fa193466e809b017a033457840759946328464f92cd0172324a035c5ff0c21019e026807108b900be026802e80bf13c49b4405780523a42021c06904b5009e014805106ca009c0dd92a1006300c416140278052033c1b2835d0082014402c80230266013c0dd91c9032e100c2f192a30586009c0be805f0162010c0a58e4a804f010401480cf010a014402c83650376455c0cb91c90ea2008c0998067019e013c1ae8085080643a42f181192546015c1618f95004e1c0c0778d8b02fd019e0a5805100ce016c04380910029019e1b2835d0052455c69f8fb91cd606ec0cb821680bf019c0be40598052033c011804102660144981889100b2052c2cf8b09161e4b3458840598052033c981889104be1d440118041026600340288e471eb23d74801822b0b9617cc0be861b102647243e98ef100bd00c600182c080470034206821c801b1d84006802901320212008c04100c21c0c091400d805201ac003876100b2008c067803100ea121c23f88a90da603e4008800d262101d6018806b00b21d8401480cf00460512035c0290ec20164067803103d501660188761005217f40388317239e46a4061805100821f2c2398130809714e429d8533090a44fc02580a2806301443b0807500d600a400380990046033c00481c10832034c20b84cd099613d401880591d6e148402581bb23b249d481b403188b2001c06784a500ee47b401882c3009101de02583c480eb0264028806102461d8401480cf1e7600d4020807506ca47840458679016101d63b0836700ee0b0c160917300e901de0918029019e3cec01a8077032202c2054c09316d9027e3b984cf01a5025e0bc80d280f301cc063406389a6058c03c8256808f011c0314095805200ea047cd97008a0532046c0cd006101f6161816880ef055412f4075800606ea02dc0870ca1015e02b83af2545015e1618aec807b01ac4868415064a15ea018c0070042155c92e402584d609a42464001806200f4012800d08224764018803d004a01dc05685fd023a0034208805700b2106c0158419000217ac694814080b3178c19940578b524762012c8a9006200f408e8459000e015c20783f307ea009402c82c10586016c2db85bd02ba1bac72d819c80b700842ab824680b300f4018811d00ae103c0158dc901a6016408d811f087217f49504059807a00c408e805707ea10e400085fd1f9a01d426080590a5206ea012c03d0062047402b84390bfa000402d80250cfa01d2012c8a9006200f408e8057000217f402d83f508b2001c6e4840f07e60094375802b01a61bbc72d801b02522bb2012c02503a61b9202dc03d0062047402b840f0056001c1fa83f308b21b8436d8eb7015a027c8ab801b01a6133c074805b0575015e0048031007a17f4014802301a6015c03e8141262200447cf407d89ea014416082c324ea084202bc009007a00c422c88a9000e372402b82710255015e018803d0bfa01260cc9012807b00c400390d300ae06bc0c9800721a6049c01880010c121b743b09247088600f404b4031800e031c0658049024e434c01886011dda029a024c029018e3bbc00391570196031c00080850dae1d5c2ee86050c720c94049876107ea038c16084450d7a025c75b86491ed60d7409492ab037602cc0d880f7015100c6063800721a63bb40244001836a372404a8617011e0004015c32507e60022000c09500563e5430b803100fa023c89283f50002437c93a80d3036a02547ca807d037603b408d81a08057000404a807d011e44940da808d1cd5000604a807d011e44940188761005606d47ca8459000e10e400082710315023e04a800700fa00c43b090d3005247440674001878e0002018c0950062023c08ec0510579023e0188095000e049c869811d22ae034c01485d9036606d404a91e11f2a0f2c03e81710e9a0104090852103760f04056808f10e2494c2604121823e04841a441b39e2e0252018c02b036a025403e8007006244948e890d2805702540158192806306cc0188227045239b20dac0951f2a22a442d41b3836600c204ac0c7012a032a0d9c36d1cc504e62278138835f00a406740b3808e02cc89e41ad8f7a09e2013d2a11c8a009c02141a980f645248a3840d1b36000a0d0d2a1037e4ad20ccce6b0332401a0c9c1271b1a030a0c5d0f9018e0aac0654183a6da08820bdc07b010905e608d93432256011c0614177a24e034a059d34301a5007600e817700fe02cc5734177803a01fc5f9416f915214f20b6cb7d07e203ca0b5c3290805056e003848e8257001c0a083291f3e04ac008800d0f5d0556734822b2011053e00480d2829b473c061413b808a04ea0a2c009028104ae23f8f728247048c0a281d7005241a2091c123025641720a2c1231d2a04ae0148284824704ac01481228257455c095814d028a)))) (q (q (ReplayFast.packedGroup 6 0x843ad802300ee07ec0db809b00fb0eac02691c9019a120479c8155061501de041800100ee1a4c31f8b7d162501de01880de80ab024c02a85410eb61d4472d807701ea123499d86f507ea04fc1bb80b480ef104429040558b6e16c4083809b0822027c06480ec806700a400c8093030a01341a880210b5216dc09680830136066c8e4933f006602cc22c811480671c5c02a92390d9900860378019026600a420780210236116c21e803302b501ce01487ac80df00a404286b5101e031a012c029005a06ec00c87610e9a1d5c03786350c6201cc280808300fa05a406691bf011a038c00182d305e2060c0124073888610ec061802900321d84019406f805200b40dd80190e9a0674036806f080204a2037c02d03760064014819d0ec2202a036c22d00cb14040414019830a00640048065014e00a403680950b720212036c185029e14cc039840100da473c03740738052029c0208139006e032c063887100e601dc04d40a780120614053846b09ea034a053c00900cb047c06940198052010400c8065022e047c8df80a7019e02141f980b702ca01e402a80c501fd01e60c2804d0eea01e2062c109018903fe0c280b30606034a062c75b03d203bc010860f01bd02de0148dc6814f17fc032407988b605ba032c0290032018c0b18065081a4bca032c063019e021409183f509ea00ac097801a80c701b40bd401980521d843ab86350c62019421d844907ea00640d0814d023e02340778f6b00f20584098813f2569006603286310c6a0c943ab874d014e006472d838700c5029e3188635064a059403d8065089200a48f9818a80f7038c0a080ee80cb019403580a680cb18c431a83250eae1d34020804d005201ec06280b70aae1b8c032845b03021482062c41500da04e203dc7570e9a00a408d80ff0dc6474c03d80b6814f18d431883250082029c03d80c3024e455c069811f09a216dc0be81370189060e696834680a318d4318832503d21b8c22f915702dd00c60288030809722a4025416b915205aa008c1830021068e02881ac8103020400840639152018a097c8a9025d06864548288833f014410c419d83da0042096c8a902590226044801080ff01fc0084111822200420ccc05104f5044e0288112832701443bd40a580a202920c8c8a91a25059e0288166831707c4008418980a210b20c0c8a9050505fe028903682fb01440ee4175a10600420b8d36d00210576028914e82af01440ff4155915220b20a8c8a9040d053645490e28297498c0084149859a00420a2d2b9002104de0289252823b22a4323411980a2454208ac8a90dd504060808010821f12d4008410d80a23462085c10d002104260288688820f014435e410580a21a32043c087002103ce082801081d301441be40e180a23402068c05115dd02a602883c881330144607409180a22bfa02fc0511601016e02882be807f01440ab402d8376014402d815700a20044049802d0052010402f803f010e034468c8c4f073603843cc403f80220474074803f0211017e0288281012600b4014804100be04548b280d11a31017e0288011013a05d40a488cd06b6047202dc093005a0004048811c805b00b40008118805b06ec028801101262db40ab804116d60e6c3b680a9005203cc2a490eb005a0a54233846d0e42016c087810701b2017c041856b098e122202dc01100a2024c5b6815700822dac1cd802d0e4203cc2a480a921d611b414a877f079200a441a810f020e036402f80830f9a131c0ba8365066100b6028815701e615240208b6b22ca2c74875864d27121bdc1d7877f0792024c01681371dc6100c02d8011115201441d7810d021602ac06c80b5013240dc264413780a2055c0208b6b01e6043c00880290a9243ac326810d015611ca087c05100b7016c08c40a980a20ef4054409d830a0272068c10f0b8d00b6068802c813322a400183af016a04d409b81c7030a067c014809902ca4b0c75c919b051102660018181030a067c014809910161d8402c40999152014400183af016a04d409b81c7047e061404c80670992010c1df82a301061b249c0822c828306140a0413d80a200449b68b01259a2c0a05cc1ef0c5502760cf8002806b013c04e40158e9a1ad2008c04100a2194405c8015259a2a0c180801100a2194405c8015259a27d2008c093028a00140a58a0b00220bcc2da80828023014401480b9002a00d409e8051017243ec10283fd00ba00420a5ca99028b014405c8015259a19420a0cf6f000500b6016802920990196246806500dd039607183228173024c05c40c5818a155c04f801a817301440a581450282194407280290172043c07981cf0082282a05cc0b913f5052e0a2814101ca052c0dd85b50cca4b240798a0b0c9a09420a5c145042105060a080050de5050654281411472014432881cf0295050654281bb0cca2a642a585c081cb0504542814d141a2df4072414d800a0c044fb414b80822a620a0c141028b001400089e500020c0450c4141817200044fc413387e6049a098c3ab241504ae454838b039504a62e280c280fb014403e4081810207c2091c069121900ee226803a802701a4009412180a2162a08ec0511789046e003858c82330144587410980a22f0a07cc051154d027e0c4809e81df0144161405d809a0172074c05111ed038e02882c08167) (ReplayFast.packedGroup 5 0xe00781bb003200a401680410126004c3a887610006008c0418b7d004217f4015806c8043008c041802700b2043c045400380521d84006800307ee0082001c0290ec2003402092330006043c6e380831b362df4012400380521d84919808502861d6c0068041005e000c2068d9a800700a43b09233010a00340498031075e000c8a580b5035203040409189080605fc8a940318286024c0208105006600c4805403382261c4c0b3402f86a205cc0858e69024a02ac05f80b5075e099c12f81051d2a3a641738156802700a40078019005a004c0ce808907fa01147484013837600640078013005e18d42248035080500be00c800f005a06ec0098093005201040198195032e497c02780b308061c5c2d485a50b4e178c01b802f01c500de41a90070346037c087869302be02ec3c681670a0633c2017c029005e1d1404e80ee806720d40268093030a00a405787ad008a200c3ea8f970b5216942d380b3061200bc3a285e5016a038c00191590ef244fc025812a805f010c33982a5020d004e04980290026018c06b80210bce02cc01784a702c217fc6e3402f816600a4031873b02c617fc01492b501de027407140219006100c6e384d2802700a421d844900264ad4077805d0319004e01484490876013c0c6400f83760064014802d001e004c010803b019e01c40db91d700ba03bc3d6402b821e01d2010c013001e00a43ad8023010600ec0678071036e475c02e80ef02d9004e0078029019e0084009806a804b2cc40588b4e801f008404986350c620c940128029008204e43a68761001e01b45869233226621b403d80bf00ba3fa408284730405003e2ff8029021e003c03d808b25860192012c0210126013422180410056043c07e802501062df403a402b80521d84221804d101600963ab844301fa0594235811f00a100860ce801f805202240514019837600a401680250032007c06781290075007e00c8029006e007c2fe80ef0091007e09d808480330064037802100660154208847f030a0134017801f087a00a46e3840f0056034c2689225022a02ca017c47f090e0fcc1fa843d005201040c2804d007a00bc0c880b30c0e0544015867102ee03bc0394055805201bc067807123a2030a019c033003200a43a8802100de0104018836700aa05f403380770192121c0db4077a00e013405a8ec90cbe03cc7ca80c323da075421e810280cf401c0ca91bb02923b2424e80f3020501561d780cd237e000c0338727029100ce00c802900461d6c010806f008207ec0db83f300fa02fc7df8135006605f420880ed01c60802019c4d100f20c6a010c06f00520064049803300aa)) (q (ReplayFast.packedGroup 4 0x49ec0ec800f01262ba2009c013000a035402d8029002e004c0208105000a035402d8093033e0054041856b0ec2006401f812100fe3b340cc847102e90066082805b0a2a037a00bc7ad03563bec0808ec8802b024c014801903121d440d587ac80270104082800501aa016c763900b012601fc00e811100a6066401f83a3245602e2006c00900b600a400680db200d003600680030012016c014801504ca01242ee87b1256900260018013001200a4002801b003e01840108017010a051c09c4017a3be005c07292708043008403891de8043036c0448056803f061c04b401b801a00240148187003e036c0698015015e06ac06380ad09ea08d200ac0150bfa04a200ac0c701ee023a009c0930052000c009840d003206240d580f701e200e400a801a8027020c0098021004615ac76c81710602009405e8c2c804b010461e40238082008c1808d048047154c0a58e2f017a31b461a83a905fe326c39580e317623c5404381f901b900860208171007e02f418080e08027000c0028041002604f457480011555004e0018083000a01043e68021012203a401186f701d6004c0544023a712152c0684021810615ac02080051db22b1c9668ac100022a8200cc79b03560622009c77f073e0342007c2370d3247bc3c6829301061c5c06c80690c31) (q (ReplayFast.packedGroup 3 0x140c3800101ce031c05680410016103c34986b301060024006863f178e2aac1cf8b8c801b19bc0ac40098006001c002804101f602b434980e70016020c00080930c7e00245bc800101260014555804100020e8c5e340098132017c0a2810c800f00a400180050012016c006800f0126004c00380470029001e0058007000a061c0d580a1018e02b40a9840f0232041c3fc811c802b12648e892a08027024c003804100b600a400281870136030c8f6815d014a064c1fa8325019606ac0b585fd02f24a82007c00d0082000c004805b000a03540828013024a003c76681990732063a007c04100fe0074088803f0772) (ReplayFast.packedGroup 1 0x6001c00080050012021c93a8143045d0026020800902e20c045d3400981f2004455140018006001c04983d101f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33200 : (runProg 6 (evenMask 217) (s33200,get4 s33200 0) p33200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h32 h44 h64 h72 h76 h80 h84 h96 h103 h104 h106 h124 h128 h160
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u160 := posOk (f:=f) (i:=160) ((endpointIff z 31 (by decide)).mpr h160)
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
  have u60 := (R u124 Z3052 124)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s33200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R (R Z7653 u24 24) u44 44),(R u1 Z3 1)⟩,⟨Z954,(R Z4775 u72 72),Z954,Z954⟩,⟨(R Z1762 u106 106),Z5495,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2590 49),Z6592,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z141,Z4130,Z141,Z141⟩,⟨Z1148,(R (R Z4885 u72 72) u106 106),Z1148,Z1148⟩,⟨Z1957,Z5648,Z1957,Z1957⟩,⟨Z2778,Z6839,Z2778,Z2778⟩⟩,⟨⟨Z357,Z4318,Z357,Z357⟩,⟨Z1353,Z5189,Z1353,Z1353⟩,⟨Z2239,(R Z5848 u106 106),Z2239,Z2239⟩,⟨Z2965,(R Z7120 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4602,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5339 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6252,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u128 Z3195 128),(R Z7506 u24 24),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R Z7678 u24 24),(R u65 Z29 65)⟩,⟨Z997,(R (R Z4797 u72 72) u84 84),Z997,Z997⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨(R Z2649 u60 60),Z6660,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4174,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1182,(R Z5074 u84 84),Z1182,Z1182⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5691 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2810 u39 39),Z6876,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z452 65),Z4402,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1381 u155 155),Z5225,(R Z1381 u155 155),(R Z1381 u155 155)⟩,⟨(R (R u45 Z2312 45) u173 173),Z5956,(R (R u45 Z2312 45) u173 173),(R (R u45 Z2312 45) u173 173)⟩,⟨Z3017,(R (R Z7231 u24 24) u44 44),Z3017,Z3017⟩⟩,⟨⟨Z722,(R Z4660 u106 106),Z722,Z722⟩,⟨(R u29 Z1507 29),(R Z5378 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2499 49),Z6392,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7531 u104 104),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3978 u72 72),Z7719,(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R Z4821 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z5572,Z1853,Z1853⟩,⟨(R u113 Z2708 113),(R Z6756 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,Z4219,Z281,Z281⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),Z5106,(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R Z2052 u39 39),(R Z5770 u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2841,(R Z6959 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4462,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1404,(R Z5270 u106 106),Z1404,Z1404⟩,⟨(R u45 Z2330 45),Z6006,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3043,Z7315,Z3043,Z3043⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4692,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1565 29),(R Z5411 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R Z6456 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,Z7553,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4024 u72 72) u106 106),(R Z7777 u44 44),(R u1 Z100 1)⟩,⟨Z1127,(R Z4845 u72 72),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5616,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2754,Z6812,Z2754,Z2754⟩⟩,⟨⟨Z308,(R Z4275 u84 84),Z308,Z308⟩,⟨Z1316,Z5156,Z1316,Z1316⟩,⟨Z2209,Z5803,Z2209,Z2209⟩,⟨(R u128 Z2881 128),Z7084,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4556,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1427 12),Z5301,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2381 u106 106),Z6084,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7380 u44 44),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z907,Z4731,Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5449,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z6516,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3519,(R Z7612 u44 44),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3769,(R (R Z7661 u24 24) u104 104),(R u1 Z11 1)⟩,⟨Z962,(R Z4780 u72 72),Z962,Z962⟩,⟨(R Z1788 u39 39),Z5501,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z6604 u44 44) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z159 12),Z4139,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1165,(R Z4890 u72 72),Z1165,Z1165⟩,⟨(R Z1971 u104 104),Z5666,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2782,Z6843,Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u136 136),Z4346,(R (R (R Z377 u16 16) u24 24) u136 136),(R (R (R Z377 u16 16) u24 24) u136 136)⟩,⟨Z1357,(R Z5199 u84 84),Z1357,Z1357⟩,⟨(R u124 Z2274 124),Z5855,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2976 124),Z7174,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4607,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5346 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2459 u16 16) u64 64) u176 176),Z6272,(R (R (R Z2459 u16 16) u64 64) u176 176),(R (R (R Z2459 u16 16) u64 64) u176 176)⟩,⟨Z3228,Z7512,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z35,Z3843,(R Z7690 u44 44),Z35⟩,⟨Z1004,(R Z4801 u72 72),Z1004,Z1004⟩,⟨Z1824,Z5547,Z1824,Z1824⟩,⟨(R Z2653 u60 60),Z6680,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z244,Z4184,Z244,Z244⟩,⟨Z1190,(R Z5086 u84 84),Z1190,Z1190⟩,⟨(R u103 Z2029 103),Z5696,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2820,Z6903,Z2820,Z2820⟩⟩,⟨⟨Z465,Z4414,Z465,Z465⟩,⟨(R Z1385 u155 155),Z5230,(R Z1385 u155 155),(R Z1385 u155 155)⟩,⟨(R u109 Z2316 109),Z5974,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),(R Z7250 u44 44),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z748 u16 16) u143 143),(R Z4670 u106 106),(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,⟨(R u93 Z1531 93),(R Z5384 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6412,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z7535,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3986 u72 72) u84 84),(R Z7734 u44 44),(R u65 Z67 65)⟩,⟨Z1091,(R Z4829 u72 72),Z1091,Z1091⟩,⟨Z1860,Z5577,Z1860,Z1860⟩,⟨(R u113 Z2720 113),(R Z6772 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z291,Z4230,Z291,Z291⟩,⟨(R u29 Z1266 29),Z5117,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2090 45),Z5779,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R (R Z2862 u24 24) u64 64) u184 184),(R (R Z6975 u24 24) u44 44),(R (R (R Z2862 u24 24) u64 64) u184 184),(R (R (R Z2862 u24 24) u64 64) u184 184)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4486 u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1409,(R Z5278 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2334 45),Z6020,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3081 124),(R Z7332 u24 24),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4701,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z5422,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),(R (R Z6466 u24 24) u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,(R (R Z7570 u24 24) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u72 72),(R (R Z7798 u44 44) u104 104),(R u1 Z104 1)⟩,⟨Z1133,(R Z4863 u72 72),Z1133,Z1133⟩,⟨Z1930,Z5621,Z1930,Z1930⟩,⟨Z2763,(R (R Z6821 u24 24) u104 104),Z2763,Z2763⟩⟩,⟨⟨(R Z323 u39 39),(R Z4280 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1330 u154 154),Z5164,(R Z1330 u154 154),(R Z1330 u154 154)⟩,⟨Z2220,Z5809,Z2220,Z2220⟩,⟨(R u49 Z2908 49),(R Z7088 u44 44),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z563 u76 76),Z4570,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1470 29),Z5306,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2386 45),Z6132,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3105,Z7490,Z3105,Z3105⟩⟩,⟨⟨Z928,(R Z4754 u72 72),Z928,Z928⟩,⟨Z1723,Z5468,Z1723,Z1723⟩,⟨(R u113 Z2557 113),(R Z6541 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,(R (R Z7635 u24 24) u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R (R Z7665 u24 24) u104 104),(R u65 Z21 65)⟩,⟨(R Z983 u84 84),(R (R Z4785 u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1798 103),Z5508,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),(R Z6620 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4154,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1171 u24 24) u151 151),(R Z4896 u72 72),(R (R Z1171 u24 24) u151 151),(R (R Z1171 u24 24) u151 151)⟩,⟨Z1975,Z5671,Z1975,Z1975⟩,⟨Z2786,(R (R Z6856 u44 44) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z408 1),Z4364,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R Z5206 u84 84),Z1368,Z1368⟩,⟨(R u45 Z2297 45),Z5862,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2987 124),Z7205,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u142 142),Z4619,(R (R Z694 u16 16) u142 142),(R (R Z694 u16 16) u142 142)⟩,⟨(R u93 Z1498 93),(R Z5354 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6356 u24 24),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R (R Z3235 u64 64) u191 191),Z7516,(R (R Z3235 u64 64) u191 191),(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3852,(R (R Z7705 u44 44) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z1014 u24 24) u148 148),(R Z4807 u72 72),(R (R Z1014 u24 24) u148 148),(R (R Z1014 u24 24) u148 148)⟩,⟨Z1831,Z5554,Z1831,Z1831⟩,⟨(R u124 Z2662 124),Z6684,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z259,(R Z4190 u84 84),Z259,Z259⟩,⟨Z1197,Z5093,Z1197,Z1197⟩,⟨Z2044,Z5703,Z2044,Z2044⟩,⟨Z2828,Z6948,Z2828,Z2828⟩⟩,⟨⟨Z476,Z4434,Z476,Z476⟩,⟨Z1391,Z5238,Z1391,Z1391⟩,⟨(R u109 Z2321 109),(R Z5981 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3030 124),Z7278,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4676,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1535 93),(R Z5389 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,(R Z7541 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u72 72),(R Z7743 u104 104),(R u65 Z71 65)⟩,⟨(R (R Z1116 u24 24) u150 150),(R Z4834 u72 72),(R (R Z1116 u24 24) u150 150),(R (R Z1116 u24 24) u150 150)⟩,⟨(R Z1867 u104 104),Z5586,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2742,Z6795,Z2742,Z2742⟩⟩,⟨⟨(R Z295 u72 72),Z4238,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),Z5128,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2133 u106 106),Z5785,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2867,(R Z6985 u44 44),Z2867,Z2867⟩⟩,⟨⟨Z531,Z4496,Z531,Z531⟩,⟨Z1413,Z5284,Z1413,Z1413⟩,⟨(R u45 Z2338 45),(R Z6056 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7345 u104 104),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4706,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5427,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),(R Z6480 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3390,(R Z7575 u24 24),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4036 u72 72),(R Z7818 u44 44),(R u65 Z118 65)⟩,⟨Z1138,(R (R Z4869 u72 72) u106 106),Z1138,Z1138⟩,⟨Z1938,(R Z5634 u106 106),Z1938,Z1938⟩,⟨Z2770,(R Z6826 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z341 103),(R Z4294 u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1341,(R Z5177 u106 106),Z1341,Z1341⟩,⟨Z2225,Z5816,Z2225,Z2225⟩,⟨(R u113 Z2934 113),Z7093,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4583,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1480 29),(R Z5318 u84 84),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2409 109),Z6192,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7494 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4763 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,Z5476,Z1736,Z1736⟩,⟨(R u49 Z2576 49),Z6556,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3639,(R Z7639 u24 24),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R (R Z7670 u24 24) u44 44),(R u65 Z25 65)⟩,⟨Z988,(R (R (R Z4792 u72 72) u84 84) u106 106),Z988,Z988⟩,⟨(R u103 Z1809 103),Z5517,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,(R Z6636 u44 44),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4165,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1178,(R Z4903 u72 72),Z1178,Z1178⟩,⟨(R u103 Z2019 103),Z5676,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2796,(R Z6860 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),Z4386,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,(R Z5215 u106 106),Z1375,Z1375⟩,⟨(R u45 Z2302 45),Z5871,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3011,Z7210,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z710 80),(R Z4655 u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z5373 u84 84),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u49 Z2490 49),(R Z6376 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3245 128),(R Z7524 u44 44),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3857,(R Z7712 u44 44),(R u1 Z43 1)⟩,⟨(R u29 Z1050 29),(R Z4812 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1846,(R Z5567 u106 106),Z1846,Z1846⟩,⟨(R Z2677 u84 84),(R Z6736 u24 24),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z267,Z4206,Z267,Z267⟩,⟨Z1231,Z5098,Z1231,Z1231⟩,⟨Z2048,Z5757,Z2048,Z2048⟩,⟨(R u103 Z2832 103),(R Z6952 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4450,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1400,Z5249,Z1400,Z1400⟩,⟨(R u109 Z2325 109),Z5996,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3034 124),Z7311,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4686,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u32 (R u29 Z1555 29) 32),(R Z5403 u84 84),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u113 Z2516 113),Z6444,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3327,(R Z7546 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4015 u72 72),(R (R Z7769 u44 44) u104 104),(R u1 Z90 1)⟩,⟨(R (R Z1121 u24 24) u150 150),(R Z4840 u72 72),(R (R Z1121 u24 24) u150 150),(R (R Z1121 u24 24) u150 150)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5608,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2749,(R Z6806 u24 24),Z2749,Z2749⟩⟩,⟨⟨Z300,Z4250,Z300,Z300⟩,⟨(R u93 Z1299 93),Z5151,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2158 u44 44) u170 170),(R Z5798 u106 106),(R (R Z2158 u44 44) u170 170),(R (R Z2158 u44 44) u170 170)⟩,⟨Z2873,Z7029,Z2873,Z2873⟩⟩,⟨⟨Z555,Z4506,Z555,Z555⟩,⟨(R u32 (R u12 Z1419 12) 32),(R Z5296 u106 106),(R u32 (R u12 Z1419 12) 32),(R u32 (R u12 Z1419 12) 32)⟩,⟨(R u109 Z2359 109),(R Z6072 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7371 u104 104),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z883,Z4718,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5439,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6500,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3498,Z7582,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4047 u72 72),Z7835,(R u65 Z128 65)⟩,⟨Z1144,(R Z4874 u72 72),Z1144,Z1144⟩,⟨(R Z1945 u166 166),Z5642,(R Z1945 u166 166),(R Z1945 u166 166)⟩,⟨Z2774,(R Z6831 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u103 Z345 103),(R Z4298 u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1345,Z5182,Z1345,Z1345⟩,⟨Z2235,(R Z5842 u106 106),Z2235,Z2235⟩,⟨Z2952,(R (R Z7110 u24 24) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u44 44) u140 140),(R Z4595 u106 106),(R (R (R (R u12 Z590 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z590 12) u16 16) u44 44) u140 140)⟩,⟨(R u93 Z1486 93),(R Z5326 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6212,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3180 u64 64) u190 190),(R Z7502 u24 24),(R (R Z3180 u64 64) u190 190),(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨Z941,(R (R Z4768 u72 72) u84 84),Z941,Z941⟩,⟨Z1757,(R Z5490 u106 106),Z1757,Z1757⟩,⟨(R u49 Z2586 49),(R Z6576 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3649,(R (R Z7644 u24 24) u104 104),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R Z7654 u24 24),(R u1 Z4 1)⟩,⟨Z958,(R (R Z4777 u72 72) u106 106),Z958,Z958⟩,⟨(R Z1763 u106 106),Z5497,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z146 12),Z4131,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1160,(R (R Z4887 u72 72) u106 106),Z1160,Z1160⟩,⟨Z1967,Z5649,Z1967,Z1967⟩,⟨Z2779,(R Z6840 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z360,Z4322,Z360,Z360⟩,⟨Z1354,Z5192,Z1354,Z1354⟩,⟨Z2240,(R Z5849 u106 106),Z2240,Z2240⟩,⟨(R Z2968 u60 60),(R Z7121 u44 44),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4603,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5340 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),Z6256,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3202,(R Z7508 u24 24),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,(R Z7680 u24 24),(R u65 Z30 65)⟩,⟨Z998,(R (R Z4798 u72 72) u84 84),Z998,Z998⟩,⟨Z1819,Z5542,Z1819,Z1819⟩,⟨(R Z2650 u60 60),Z6664,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4175,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1183,(R Z5079 u84 84),Z1183,Z1183⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5692 u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2816 103),Z6887,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z455,Z4403,Z455,Z455⟩,⟨(R Z1382 u155 155),Z5226,(R Z1382 u155 155),(R Z1382 u155 155)⟩,⟨(R u109 Z2313 109),Z5960,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,(R Z7232 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z724,(R Z4666 u106 106),Z724,Z724⟩,⟨(R u29 Z1508 29),(R Z5380 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),Z6396,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7532 u44 44),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3979 u72 72),Z7723,(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R Z4822 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z5573,Z1854,Z1854⟩,⟨(R u113 Z2713 113),(R Z6757 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z282,Z4220,Z282,Z282⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z5109,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R Z2053 u39 39),(R Z5772 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2843,Z6961,Z2843,Z2843⟩⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨Z1406,Z5272,Z1406,Z1406⟩,⟨(R u45 Z2331 45),Z6008,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3044,(R Z7320 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z4694,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1566 29),(R Z5413 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,(R Z6460 u24 24),Z2522,Z2522⟩,⟨Z3359,Z7554,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4025 u72 72),(R Z7779 u44 44),(R u1 Z101 1)⟩,⟨Z1128,(R Z4847 u72 72),Z1128,Z1128⟩,⟨(R u109 Z1917 109),(R Z5618 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2755,(R Z6818 u24 24),Z2755,Z2755⟩⟩,⟨⟨Z314,(R Z4276 u84 84),Z314,Z314⟩,⟨Z1321,Z5159,Z1321,Z1321⟩,⟨(R (R Z2211 u44 44) u171 171),Z5805,(R (R Z2211 u44 44) u171 171),(R (R Z2211 u44 44) u171 171)⟩,⟨(R u128 Z2884 128),Z7085,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4563 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u32 (R u12 Z1430 12) 32),Z5302,(R u32 (R u12 Z1430 12) 32),(R u32 (R u12 Z1430 12) 32)⟩,⟨Z2382,Z6092,Z2382,Z2382⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7383,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z908,Z4732,Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5450,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z6524,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3524,Z7625,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R (R Z7662 u24 24) u104 104),(R u1 Z18 1)⟩,⟨Z979,(R Z4782 u72 72),Z979,Z979⟩,⟨Z1789,Z5502,Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R Z6608 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z160,Z4149,Z160,Z160⟩,⟨Z1167,(R Z4892 u72 72),Z1167,Z1167⟩,⟨(R Z1972 u104 104),Z5667,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2783,(R Z6848 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u136 136),Z4350,(R (R (R Z378 u16 16) u24 24) u136 136),(R (R (R Z378 u16 16) u24 24) u136 136)⟩,⟨Z1358,(R (R Z5201 u84 84) u106 106),Z1358,Z1358⟩,⟨(R u124 Z2276 124),Z5856,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z2979,(R Z7180 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4608,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5347 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z6276,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176)⟩,⟨Z3229,Z7513,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,Z7691,(R u1 Z36 1)⟩,⟨Z1005,(R Z4803 u72 72),Z1005,Z1005⟩,⟨Z1825,Z5549,Z1825,Z1825⟩,⟨(R Z2654 u60 60),Z6681,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z247,Z4186,Z247,Z247⟩,⟨Z1193,(R Z5087 u84 84),Z1193,Z1193⟩,⟨Z2041,Z5698,Z2041,Z2041⟩,⟨(R u103 Z2821 103),Z6918,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z471 12),Z4416,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1388,Z5234,Z1388,Z1388⟩,⟨(R u109 Z2318 109),Z5976,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3026 124),(R (R Z7265 u44 44) u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4671 u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1532 93),(R Z5385 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7537,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u72 72),Z7735,(R u65 Z68 65)⟩,⟨Z1095,(R (R Z4831 u72 72) u106 106),Z1095,Z1095⟩,⟨Z1864,Z5579,Z1864,Z1864⟩,⟨Z2731,Z6774,Z2731,Z2731⟩⟩,⟨⟨Z292,Z4234,Z292,Z292⟩,⟨(R u29 Z1267 29),Z5121,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z5781,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2864 u24 24) u64 64) u184 184),(R Z6976 u24 24),(R (R (R Z2864 u24 24) u64 64) u184 184),(R (R (R Z2864 u24 24) u64 64) u184 184)⟩⟩,⟨⟨(R u12 Z519 12),Z4493,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1410,Z5279,Z1410,Z1410⟩,⟨(R u45 Z2335 45),Z6024,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3082 124),(R (R Z7335 u24 24) u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4702,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5424 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R (R Z6468 u24 24) u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3382,(R (R Z7571 u24 24) u44 44),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4031 u72 72),(R (R Z7799 u44 44) u104 104),(R u65 Z115 65)⟩,⟨Z1134,(R Z4864 u72 72),Z1134,Z1134⟩,⟨Z1931,Z5623,Z1931,Z1931⟩,⟨Z2764,(R (R Z6822 u24 24) u44 44),Z2764,Z2764⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4286 u84 84) u106 106),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1335,(R Z5172 u106 106),Z1335,Z1335⟩,⟨Z2222,Z5810,Z2222,Z2222⟩,⟨(R u113 Z2927 113),Z7089,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4571,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1473 29),Z5308,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),(R Z6140 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7491,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z929,(R Z4758 u72 72),Z929,Z929⟩,⟨Z1732,Z5472,Z1732,Z1732⟩,⟨(R u113 Z2558 113),(R Z6544 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3632,(R (R Z7636 u24 24) u44 44),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R (R Z7667 u24 24) u44 44),(R u65 Z22 65)⟩,⟨(R Z984 u84 84),(R (R Z4786 u72 72) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1799,Z5511,Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R Z6624 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4155,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1172 u24 24) u151 151),(R Z4897 u72 72),(R (R Z1172 u24 24) u151 151),(R (R Z1172 u24 24) u151 151)⟩,⟨(R Z1976 u104 104),(R Z5673 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2787,(R Z6857 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z420 1),Z4366,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1369,(R Z5207 u84 84),Z1369,Z1369⟩,⟨(R u45 Z2298 45),Z5864,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,(R Z7207 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R Z695 u16 16) u142 142),Z4620,(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,⟨(R u93 Z1499 93),(R Z5358 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2474 80),Z6360,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 Z3242 128),Z7517,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7706 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z1015 u24 24) u148 148),(R Z4808 u72 72),(R (R Z1015 u24 24) u148 148),(R (R Z1015 u24 24) u148 148)⟩,⟨Z1834,Z5555,Z1834,Z1834⟩,⟨(R u124 Z2665 124),Z6692,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z261,Z4194,Z261,Z261⟩,⟨Z1198,(R Z5095 u106 106),Z1198,Z1198⟩,⟨Z2045,Z5704,Z2045,Z2045⟩,⟨(R u103 Z2829 103),Z6949,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z478,(R Z4441 u106 106),Z478,Z478⟩,⟨Z1393,(R Z5240 u106 106),Z1393,Z1393⟩,⟨(R u109 Z2322 109),(R Z5984 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3031 124),Z7285,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4677,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1536 93),(R (R Z5398 u84 84) u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),Z6428,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,(R Z7542 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,(R Z4002 u72 72),(R Z7748 u44 44),Z87⟩,⟨(R (R Z1117 u24 24) u150 150),(R Z4836 u72 72),(R (R Z1117 u24 24) u150 150),(R (R Z1117 u24 24) u150 150)⟩,⟨Z1868,Z5593,Z1868,Z1868⟩,⟨Z2743,(R Z6798 u104 104),Z2743,Z2743⟩⟩,⟨⟨(R Z296 u72 72),Z4239,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),Z5134,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2144,Z5788,Z2144,Z2144⟩,⟨(R u128 Z2868 128),(R Z6994 u44 44),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z550,Z4497,Z550,Z550⟩,⟨(R u32 Z1414 32),(R Z5292 u106 106),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u45 Z2339 45),Z6057,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3086 124),(R Z7346 u44 44),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4707,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),(R Z6484 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3489,(R Z7576 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4042 u72 72),(R Z7821 u44 44),(R u65 Z125 65)⟩,⟨Z1140,(R Z4870 u72 72),Z1140,Z1140⟩,⟨Z1940,(R Z5636 u106 106),Z1940,Z1940⟩,⟨Z2771,(R Z6827 u24 24),Z2771,Z2771⟩⟩,⟨⟨(R u103 Z342 103),(R Z4295 u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1342,Z5178,Z1342,Z1342⟩,⟨Z2229,(R Z5838 u106 106),Z2229,Z2229⟩,⟨(R u113 Z2939 113),(R Z7095 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u140 140),Z4587,(R (R (R u12 Z586 12) u16 16) u140 140),(R (R (R u12 Z586 12) u16 16) u140 140)⟩,⟨(R (R u29 Z1483 29) u157 157),(R Z5322 u84 84),(R (R u29 Z1483 29) u157 157),(R (R u29 Z1483 29) u157 157)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6196,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7495,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4764 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1750,Z5479,Z1750,Z1750⟩,⟨(R u49 Z2577 49),Z6560,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3642,(R Z7640 u24 24),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R (R Z7671 u24 24) u44 44),(R u65 Z26 65)⟩,⟨Z991,(R (R Z4793 u72 72) u84 84),Z991,Z991⟩,⟨(R u103 Z1810 103),Z5520,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2635,(R Z6644 u44 44),Z2635,Z2635⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4167,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1179,Z5058,Z1179,Z1179⟩,⟨(R u103 Z2021 103),Z5679,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2802,(R Z6863 u44 44),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z441 65),Z4388,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z5216,Z1376,Z1376⟩,⟨(R u45 Z2304 45),Z5874,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3012,(R Z7220 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z711 80),(R Z4656 u106 106),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R (R Z5375 u84 84) u106 106),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u49 Z2491 49),Z6378,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3246 128),Z7525,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R Z7714 u44 44),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),(R Z4817 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,(R Z5568 u106 106),Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6737,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z268,Z4215,Z268,Z268⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z5100,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2049,Z5759,Z2049,Z2049⟩,⟨(R u103 Z2833 103),Z6953,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4451,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1401,Z5253,Z1401,Z1401⟩,⟨(R u109 Z2326 109),(R Z6000 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3035 124),(R Z7312 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4687,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u32 (R u29 Z1556 29) 32),(R Z5406 u84 84),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u113 Z2517 113),(R Z6449 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,(R Z7547 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4016 u72 72),(R Z7770 u104 104),(R u1 Z91 1)⟩,⟨Z1122,(R (R Z4842 u72 72) u106 106),Z1122,Z1122⟩,⟨(R u109 Z1905 109),Z5612,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,Z6807,Z2750,Z2750⟩⟩,⟨⟨Z302,Z4251,Z302,Z302⟩,⟨Z1304,Z5152,Z1304,Z1304⟩,⟨(R (R Z2160 u44 44) u170 170),(R Z5800 u106 106),(R (R Z2160 u44 44) u170 170),(R (R Z2160 u44 44) u170 170)⟩,⟨(R u128 Z2875 128),Z7054,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z556,Z4510,Z556,Z556⟩,⟨(R u12 Z1421 12),(R Z5297 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2363 109),(R Z6074 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7372 u104 104),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z894,Z4719,Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5441,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6504 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,Z7600,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4048 u72 72),Z7844,(R u65 Z129 65)⟩,⟨Z1145,(R Z4875 u72 72),Z1145,Z1145⟩,⟨(R Z1947 u166 166),Z5643,(R Z1947 u166 166),(R Z1947 u166 166)⟩,⟨Z2775,(R Z6832 u44 44),Z2775,Z2775⟩⟩,⟨⟨(R u103 Z346 103),(R Z4300 u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1347,Z5183,Z1347,Z1347⟩,⟨Z2236,(R Z5843 u106 106),Z2236,Z2236⟩,⟨Z2953,(R (R Z7111 u24 24) u44 44),Z2953,Z2953⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u44 44) u140 140),(R Z4596 u106 106),(R (R (R (R u12 Z591 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z591 12) u16 16) u44 44) u140 140)⟩,⟨(R u93 Z1487 93),(R Z5330 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z6216,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3181 u64 64) u190 190),(R Z7503 u24 24),(R (R Z3181 u64 64) u190 190),(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨Z943,(R Z4769 u72 72),Z943,Z943⟩,⟨(R Z1759 u106 106),(R Z5492 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2587 49),Z6580,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3651,(R (R Z7645 u24 24) u44 44),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R Z7655 u24 24),(R u1 Z5 1)⟩,⟨Z959,(R Z4778 u72 72),Z959,Z959⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R (R Z6601 u44 44) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z152 12),Z4132,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1161,(R (R Z4888 u72 72) u106 106),Z1161,Z1161⟩,⟨Z1968,Z5663,Z1968,Z1968⟩,⟨Z2780,(R Z6841 u44 44),Z2780,Z2780⟩⟩,⟨⟨Z366,Z4329,Z366,Z366⟩,⟨Z1355,(R Z5196 u84 84),Z1355,Z1355⟩,⟨Z2241,(R Z5852 u106 106),Z2241,Z2241⟩,⟨(R Z2970 u60 60),(R (R Z7145 u44 44) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4604,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5342 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R Z6264 u104 104),Z2435,Z2435⟩,⟨Z3209,(R Z7509 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7688,(R u65 Z31 65)⟩,⟨Z999,(R Z4799 u72 72),Z999,Z999⟩,⟨Z1821,(R Z5544 u106 106),Z1821,Z1821⟩,⟨Z2651,Z6668,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z232 65),Z4182,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1184,(R Z5082 u84 84),Z1184,Z1184⟩,⟨(R (R u103 Z2027 103) u104 104),Z5693,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2817,(R Z6889 u24 24),Z2817,Z2817⟩⟩,⟨⟨Z459,Z4404,Z459,Z459⟩,⟨(R Z1383 u155 155),(R Z5228 u106 106),(R Z1383 u155 155),(R Z1383 u155 155)⟩,⟨(R u109 Z2314 109),Z5964,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3020 u60 60),(R Z7240 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z745 u16 16) u143 143),(R Z4667 u106 106),(R (R Z745 u16 16) u143 143),(R (R Z745 u16 16) u143 143)⟩,⟨(R u29 Z1509 29),(R Z5381 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R Z6404 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7533,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3982 u72 72),Z7725,(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),(R Z4824 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z5575,Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R Z6767 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,(R Z4226 u106 106),Z283,Z283⟩,⟨Z1254,Z5111,Z1254,Z1254⟩,⟨Z2083,(R Z5773 u106 106),Z2083,Z2083⟩,⟨Z2846,(R Z6971 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z513 12),Z4467,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1407,Z5273,Z1407,Z1407⟩,⟨(R u45 Z2332 45),Z6012,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3051,Z7326,Z3051,Z3051⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4695,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1567 29),(R Z5414 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),(R (R Z6464 u24 24) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,Z7559,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4026 u72 72),Z7789,(R u1 Z102 1)⟩,⟨Z1131,(R Z4859 u72 72),Z1131,Z1131⟩,⟨Z1924,Z5619,Z1924,Z1924⟩,⟨Z2757,(R Z6819 u24 24),Z2757,Z2757⟩⟩,⟨⟨Z317,(R Z4277 u84 84),Z317,Z317⟩,⟨Z1322,Z5161,Z1322,Z1322⟩,⟨Z2217,Z5806,Z2217,Z2217⟩,⟨(R Z2889 u104 104),Z7086,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4564 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u124 Z1443 124),Z5303,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2383 45),Z6096,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3098 124),Z7390,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z926,(R (R Z4752 u72 72) u84 84),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z6536,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3555,(R Z7633 u24 24),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R (R Z7663 u24 24) u104 104),(R u65 Z19 65)⟩,⟨Z980,(R Z4783 u72 72),Z980,Z980⟩,⟨(R u103 Z1796 103),Z5504,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R Z6612 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z161 12),Z4151,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1169 u24 24) u151 151),(R Z4893 u72 72),(R (R Z1169 u24 24) u151 151),(R (R Z1169 u24 24) u151 151)⟩,⟨(R Z1973 u104 104),Z5668,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2784,(R Z6849 u44 44),Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u136 136),Z4352,(R (R (R Z379 u16 16) u24 24) u136 136),(R (R (R Z379 u16 16) u24 24) u136 136)⟩,⟨Z1359,(R Z5203 u84 84),Z1359,Z1359⟩,⟨(R u124 Z2285 124),Z5858,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z2983 124),(R Z7181 u44 44),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z671,Z4614,Z671,Z671⟩,⟨(R u93 Z1496 93),(R Z5351 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z6350,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176)⟩,⟨(R (R Z3233 u64 64) u191 191),(R Z7514 u104 104),(R (R Z3233 u64 64) u191 191),(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R Z7698 u44 44),(R u1 Z37 1)⟩,⟨Z1009,(R Z4804 u72 72),Z1009,Z1009⟩,⟨Z1828,(R Z5552 u106 106),Z1828,Z1828⟩,⟨(R u124 Z2659 124),Z6682,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z250,Z4187,Z250,Z250⟩,⟨Z1195,Z5088,Z1195,Z1195⟩,⟨Z2042,Z5700,Z2042,Z2042⟩,⟨(R u103 Z2823 103),Z6946,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z472 12),Z4418,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1389,Z5235,Z1389,Z1389⟩,⟨(R u109 Z2319 109),Z5978,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3028 124),(R Z7267 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4674,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),(R Z5386 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),(R Z6420 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,(R (R Z7539 u44 44) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3991 u72 72),(R (R Z7741 u44 44) u104 104),(R u65 Z69 65)⟩,⟨Z1102,(R Z4832 u72 72),Z1102,Z1102⟩,⟨(R Z1865 u104 104),Z5580,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2734,Z6793,Z2734,Z2734⟩⟩,⟨⟨Z293,Z4235,Z293,Z293⟩,⟨Z1278,Z5122,Z1278,Z1278⟩,⟨(R u109 Z2122 109),Z5782,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2865 u24 24) u64 64) u184 184),(R Z6977 u24 24),(R (R (R Z2865 u24 24) u64 64) u184 184),(R (R (R Z2865 u24 24) u64 64) u184 184)⟩⟩,⟨⟨(R u12 Z522 12),Z4494,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1411,Z5281,Z1411,Z1411⟩,⟨(R u45 Z2336 45),Z6036,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7336 u24 24) u44 44),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4703,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5425,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),(R Z6472 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3384,(R Z7572 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4032 u72 72),(R (R Z7801 u44 44) u104 104),(R u65 Z116 65)⟩,⟨Z1135,(R Z4866 u72 72),Z1135,Z1135⟩,⟨Z1936,Z5624,Z1936,Z1936⟩,⟨Z2768,(R Z6823 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4288 u84 84) u106 106),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1336,(R Z5173 u106 106),Z1336,Z1336⟩,⟨Z2223,Z5812,Z2223,Z2223⟩,⟨(R u113 Z2928 113),Z7090,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4575,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1474 29),Z5309,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),Z6148,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7492,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4759 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1733,(R Z5474 u106 106),Z1733,Z1733⟩,⟨Z2574,Z6548,Z2574,Z2574⟩,⟨Z3633,(R Z7637 u24 24),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R (R Z7668 u24 24) u44 44),(R u65 Z23 65)⟩,⟨(R Z985 u84 84),(R (R Z4789 u72 72) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,(R Z5514 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R Z6630 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4162 u106 106),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1173 u24 24) u151 151),(R Z4899 u72 72),(R (R Z1173 u24 24) u151 151),(R (R Z1173 u24 24) u151 151)⟩,⟨(R u103 Z2015 103),Z5674,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2789,(R Z6858 u104 104),Z2789,Z2789⟩⟩,⟨⟨(R Z429 u137 137),Z4367,(R Z429 u137 137),(R Z429 u137 137)⟩,⟨Z1370,Z5212,Z1370,Z1370⟩,⟨(R u45 Z2299 45),Z5865,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2997 u106 106),(R Z7208 u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4651 u106 106),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z5359 u84 84),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6370 u104 104),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3243 128),Z7522,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3855,(R Z7707 u104 104),(R u1 Z41 1)⟩,⟨Z1042,(R Z4809 u72 72),Z1042,Z1042⟩,⟨Z1837,Z5558,Z1837,Z1837⟩,⟨(R u124 Z2668 124),(R Z6719 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z262,Z4195,Z262,Z262⟩,⟨Z1199,Z5096,Z1199,Z1199⟩,⟨Z2046,(R Z5754 u106 106),Z2046,Z2046⟩,⟨(R u103 Z2830 103),Z6950,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z491,(R Z4442 u106 106),Z491,Z491⟩,⟨Z1394,Z5243,Z1394,Z1394⟩,⟨(R u109 Z2323 109),Z5988,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3032 124),(R Z7308 u24 24),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 Z760 80),Z4679,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1552 u96 96),(R (R Z5399 u84 84) u106 106),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2514 113),Z6432,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,(R Z7543 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,(R Z4012 u72 72),(R Z7749 u44 44),Z88⟩,⟨(R (R Z1118 u24 24) u150 150),(R Z4837 u72 72),(R (R Z1118 u24 24) u150 150),(R (R Z1118 u24 24) u150 150)⟩,⟨(R Z1869 u104 104),Z5594,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2745,(R Z6799 u44 44),Z2745,Z2745⟩⟩,⟨⟨(R Z297 u72 72),Z4246,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),Z5148,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,(R Z5796 u106 106),Z2156,Z2156⟩,⟨Z2870,(R (R Z7009 u44 44) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z551,Z4498,Z551,Z551⟩,⟨(R u12 Z1416 12),(R Z5293 u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2357 109),Z6060,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3088 124),Z7351,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4708,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),(R Z5436 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),(R Z6488 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,(R Z7580 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4043 u72 72),(R Z7825 u44 44),(R u65 Z126 65)⟩,⟨Z1142,(R Z4871 u72 72),Z1142,Z1142⟩,⟨Z1941,Z5638,Z1941,Z1941⟩,⟨Z2772,Z6829,Z2772,Z2772⟩⟩,⟨⟨Z343,(R Z4296 u84 84),Z343,Z343⟩,⟨Z1343,Z5179,Z1343,Z1343⟩,⟨Z2230,(R Z5839 u106 106),Z2230,Z2230⟩,⟨Z2942,(R Z7107 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z4588,(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140)⟩,⟨(R u93 Z1484 93),(R Z5323 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),(R Z6204 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7496,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z934,(R Z4766 u72 72),Z934,Z934⟩,⟨Z1751,Z5480,Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3644,(R Z7641 u24 24),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R Z7673 u24 24),(R u65 Z27 65)⟩,⟨Z992,(R (R Z4794 u72 72) u84 84),Z992,Z992⟩,⟨Z1811,Z5527,Z1811,Z1811⟩,⟨Z2644,(R Z6648 u44 44),Z2644,Z2644⟩⟩,⟨⟨(R u1 Z195 1),Z4170,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1180,Z5063,Z1180,Z1180⟩,⟨(R u103 Z2022 103),(R Z5688 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2805,(R Z6864 u44 44),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z446 65),(R Z4394 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1378,Z5218,Z1378,Z1378⟩,⟨(R u45 Z2305 45),(R Z5922 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3015,(R Z7227 u24 24),Z3015,Z3015⟩⟩,⟨⟨(R u80 Z712 80),(R Z4658 u106 106),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1505 29),(R Z5376 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),Z6380,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3263,Z7526,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R Z7716 u44 44),(R u1 Z45 1)⟩,⟨Z1065,(R (R Z4819 u72 72) u106 106),Z1065,Z1065⟩,⟨Z1848,(R Z5570 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2693 49),(R Z6752 u24 24),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z269,Z4216,Z269,Z269⟩,⟨(R (R Z1250 u72 72) u84 84),Z5101,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2050,Z5760,Z2050,Z2050⟩,⟨Z2835,Z6954,Z2835,Z2835⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4452,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1402,Z5254,Z1402,Z1402⟩,⟨(R u109 Z2328 109),(R Z6002 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3038,(R Z7313 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4690,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z5408 u84 84),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u113 Z2518 113),(R Z6451 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R Z7548 u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4022 u72 72) u106 106),(R Z7771 u104 104),(R u1 Z92 1)⟩,⟨Z1124,(R Z4843 u72 72),Z1124,Z1124⟩,⟨(R u109 Z1906 109),Z5613,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,(R Z6810 u104 104),Z2751,Z2751⟩⟩,⟨⟨Z303,(R Z4253 u84 84),Z303,Z303⟩,⟨Z1307,Z5153,Z1307,Z1307⟩,⟨(R (R Z2162 u44 44) u170 170),(R Z5801 u106 106),(R (R Z2162 u44 44) u170 170),(R (R Z2162 u44 44) u170 170)⟩,⟨(R u128 Z2877 128),Z7082,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z557,Z4553,Z557,Z557⟩,⟨(R u32 Z1424 32),Z5298,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u109 Z2364 109),(R Z6076 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3094 124),(R Z7375 u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z897,Z4720,Z897,Z897⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6508 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,(R (R Z7605 u44 44) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,Z7846,(R u65 Z130 65)⟩,⟨Z1146,(R (R Z4883 u72 72) u106 106),Z1146,Z1146⟩,⟨(R Z1950 u166 166),Z5645,(R Z1950 u166 166),(R Z1950 u166 166)⟩,⟨Z2776,Z6833,Z2776,Z2776⟩⟩,⟨⟨(R Z347 u72 72),(R Z4306 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1348,Z5186,Z1348,Z1348⟩,⟨Z2237,(R Z5845 u106 106),Z2237,Z2237⟩,⟨Z2963,(R Z7112 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4597,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5331 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z6220,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3182 u64 64) u190 190),(R (R Z7504 u24 24) u104 104),(R (R Z3182 u64 64) u190 190),(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨Z945,(R Z4772 u72 72),Z945,Z945⟩,⟨(R Z1760 u106 106),(R Z5493 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2588 49),Z6584,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3689,(R Z7646 u24 24),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3767,(R (R (R Z7660 u24 24) u44 44) u104 104),(R u1 Z6 1)⟩,⟨Z960,(R Z4779 u72 72),Z960,Z960⟩,⟨(R Z1786 u39 39),Z5499,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z6602 u44 44) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z158 12),Z4138,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1164,(R Z4889 u72 72),Z1164,Z1164⟩,⟨Z1969,(R Z5665 u106 106),Z1969,Z1969⟩,⟨Z2781,Z6842,Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),(R Z4342 u106 106),(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,⟨Z1356,(R Z5198 u84 84),Z1356,Z1356⟩,⟨Z2273,Z5853,Z2273,Z2273⟩,⟨(R u124 Z2973 124),Z7165,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4606,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5343 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R Z6268 u44 44),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176)⟩,⟨Z3211,(R Z7510 u24 24),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R Z7689 u104 104),(R u65 Z34 65)⟩,⟨Z1003,(R Z4800 u72 72),Z1003,Z1003⟩,⟨Z1822,Z5546,Z1822,Z1822⟩,⟨(R Z2652 u60 60),Z6676,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4183,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,(R Z5084 u84 84),Z1187,Z1187⟩,⟨(R (R u103 Z2028 103) u104 104),Z5694,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2819 103),Z6890,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z463 12),Z4406,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1384 u155 155),Z5229,(R Z1384 u155 155),(R Z1384 u155 155)⟩,⟨(R u109 Z2315 109),Z5968,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3021 u60 60),(R Z7241 u44 44),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z747 u16 16) u143 143),(R Z4668 u106 106),(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,⟨(R u29 Z1510 29),(R (R Z5383 u84 84) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),Z6408,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7534,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u72 72),(R Z7733 u104 104),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R Z4825 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z5576,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z6771 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z290,(R Z4227 u106 106),Z290,Z290⟩,⟨(R u29 Z1255 29),Z5113,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z5774,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2852,(R (R Z6974 u24 24) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z515 12),Z4478,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1408,Z5275,Z1408,Z1408⟩,⟨(R u45 Z2333 45),Z6016,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7327,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z830,Z4696,Z830,Z830⟩,⟨(R u29 Z1568 29),(R Z5417 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),(R (R Z6465 u24 24) u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R Z7567 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4028 u72 72),(R (R Z7797 u44 44) u104 104),(R u1 Z103 1)⟩,⟨Z1132,(R (R Z4861 u72 72) u106 106),Z1132,Z1132⟩,⟨Z1927,Z5620,Z1927,Z1927⟩,⟨Z2762,(R Z6820 u24 24),Z2762,Z2762⟩⟩,⟨⟨(R Z322 u39 39),(R Z4278 u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1327,Z5163,Z1327,Z1327⟩,⟨Z2219,Z5807,Z2219,Z2219⟩,⟨(R u49 Z2895 49),(R Z7087 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z562 u76 76),Z4567,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z5305,(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u45 Z2385 45),Z6120,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3102 124),(R Z7489 u24 24),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z927,(R Z4753 u72 72),Z927,Z927⟩,⟨Z1712,(R Z5466 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z6540 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3561,(R Z7634 u24 24),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R (R Z7664 u24 24) u104 104),(R u65 Z20 65)⟩,⟨Z981,(R (R Z4784 u72 72) u84 84),Z981,Z981⟩,⟨(R u103 Z1797 103),Z5505,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R Z6616 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z164,Z4152,Z164,Z164⟩,⟨(R (R Z1170 u24 24) u151 151),(R Z4894 u72 72),(R (R Z1170 u24 24) u151 151),(R (R Z1170 u24 24) u151 151)⟩,⟨(R Z1974 u104 104),Z5670,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2785,Z6850,Z2785,Z2785⟩⟩,⟨⟨Z406,Z4353,Z406,Z406⟩,⟨Z1360,(R Z5204 u84 84),Z1360,Z1360⟩,⟨(R (R Z2290 u76 76) u106 106),Z5859,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z2985 124),(R Z7203 u24 24),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u142 142),Z4618,(R (R Z692 u16 16) u142 142),(R (R Z692 u16 16) u142 142)⟩,⟨(R u93 Z1497 93),(R Z5353 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2468 80),Z6352,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R (R Z3234 u64 64) u191 191),(R Z7515 u44 44),(R (R Z3234 u64 64) u191 191),(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3850,Z7699,(R u1 Z38 1)⟩,⟨(R (R Z1010 u24 24) u148 148),(R (R Z4806 u72 72) u106 106),(R (R Z1010 u24 24) u148 148),(R (R Z1010 u24 24) u148 148)⟩,⟨Z1830,Z5553,Z1830,Z1830⟩,⟨Z2660,Z6683,Z2660,Z2660⟩⟩,⟨⟨Z258,Z4188,Z258,Z258⟩,⟨Z1196,Z5092,Z1196,Z1196⟩,⟨Z2043,Z5701,Z2043,Z2043⟩,⟨(R u103 Z2827 103),(R Z6947 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z475 12),Z4429,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1390,Z5237,Z1390,Z1390⟩,⟨(R u109 Z2320 109),Z5980,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3029 124),(R Z7272 u44 44),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4675,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1534 93),(R Z5388 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z6424 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,(R Z7540 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3994 u72 72),(R Z7742 u104 104),(R u65 Z70 65)⟩,⟨Z1114,(R Z4833 u72 72),Z1114,Z1114⟩,⟨(R Z1866 u104 104),Z5583,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2736,(R Z6794 u24 24),Z2736,Z2736⟩⟩,⟨⟨(R Z294 u72 72),Z4236,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),Z5123,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z5784,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R Z2866 u24 24) u64 64) u184 184),(R Z6984 u104 104),(R (R (R Z2866 u24 24) u64 64) u184 184),(R (R (R Z2866 u24 24) u64 64) u184 184)⟩⟩,⟨⟨Z524,Z4495,Z524,Z524⟩,⟨Z1412,Z5283,Z1412,Z1412⟩,⟨(R u45 Z2337 45),Z6052,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7341 u24 24),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4704,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z5426,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),(R Z6476 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3385,(R Z7573 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4035 u72 72),(R Z7810 u104 104),(R u65 Z117 65)⟩,⟨Z1137,(R Z4867 u72 72),Z1137,Z1137⟩,⟨Z1937,(R Z5633 u106 106),Z1937,Z1937⟩,⟨Z2769,(R Z6825 u24 24),Z2769,Z2769⟩⟩,⟨⟨Z340,(R Z4290 u84 84),Z340,Z340⟩,⟨Z1337,(R Z5174 u106 106),Z1337,Z1337⟩,⟨Z2224,Z5813,Z2224,Z2224⟩,⟨(R u113 Z2933 113),Z7091,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4576,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1477 29),(R Z5317 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),Z6152,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7493 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4762 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,Z5475,Z1735,Z1735⟩,⟨Z2575,Z6552,Z2575,Z2575⟩,⟨Z3635,(R Z7638 u24 24),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R (R Z7669 u24 24) u44 44),(R u65 Z24 65)⟩,⟨(R Z986 u84 84),(R (R Z4790 u72 72) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1808 103),Z5516,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2617 113),(R Z6632 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4163 u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1175,(R Z4900 u72 72),Z1175,Z1175⟩,⟨(R u103 Z2016 103),Z5675,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2792,(R Z6859 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z434 65),Z4370,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1374,Z5213,Z1374,Z1374⟩,⟨(R u45 Z2301 45),Z5868,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,Z7209,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z709 80),(R Z4654 u106 106),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R Z5361 u84 84),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6372 u104 104),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3244 128),(R Z7523 u104 104),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3856,(R Z7708 u104 104),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),(R Z4811 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1840 u44 44) u164 164),(R Z5566 u106 106),(R (R Z1840 u44 44) u164 164),(R (R Z1840 u44 44) u164 164)⟩,⟨(R u124 Z2671 124),Z6720,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z263,Z4202,Z263,Z263⟩,⟨Z1200,Z5097,Z1200,Z1200⟩,⟨Z2047,Z5756,Z2047,Z2047⟩,⟨Z2831,(R Z6951 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z502,Z4449,Z502,Z502⟩,⟨Z1395,Z5248,Z1395,Z1395⟩,⟨(R u109 Z2324 109),Z5992,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3033 124),Z7310,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z776,Z4680,Z776,Z776⟩,⟨(R u32 (R u29 Z1554 29) 32),(R (R Z5401 u84 84) u106 106),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u113 Z2515 113),Z6436,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3326,(R Z7544 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4014 u72 72),Z7761,(R u1 Z89 1)⟩,⟨(R (R Z1119 u24 24) u150 150),(R Z4839 u72 72),(R (R Z1119 u24 24) u150 150),(R (R Z1119 u24 24) u150 150)⟩,⟨(R Z1870 u104 104),Z5597,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2748,Z6800,Z2748,Z2748⟩⟩,⟨⟨(R Z299 u72 72),Z4247,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),(R Z5150 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2157 u44 44) u170 170),(R Z5797 u106 106),(R (R Z2157 u44 44) u170 170),(R (R Z2157 u44 44) u170 170)⟩,⟨(R u128 Z2871 128),(R Z7017 u44 44),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z554,Z4499,Z554,Z554⟩,⟨(R u32 Z1418 32),(R Z5294 u106 106),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u109 Z2358 109),Z6064,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7370 u44 44) u104 104),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4715,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5438,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6496,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3496,(R Z7581 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4046 u72 72),(R Z7830 u44 44),(R u65 Z127 65)⟩,⟨Z1143,(R Z4872 u72 72),Z1143,Z1143⟩,⟨Z1943,Z5639,Z1943,Z1943⟩,⟨Z2773,Z6830,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z344 103),(R Z4297 u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1344,Z5181,Z1344,Z1344⟩,⟨Z2231,(R Z5841 u106 106),Z2231,Z2231⟩,⟨Z2946,(R Z7108 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u44 44) u140 140),(R Z4594 u106 106),(R (R (R (R u12 Z588 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z588 12) u16 16) u44 44) u140 140)⟩,⟨(R u93 Z1485 93),(R Z5325 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R Z6208 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3158,(R Z7501 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z936,(R Z4767 u72 72),Z936,Z936⟩,⟨Z1754,(R Z5489 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R Z6572 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3645,(R Z7643 u24 24),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R Z7674 u24 24),(R u65 Z28 65)⟩,⟨Z993,(R (R Z4795 u72 72) u84 84),Z993,Z993⟩,⟨Z1815,Z5528,Z1815,Z1815⟩,⟨Z2647,Z6656,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z4172,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,(R Z5066 u106 106),Z1181,Z1181⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5689 u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2809,Z6869,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z447 65),Z4401,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z5220,Z1380,Z1380⟩,⟨(R u45 Z2306 45),Z5942,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3016,(R (R Z7230 u24 24) u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u80 Z713 80),(R Z4659 u106 106),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1506 29),(R Z5377 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),Z6388,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7527,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3939,Z7718,(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),(R Z4820 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,(R Z5571 u106 106),Z1852,Z1852⟩,⟨(R u49 Z2694 49),Z6753,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z272,Z4218,Z272,Z272⟩,⟨(R (R Z1251 u72 72) u96 96),Z5105,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R Z2051 u39 39),(R Z5769 u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2840,Z6955,Z2840,Z2840⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4454,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1403,Z5268,Z1403,Z1403⟩,⟨Z2329,(R Z6004 u44 44),Z2329,Z2329⟩,⟨Z3041,Z7314,Z3041,Z3041⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4691,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u29 Z1564 29),(R Z5410 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R Z6452 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,Z7552,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4023 u72 72) u106 106),(R Z7776 u44 44),(R u1 Z99 1)⟩,⟨Z1125,(R Z4844 u72 72),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5615,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2752,(R Z6811 u44 44),Z2752,Z2752⟩⟩,⟨⟨Z305,(R Z4254 u84 84),Z305,Z305⟩,⟨Z1315,Z5155,Z1315,Z1315⟩,⟨Z2189,Z5802,Z2189,Z2189⟩,⟨Z2879,(R Z7083 u24 24),Z2879,Z2879⟩⟩,⟨⟨Z558,Z4555,Z558,Z558⟩,⟨(R u32 (R u12 Z1425 12) 32),Z5299,(R u32 (R u12 Z1425 12) 32),(R u32 (R u12 Z1425 12) 32)⟩,⟨(R u109 Z2365 109),Z6080,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7377 u44 44),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z906,Z4730,Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5448,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z6512,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,(R Z7606 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,(R Z4126 u84 84),Z139,Z139⟩,⟨Z1147,(R (R Z4884 u72 72) u106 106),Z1147,Z1147⟩,⟨Z1956,Z5646,Z1956,Z1956⟩,⟨Z2777,Z6836,Z2777,Z2777⟩⟩,⟨⟨Z354,(R Z4310 u84 84),Z354,Z354⟩,⟨Z1350,Z5188,Z1350,Z1350⟩,⟨Z2238,(R Z5846 u106 106),Z2238,Z2238⟩,⟨Z2964,(R Z7116 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4601,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5335 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6224,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3183 u190 190),(R (R Z7505 u24 24) u44 44),(R Z3183 u190 190),(R Z3183 u190 190)⟩⟩,⟨⟨Z953,(R Z4774 u72 72),Z953,Z953⟩,⟨Z1761,Z5494,Z1761,Z1761⟩,⟨(R u49 Z2589 49),Z6588,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3690,(R (R Z7652 u24 24) u104 104),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33200 ok33200)
