import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s17605 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 138003206012948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 9002857884217955877012) (lf 1876069) (lf 95668451147822)) (node (node (lf 1155085) (lf 1130538759688732742) (lf 1155085) (lf 1155085)) (lf 12819292335) (lf 1958119) (lf 8456405059)) (node (node (lf 1810573) (lf 7674584206371291693076) (lf 1810573) (lf 1810573)) (lf 972888033719779464) (lf 3219847) (lf 900814489917128748)) (node (lf 15772016811) (lf 1761367) (lf 3391835) (lf 109956800512064))) (node (node (node (lf 4630585349) (lf 1130534359360454692) (lf 4630585349) (lf 4630585349)) (lf 9076626847213796245654) (lf 1892455) (lf 98966986276916)) (node (node (lf 11745222795) (lf 7674512142180183867400) (lf 11745222795) (lf 11745222795)) (lf 1728707) (lf 16443662547) (lf 810743593928343568)) (node (node (lf 12148121765) (lf 8707800041680603316260) (lf 12148121765) (lf 12148121765)) (lf 100344237589254090412032012) (lf 3391763) (lf 900815587818078254)) (node (lf 8707709976289488437388) (lf 1108003719927611542) (lf 3342697) (lf 109957605916744))) (node (node (node (lf 7231862348606289805445) (lf 138002669371472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 516147) (lf 15503777959) (lf 112163272884288)) (node (node (lf 10134659219) (lf 7305793433487435923464) (lf 10134659219) (lf 10134659219)) (lf 14430052551) (lf 69826975260727) (lf 109955995140112)) (node (node (lf 11745419399) (lf 108863463161926) (lf 11745419399) (lf 11745419399)) (lf 14027382927) (lf 3457327) (lf 819754092523339828)) (node (lf 8781505959783715618958) (lf 2056395) (lf 3391869) (lf 1130494775062216712))) (node (node (node (lf 13355835527) (lf 1130537659237564472) (lf 13355835527) (lf 13355835527)) (lf 4362575925) (lf 7315693613) (lf 109964250038344)) (node (node (lf 14429905047) (lf 118759068106764) (lf 14429905047) (lf 14429905047)) (lf 57729259986953) (lf 2007257) (lf 783720899605282860)) (node (node (lf 12416491657) (lf 9002947964452679057476) (lf 12416491657) (lf 12416491657)) (lf 14027432137) (lf 3195205) (lf 963869282746941492)) (node (lf 31339638464533) (lf 193520556818512) (lf 112163272884240) (lf 138000521592844)))) (node (node (node (node (lf 1335429) (lf 1130494776001740822) (lf 1335429) (lf 1335429)) (lf 65424767508519) (lf 7047258149) (lf 107214061682734)) (node (node (lf 42332338626565) (lf 1130537660848177232) (lf 42332338626565) (lf 42332338626565)) (lf 1441187619047702584) (lf 16040960209) (lf 117660831432790)) (node (node (lf 1564815) (lf 7305658333195195957270) (lf 1564815) (lf 1564815)) (lf 1679563) (lf 3449251) (lf 963864884700430380)) (node (lf 11068532865973856059428) (lf 12618104422856248672278) (lf 3440993) (lf 112155823800384))) (node (node (node (lf 4630683653) (lf 1130504672680280102) (lf 4630683653) (lf 4630683653)) (lf 35737953558581) (lf 7047274535) (lf 100066497396790)) (node (node (lf 1171591) (lf 7674584199774221926408) (lf 1171591) (lf 1171591)) (lf 97926681115941660810297348) (lf 9224480056519836713138) (lf 95663149137936)) (node (node (lf 15369412773) (lf 7674728331454972461094) (lf 15369412773) (lf 15369412773)) (lf 114912724082829) (lf 3195173) (lf 95663954591790)) (node (lf 61026049777679) (lf 761939) (lf 3482023) (lf 112158642438220))) (node (node (node (lf 2617319431) (lf 138004682637422) (lf 2617319431) (lf 2617319431)) (lf 1564861) (lf 1621353597059760200) (lf 117653516058659)) (node (node (lf 5704425491) (lf 9002893888271801679880) (lf 5704425491) (lf 5704425491)) (lf 118210990497927) (lf 16577880279) (lf 6442975248)) (node (node (lf 100617059360903) (lf 7305793459875714990136) (lf 100617059360903) (lf 100617059360903)) (lf 16040681615) (lf 3424567) (lf 918833285130879028)) (node (lf 1450157) (lf 6510321741) (lf 3506557) (lf 1130511267736879112))) (node (node (node (lf 1122313) (lf 1130517868833275972) (lf 1122313) (lf 1122313)) (lf 499765) (lf 15906726061) (lf 112161125564492)) (node (node (lf 3825393673) (lf 972891878117212172) (lf 3825393673) (lf 3825393673)) (lf 57729796874249) (lf 135256306548920) (lf 810742497369554988)) (node (node (lf 96768164659336) (lf 118760544206918) (lf 96768164659336) (lf 96768164659336)) (lf 1728595) (lf 3342663) (lf 918834384642506806)) (node (lf 101716973740197) (lf 106994141370981130044981282) (lf 13087014928) (lf 137998105378828)))) (node (node (node (node (lf 1335431) (lf 1130512368188047382) (lf 1335431) (lf 1335431)) (lf 93694038668630720082395158) (lf 6778560549) (lf 107214463828020)) (node (node (lf 11610988677) (lf 138005085618292) (lf 11610988677) (lf 11610988677)) (lf 175926223011896) (lf 1941713) (lf 13087260768)) (node (node (lf 417827) (lf 972891878788300822) (lf 417827) (lf 417827)) (lf 1663115) (lf 3211529) (lf 7527082325669036064814)) (node (lf 130303739125901) (lf 135804250415255) (lf 3539297) (lf 117653516222528))) (node (node (node (lf 11074084997) (lf 137999850209318) (lf 11074084997) (lf 11074084997)) (lf 12416639157) (lf 7986798663) (lf 107214598307894)) (node (node (lf 44531361898505) (lf 936845488643768328) (lf 44531361898505) (lf 44531361898505)) (lf 1026932878649893058) (lf 7852564565) (lf 918833285130780688)) (node (node (lf 125906229436549) (lf 891813893100847160) (lf 125906229436549) (lf 125906229436549)) (lf 130305886822541) (lf 3309863) (lf 918829987938271278)) (node (lf 97318524477583) (lf 778315) (lf 3228023) (lf 117654187327572))) (node (node (node (lf 4764917767) (lf 1130512370469748792) (lf 4764917767) (lf 4764917767)) (lf 1564851) (lf 16040960235) (lf 13087014976)) (node (node (lf 98966046916740) (lf 972891877848776712) (lf 98966046916740) (lf 98966046916740)) (lf 127008023044231) (lf 16577650871) (lf 112156629106704)) (node (node (lf 11879637157) (lf 891813888269008952) (lf 11879637157) (lf 11879637157)) (lf 130855844003982) (lf 3350935) (lf 98964502741044)) (node (lf 12282405043) (lf 1810637) (lf 3441023) (lf 118756382826504))) (node (node (node (lf 109960357789828) (lf 1130533261996294212) (lf 109960357789828) (lf 109960357789828)) (lf 1548461) (lf 15906480301) (lf 112158642372675)) (node (node (lf 153935386165268) (lf 828759097989333006) (lf 153935386165268) (lf 153935386165268)) (lf 110514274869385) (lf 208914994790460) (lf 819749698637578284)) (node (lf 1400875) (lf 14430134419) (lf 3490125) (lf 7527172402059630149686)) (node (lf 134702591025317) (lf 1925351) (lf 94568939520044) (lf 1130517865209397262)))) (node (node (node (node (lf 7158066364012550996100) (lf 1130538756467507222) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 135801968320663) (lf 16443547845) (lf 963869287243235380)) (node (node (lf 1171471) (lf 1130537662861443182) (lf 1171471) (lf 1171471)) (lf 680003) (lf 130857723101360) (lf 900814488306286608)) (node (node (lf 1466531) (lf 7674728330355460833316) (lf 1466531) (lf 1466531)) (lf 44535388872717) (lf 3408145) (lf 819750793988456494)) (node (lf 8707709976289488486564) (lf 1108004270019068102) (lf 3309923) (lf 117656200593472))) (node (node (node (lf 13221601413) (lf 101166881374235) (lf 13221601413) (lf 13221601413)) (lf 516157) (lf 16040911047) (lf 109955995164736)) (node (node (lf 1225023080250851336) (lf 7305739390291907379208) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 1026932878448541828) (lf 16443547829) (lf 900819985864507408)) (node (node (lf 56628540203047) (lf 891820490170613828) (lf 56628540203047) (lf 56628540203047)) (lf 8707854107422429315212) (lf 3457325) (lf 95665968021550)) (node (lf 7010555477762724118670) (lf 1810635) (lf 3449251) (lf 138005084799003))) (node (node (node (lf 11208302727) (lf 138001058168888) (lf 11208302727) (lf 11208302727)) (lf 2056371) (lf 1941613) (lf 109956800512067)) (node (node (lf 12282159251) (lf 792711609138135052) (lf 12282159251) (lf 12282159251)) (lf 57729259987013) (lf 16577896633) (lf 117654187327504)) (node (node (lf 11879637129) (lf 972886384317087812) (lf 11879637129) (lf 11879637129)) (lf 53331750395977) (lf 3473729) (lf 918833285667848244)) (node (lf 16308953267) (lf 1585320401457348688) (lf 107214061027344) (lf 1130534357481406472))) (node (node (node (lf 13624254603) (lf 118760543928347) (lf 13624254603) (lf 13624254603)) (lf 8523358271) (lf 69826438291503) (lf 10939531348)) (node (node (lf 221195) (lf 972878684111699982) (lf 221195) (lf 221195)) (lf 119311039013061) (lf 1720444884563509310) (lf 963864884029161516)) (node (lf 11745468587) (lf 12544200348022960848916) (lf 3359063) (lf 100062001266742)) (node (lf 6936804533563976614036) (lf 1990891) (lf 819750793317302307) (lf 1130494775867523092))))) (node (node (node (node (node (lf 1106053) (lf 137998642249748) (lf 1106053) (lf 1106053)) (lf 9002857885867424645268) (lf 7315726437) (lf 107214061436974)) (node (node (lf 24740152582155) (lf 138003206504528) (lf 24740152582155) (lf 24740152582155)) (lf 1564855) (lf 16040911023) (lf 13087260756)) (node (node (lf 120958896734348) (lf 118759068172308) (lf 120958896734348) (lf 120958896734348)) (lf 972891882211819656) (lf 3293443) (lf 900814491930394668)) (node (lf 8633859947400709554314) (lf 65426780905495) (lf 3318163) (lf 963880277192015936))) (node (node (node (lf 2483134469) (lf 1130537657895387172) (lf 2483134469) (lf 2483134469)) (lf 9076653869361651826838) (lf 7449944167) (lf 98964502765620)) (node (node (lf 1171595) (lf 6124994647185017716744) (lf 1171595) (lf 1171595)) (lf 1613893) (lf 16443662515) (lf 95661806960656)) (node (node (lf 11611185285) (lf 8781587017975575740452) (lf 11611185285) (lf 11611185285)) (lf 100344827885064449117683724) (lf 3408153) (lf 918829986595995694)) (node (lf 1433647) (lf 14564384969) (lf 3178861) (lf 109959619182664))) (node (node (node (lf 1105927) (lf 16846094512) (lf 1105927) (lf 1105927)) (lf 516139) (lf 1108016365720617126) (lf 10939433024)) (node (node (lf 12013723795) (lf 7674728314962298044424) (lf 12013723795) (lf 12013723795)) (lf 15503794375) (lf 69826975162455) (lf 112155286831120)) (node (node (lf 15503581351) (lf 118761215885392) (lf 15503581351) (lf 15503581351)) (lf 16040730767) (lf 3391797) (lf 819754094670823476)) (node (lf 11879702701) (lf 137453719142602) (lf 3416479) (lf 138000521560072))) (node (node (node (lf 11208417415) (lf 1130538758749208632) (lf 11208417415) (lf 11208417415)) (lf 4362575917) (lf 7315497005) (lf 112163272949836)) (node (node (lf 963870385950048390) (lf 7674674273965792755724) (lf 963870385950048390) (lf 963870385950048390)) (lf 57729796874309) (lf 2007225) (lf 783720901618548780)) (node (node (lf 12416589961) (lf 118760409989188) (lf 12416589961) (lf 12416589961)) (lf 1712333) (lf 3293509) (lf 963869284760207412)) (node (lf 64325255864357) (lf 193520556802128) (lf 10939432976) (lf 828739301008433164)))) (node (node (node (node (lf 1597573) (lf 138000521674774) (lf 1597573) (lf 1597573)) (lf 65424633258023) (lf 7852630117) (lf 819754099167117364)) (node (node (lf 42334217707533) (lf 16846094440) (lf 42334217707533) (lf 42334217707533)) (lf 1441187619047702584) (lf 1958097) (lf 8456503331)) (node (node (lf 12751913102) (lf 118759068188694) (lf 12751913102) (lf 12751913102)) (lf 15772262603) (lf 3514795) (lf 963864886713696300)) (node (lf 11068532865973856059404) (lf 119311441748167) (lf 3473761) (lf 963882476215304256))) (node (node (node (lf 4630814725) (lf 1130511269750145062) (lf 4630814725) (lf 4630814725)) (lf 3825655861) (lf 7986864231) (lf 100066497560630)) (node (node (lf 1433743) (lf 7305658325498614562824) (lf 1433743) (lf 1433743)) (lf 125907840344261) (lf 2007157) (lf 95663954444304)) (node (node (lf 15369281669) (lf 7674737338654227218470) (lf 15369281669) (lf 15369281669)) (lf 130306155323589) (lf 3162407) (lf 95665967857710)) (node (lf 11142112669538808283150) (lf 761931) (lf 3178869) (lf 963882476886474828))) (node (node (node (lf 4764803079) (lf 138005085290612) (lf 4764803079) (lf 4764803079)) (lf 1548467) (lf 197919140266056) (lf 117653516083264)) (node (node (lf 5704687637) (lf 7674737322161552801800) (lf 5704687637) (lf 5704687637)) (lf 15503909063) (lf 16577880247) (lf 8456241168)) (node (node (lf 127005875364007) (lf 7674728341350577111096) (lf 127005875364007) (lf 127005875364007)) (lf 16040648847) (lf 3359035) (lf 98961684168756)) (node (lf 1466419) (lf 794717) (lf 3539325) (lf 891787497707888648))) (node (node (node (lf 1140924421) (lf 118760409694235) (lf 1140924421) (lf 1140924421)) (lf 499757) (lf 130307900154029) (lf 112156629106755)) (node (node (lf 3825377289) (lf 9076734909961325903884) (lf 3825377289) (lf 3825377289)) (lf 12101424440460528091144) (lf 2056435) (lf 810742499382820908)) (node (node (lf 101166211170440) (lf 118761215295568) (lf 101166211170440) (lf 101166211170440)) (lf 5839167571) (lf 3457353) (lf 100061195796534)) (node (lf 99517816152213) (lf 1892581) (lf 8456265744) (lf 1130537656284774412)))) (node (node (node (node (lf 1597575) (lf 138003206029334) (lf 1597575) (lf 1597575)) (lf 93696104730989123407855638) (lf 16443613413) (lf 900818886352986164)) (node (node (lf 13758472325) (lf 138005219836022) (lf 13758472325) (lf 13758472325)) (lf 565315) (lf 1941681) (lf 783720896249823248)) (node (node (lf 1351843) (lf 7674593222366639472676) (lf 1351843) (lf 1351843)) (lf 1679437) (lf 3293449) (lf 810743596075876398)) (node (lf 97318390243469) (lf 135804116164807) (lf 3162467) (lf 6443139136))) (node (node (node (lf 13221568645) (lf 1130534359494672422) (lf 13221568645) (lf 13221568645)) (lf 12416639157) (lf 7986798631) (lf 100066497904694)) (node (node (lf 44531361882121) (lf 118759068073992) (lf 44531361882121) (lf 44531361882121)) (lf 918844288368394372) (lf 7852433461) (lf 98962489376784)) (node (node (lf 8412526040113556504708) (lf 936849889374634040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8707854109071898132676) (lf 3326247) (lf 918829989951537198)) (node (lf 131403519221927) (lf 778267) (lf 3252619) (lf 117656200593492))) (node (node (node (lf 4765048839) (lf 1130517868027969592) (lf 4765048839) (lf 4765048839)) (lf 1564843) (lf 15906726059) (lf 10939777088)) (node (node (lf 1237015) (lf 936823496263729160) (lf 1237015) (lf 1237015)) (lf 8486466154191170060422) (lf 1112522164304265398) (lf 112158642372624)) (node (node (lf 12416508069) (lf 972891881070002232) (lf 12416508069) (lf 12416508069)) (lf 130855843971214) (lf 3375425) (lf 7527172400960118521908)) (node (lf 12148170899) (lf 6510338135) (lf 3473791) (lf 138003205914632))) (node (node (node (lf 1006739467) (lf 1130537660042870852) (lf 1006739467) (lf 1006739467)) (lf 1564735) (lf 1067481769849749676) (lf 112163273293900)) (node (node (lf 153935386165256) (lf 936845489046421518) (lf 153935386165256) (lf 153935386165256)) (lf 119311039013063) (lf 208914994659388) (lf 900814488306450476)) (node (lf 3154485291) (lf 1089988771729391762) (lf 3391829) (lf 900819987475267638)) (node (lf 103915996881045) (lf 1990887) (lf 107213927219244) (lf 138003205963790)))) (node (node (node (node (lf 872488965) (lf 138000521789476) (lf 872488965) (lf 872488965)) (lf 7010591510958326464662) (lf 16443547813) (lf 98966986031156)) (node (node (lf 25839664226315) (lf 1130538762775740532) (lf 25839664226315) (lf 25839664226315)) (lf 1614019) (lf 7986913395) (lf 918828887084204048)) (node (node (lf 1351717) (lf 7674737337554715590692) (lf 1351717) (lf 1351717)) (lf 59928820162573) (lf 3457297) (lf 7379517380278345973806)) (node (lf 8707655931444491223180) (lf 972895731106496662) (lf 3178857) (lf 8456503360))) (node (node (node (lf 11074183301) (lf 138001058758712) (lf 11074183301) (lf 11074183301)) (lf 499763) (lf 16040911015) (lf 109964249595968)) (node (node (lf 1225023080250834952) (lf 7674674271766769500168) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 1630279) (lf 134706416615604) (lf 918834384642424848)) (node (node (lf 10847144907794593103878) (lf 936856486444400708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14027415751) (lf 3506477) (lf 963865984212058158)) (node (lf 8781505959783715651750) (lf 2056413) (lf 3187075) (lf 1130481580922486792))) (node (node (node (lf 13355786375) (lf 1130533261190987832) (lf 13355786375) (lf 13355786375)) (lf 2056363) (lf 7315742797) (lf 109964249792584)) (node (node (lf 14429642899) (lf 7674584201973245181964) (lf 14429642899) (lf 14429642899)) (lf 40136939708425) (lf 2023641) (lf 117656200593424)) (node (node (lf 12416508041) (lf 891820485338775620) (lf 12416508041) (lf 12416508041)) (lf 44535388905489) (lf 3506497) (lf 918833286473154612)) (node (lf 8929043885775664726162) (lf 1585320401457348688) (lf 98966985670672) (lf 1130537656016338952))) (node (node (node (lf 11476787339) (lf 138003206422598) (lf 11476787339) (lf 11476787339)) (lf 4228309039) (lf 1648378493627318318) (lf 6443139139)) (node (node (lf 1220749) (lf 972891878251429902) (lf 1220749) (lf 1220749)) (lf 119310502109321) (lf 1720444884026638398) (lf 94564442964012)) (node (lf 11611234443) (lf 12544308438262509879316) (lf 3424599) (lf 963870382258569270)) (node (lf 9002857885867424759972) (lf 1925283) (lf 95668450885678) (lf 138000521658388))))) (node (node (node (node (node (lf 1138821) (lf 1130537656821645332) (lf 1138821) (lf 1138821)) (lf 1499191) (lf 7852597349) (lf 95668451393582)) (node (node (lf 42332338626571) (lf 138002668781648) (lf 42332338626571) (lf 42332338626571)) (lf 1564847) (lf 1958063) (lf 117658683949142)) (node (node (lf 1237135) (lf 7674674278363839266836) (lf 1237135) (lf 1237135)) (lf 972891882211803272) (lf 3318163) (lf 918828890439909420)) (node (lf 59926403964965) (lf 12618104422856248672326) (lf 3375457) (lf 109957605818432))) (node (node (node (lf 4630618117) (lf 1130538757407031332) (lf 4630618117) (lf 4630618117)) (lf 9076653868811560468630) (lf 7986815079) (lf 107214464335924)) (node (node (lf 11745222795) (lf 7305586267904576503816) (lf 11745222795) (lf 11745222795)) (lf 46734412161093) (lf 16577880275) (lf 900815587817930768)) (node (node (lf 15369347237) (lf 9002947946860493013028) (lf 15369347237) (lf 15369347237)) (lf 100344827939109294114947084) (lf 3424537) (lf 95663149285422)) (node (lf 61026049810471) (lf 14564376776) (lf 3244399) (lf 109959619280968))) (node (node (node (lf 1006706695) (lf 16845766760) (lf 1006706695) (lf 1006706695)) (lf 516123) (lf 197919140266084) (lf 5637693504)) (node (node (lf 945853788350218387) (lf 972885280778911752) (lf 945853788350218387) (lf 945853788350218387)) (lf 13490512007) (lf 69826975031351) (lf 5637668880)) (node (node (lf 12282290311) (lf 114361021300816) (lf 12282290311) (lf 12282290311)) (lf 16040681671) (lf 3424565) (lf 819754096684089396)) (node (lf 11879702701) (lf 1810525) (lf 3441021) (lf 1130504670667014152))) (node (node (node (lf 13355901063) (lf 891820483057057819) (lf 13355901063) (lf 13355901063)) (lf 532541) (lf 13429720636300764741676) (lf 963882476215304227)) (node (node (lf 1543675913) (lf 972878683977482252) (lf 1543675913) (lf 1543675913)) (lf 44535120437257) (lf 16443449529) (lf 810742495222071340)) (node (node (lf 828759099600830600) (lf 1062968272469459012) (lf 828759099600830600) (lf 828759099600830600)) (lf 1712329) (lf 3162439) (lf 98964503003188)) (node (lf 64325255864341) (lf 843877) (lf 10939531280) (lf 1130504670935449612)))) (node (node (node (node (lf 1138823) (lf 1130504671606538262) (lf 1138823) (lf 1138823)) (lf 65425170161703) (lf 7852564549) (lf 98960341893155)) (node (node (lf 11610988683) (lf 138004548747372) (lf 11610988683) (lf 11610988683)) (lf 175926223028284) (lf 1958065) (lf 10939777120)) (node (node (lf 303139) (lf 7674674279463350894614) (lf 303139) (lf 303139)) (lf 13758980235) (lf 3547567) (lf 94566456492076)) (node (lf 90673421238057828838834188) (lf 135804250415303) (lf 3490145) (lf 112156629106752))) (node (node (node (lf 9463472261) (lf 1130512369261789222) (lf 9463472261) (lf 9463472261)) (lf 4362543159) (lf 7449927751) (lf 100061195821110)) (node (node (lf 9346855575561) (lf 882802293115224072) (lf 9346855575561) (lf 9346855575561)) (lf 125907571875973) (lf 7852679253) (lf 95665967710224)) (node (node (lf 99517413499013) (lf 972891879862042662) (lf 99517413499013) (lf 99517413499013)) (lf 114912724033677) (lf 3211559) (lf 7527172397661583638574)) (node (lf 11142328850567594852390) (lf 761883) (lf 3277173) (lf 963882478899740748))) (node (node (node (lf 2617368583) (lf 138005219508342) (lf 2617368583) (lf 2617368583)) (lf 1548459) (lf 197919140249672) (lf 10939531328)) (node (node (lf 12147925139) (lf 972886380290555912) (lf 12147925139) (lf 12147925139)) (lf 14430036103) (lf 16577781975) (lf 109959619084304)) (node (node (lf 127005338427527) (lf 972885284000137272) (lf 127005338427527) (lf 127005338427527)) (lf 130855844004038) (lf 3391803) (lf 963869282075672628)) (node (lf 3691421747) (lf 761941) (lf 3359103) (lf 1130512367248523272))) (node (node (node (lf 4899086345) (lf 138003206406212) (lf 4899086345) (lf 4899086345)) (lf 12685058221) (lf 15906676941) (lf 112163273048140)) (node (node (lf 1261038683465875464) (lf 1062968268711362572) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 12101532530700077006856) (lf 2056427) (lf 819749694476828716)) (node (node (lf 101166882275464) (lf 1062968273274765392) (lf 101166882275464) (lf 101166882275464)) (lf 5704933395) (lf 3391821) (lf 100062001102902)) (node (lf 134702322573477) (lf 1990885) (lf 13087260688) (lf 138000521609230)))) (node (node (node (node (lf 1204363) (lf 137998776467478) (lf 1204363) (lf 1204363)) (lf 101717107859607) (lf 15906676933) (lf 98961684070435)) (node (node (lf 13758734477) (lf 138005219033192) (lf 13758734477) (lf 13758734477)) (lf 581699) (lf 15906513073) (lf 819749693805658128)) (node (node (lf 1368227) (lf 936845490522816548) (lf 1368227) (lf 1368227)) (lf 59928551710733) (lf 3326217) (lf 810743596881182766)) (node (lf 130304007577765) (lf 118211661586583) (lf 3195235) (lf 8456405056))) (node (node (node (lf 10000375941) (lf 1130537658029604902) (lf 10000375941) (lf 10000375941)) (lf 1515703) (lf 6912794663) (lf 100064014393398)) (node (node (lf 1224988445433233416) (lf 96766150901768) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 8412634141899923931268) (lf 13724904574675183108148) (lf 98964502642704)) (node (node (lf 1368103) (lf 118759605272632) (lf 1368103) (lf 1368103)) (lf 8117504253868195217548) (lf 3375405) (lf 963865983540953134)) (node (lf 131403384971407) (lf 12765570287955020955674) (lf 3277175) (lf 8456503380))) (node (node (node (lf 9597689991) (lf 138003206307896) (lf 9597689991) (lf 9597689991)) (lf 2056383) (lf 16040943787) (lf 8456265792)) (node (node (lf 3691175955) (lf 9076734907762302648328) (lf 3691175955) (lf 3691175955)) (lf 1646665) (lf 2023669) (lf 6443139088)) (node (node (lf 11208532105) (lf 118759604682808) (lf 11208532105) (lf 11208532105)) (lf 130855441318030) (lf 3408193) (lf 900818887963639860)) (node (lf 16308936883) (lf 8523620447) (lf 3506559) (lf 137997836943368))) (node (node (node (lf 9597722763) (lf 1130538759554515012) (lf 9597722763) (lf 9597722763)) (lf 4362592311) (lf 1957999) (lf 117658683621460)) (node (node (lf 153935386148872) (lf 118759068123150) (lf 153935386148872) (lf 153935386148872)) (lf 114912455614601) (lf 208914457788476) (lf 918828887084367916)) (node (lf 7181017131) (lf 64327135043605) (lf 3424597) (lf 918834385984782390)) (node (lf 134702859460773) (lf 1892547) (lf 94568939765804) (lf 137998239596558)))) (node (node (node (node (lf 1409359877) (lf 138003206144036) (lf 1409359877) (lf 1409359877)) (lf 9076653869361651925158) (lf 15369543845) (lf 98962489499700)) (node (node (lf 25839664226311) (lf 792710509358055432) (lf 25839664226311) (lf 25839664226311)) (lf 1630403) (lf 7986896979) (lf 94564442800144)) (node (node (lf 10773348923200854310916) (lf 972891879727824932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 59928551661581) (lf 3490065) (lf 819750796135940142)) (node (lf 8707709976289488486540) (lf 1108004270019068054) (lf 3211625) (lf 918844280784126024))) (node (node (node (lf 13221666949) (lf 138001864065092) (lf 13221666949) (lf 13221666949)) (lf 499755) (lf 16577781959) (lf 112155286831139)) (node (node (lf 1204243) (lf 972878683709046792) (lf 1204243) (lf 1204243)) (lf 12027736542807803314182) (lf 2023543) (lf 100062001020944)) (node (node (lf 10847144912192639614982) (lf 107763951534148) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 16040730827) (lf 3359023) (lf 963865986225324078)) (node (lf 8781442908838841073806) (lf 1728715) (lf 3219847) (lf 1130485978969063432))) (node (node (node (lf 10134610055) (lf 1071957873766367259) (lf 10134610055) (lf 10134610055)) (lf 1126004373065187498) (lf 7315742765) (lf 109962102554696)) (node (node (lf 12282159239) (lf 828759097855115276) (lf 12282159239) (lf 12282159239)) (lf 57729796874311) (lf 2023609) (lf 8456503312)) (node (node (lf 12416589989) (lf 972891881875308612) (lf 12416589989) (lf 12416589989)) (lf 53331750395921) (lf 3522881) (lf 918833288486420532)) (node (lf 1482805) (lf 193520556818524) (lf 10939269136) (lf 1130538755527983112))) (node (node (node (lf 13624270987) (lf 138001997692998) (lf 13624270987) (lf 13624270987)) (lf 8523341879) (lf 1958123) (lf 13087014996)) (node (node (lf 1810581) (lf 9076734911060837531662) (lf 1810581) (lf 1810581)) (lf 972891882211819716) (lf 3187075) (lf 94566456229932)) (node (lf 15772000427) (lf 12544308434414017740820) (lf 3490135) (lf 100064014630966)) (node (lf 9002857885867424759956) (lf 1990819) (lf 107214061174830) (lf 1130504671472320532))))) (node (node (node (node (node (lf 1204357) (lf 1130538756333289492) (lf 1204357) (lf 1204357)) (lf 31339772698647) (lf 7047258181) (lf 95665967882286)) (node (node (lf 24740152582149) (lf 1130534362313244752) (lf 24740152582149) (lf 24740152582149)) (lf 1441187619047702584) (lf 1958125) (lf 117656200593475)) (node (node (lf 1564823) (lf 7674584207470803320854) (lf 1564823) (lf 1564823)) (lf 1663051) (lf 3416479) (lf 94564443127852)) (node (lf 11068316684945203691532) (lf 12617996332616565440534) (lf 3408225) (lf 109959619084352))) (node (node (node (lf 2483200005) (lf 138000521805862) (lf 2483200005) (lf 2483200005)) (lf 1515577) (lf 7047274567) (lf 100059853537315)) (node (node (lf 11745222791) (lf 7674521149379438624776) (lf 11745222791) (lf 11745222791)) (lf 97926681079912863791333380) (lf 16577880243) (lf 918829986595848208)) (node (node (lf 12148056197) (lf 9076734923155465437220) (lf 12148056197) (lf 12148056197)) (lf 100344827939109294114897932) (lf 3178789) (lf 963865983540789294)) (node (lf 61026049810447) (lf 778333) (lf 3285391) (lf 112156629172300))) (node (node (node (lf 1543577607) (lf 138004548419692) (lf 1543577607) (lf 1543577607)) (lf 11584834534455200006170) (lf 1621353597059760200) (lf 13086916672)) (node (node (lf 1220629) (lf 882780300735184904) (lf 1220629) (lf 1220629)) (lf 127008023060679) (lf 13798700558169410289718) (lf 117653516058640)) (node (node (lf 15503646887) (lf 1062963873080770640) (lf 15503646887) (lf 15503646887)) (lf 13624729743) (lf 3359031) (lf 900818886352961588)) (node (lf 1450159) (lf 6510321749) (lf 3473789) (lf 882780298318929928))) (node (node (node (lf 13356032135) (lf 1130512371275055172) (lf 13356032135) (lf 13356032135)) (lf 4094074925) (lf 15906726093) (lf 112156629106723)) (node (node (lf 3825393685) (lf 972885281047347212) (lf 3825393685) (lf 3825393685)) (lf 57729259970569) (lf 1777849) (lf 810742496564248620)) (node (node (lf 101166882275492) (lf 936857581124190278) (lf 101166882275492) (lf 101166882275492)) (lf 14027432137) (lf 3293511) (lf 900819985864589366)) (node (lf 93091568025198314593337364) (lf 942181) (lf 6442999824) (lf 1130512367516958732)))) (node (node (node (node (lf 1204359) (lf 1130511268676403222) (lf 1204359) (lf 1204359)) (lf 65424633159703) (lf 7852564517) (lf 98966985769012)) (node (node (lf 13758472331) (lf 138004682965102) (lf 13758472331) (lf 13758472331)) (lf 175926223028280) (lf 16040730801) (lf 8456503363)) (node (node (lf 319523) (lf 9076626829067826954262) (lf 319523) (lf 319523)) (lf 1925323) (lf 3178761) (lf 810743594733699118)) (node (lf 97318390292645) (lf 119311441649815) (lf 3514795) (lf 112158642372672))) (node (node (node (lf 10000343173) (lf 138003206160422) (lf 10000343173) (lf 10000343173)) (lf 4362543157) (lf 7449927719) (lf 100066497658934)) (node (node (lf 44531361898509) (lf 891809492369981448) (lf 44531361898509) (lf 44531361898509)) (lf 125907840311429) (lf 7852679221) (lf 98960341893136)) (node (node (lf 125906229502117) (lf 882806693846089784) (lf 125906229502117) (lf 125906229502117)) (lf 130306960629957) (lf 3227943) (lf 7896125293534955274286)) (node (lf 11142328850567594852366) (lf 778323) (lf 3309941) (lf 112158642536524))) (node (node (node (lf 2617434119) (lf 1130511270958104632) (lf 2617434119) (lf 2617434119)) (lf 2056381) (lf 7449976939) (lf 6442999872)) (node (node (lf 12147925125) (lf 891787499989942280) (lf 12147925125) (lf 12147925125)) (lf 15503777927) (lf 16577781943) (lf 112155823800336)) (node (node (lf 8486322024707295297670) (lf 882806689014251576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114362766901390) (lf 3473723) (lf 98962489475124)) (node (lf 3691405331) (lf 761933) (lf 3383707) (lf 1130517864806744072))) (node (node (node (lf 9740205138888510980100) (lf 138001863475268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1548469) (lf 15906676909) (lf 112161125810252)) (node (node (lf 153933104447496) (lf 7674584203072756809742) (lf 153933104447496) (lf 153933104447496)) (lf 119310502125765) (lf 208914994790492) (lf 819749696624312364)) (node (node (lf 101166882259080) (lf 1071975472529522768) (lf 101166882259080) (lf 101166882259080)) (lf 16309215443) (lf 3457357) (lf 100064014368822)) (node (lf 101716973625493) (lf 1876131) (lf 94568939257900) (lf 1130504671069667342)))) (node (node (node (node (lf 1335435) (lf 1130537656955863062) (lf 1335435) (lf 1335435)) (lf 135801968418967) (lf 15906676901) (lf 98961684193332)) (node (node (lf 918828891447050372) (lf 1130537662727225452) (lf 918828891447050372) (lf 918828891447050372)) (lf 614467) (lf 1712305) (lf 94562295316496)) (node (node (lf 1400995) (lf 7674674287159932289060) (lf 1400995) (lf 1400995)) (lf 59928820162629) (lf 3244303) (lf 810743598894448686)) (node (lf 6936768500368374268044) (lf 135804116066455) (lf 3260771) (lf 117654187327552))) (node (node (node (lf 11074117765) (lf 1130538757541249062) (lf 11074117765) (lf 11074117765)) (lf 1515701) (lf 16577847527) (lf 107214598553654)) (node (node (lf 1225023080250851340) (lf 7231952413996934955016) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 1026930679425286276) (lf 16443662517) (lf 100059853537296)) (node (node (lf 30239724199943) (lf 101166881767480) (lf 30239724199943) (lf 30239724199943)) (lf 8707854109071898132620) (lf 3391789) (lf 95663954755630)) (node (lf 131403384938639) (lf 1810643) (lf 3342711) (lf 138004682096667))) (node (node (node (lf 10134560903) (lf 101162049536027) (lf 10134560903) (lf 10134560903)) (lf 1466539) (lf 9224444023324234301610) (lf 13087260736)) (node (node (lf 5838921751) (lf 118756383457288) (lf 5838921751) (lf 5838921751)) (lf 44535120453701) (lf 16577896665) (lf 8456405008)) (node (node (lf 12416589991) (lf 7674737355146901635140) (lf 12416589991) (lf 12416589991)) (lf 1712209) (lf 3440961) (lf 900818889976905780)) (node (lf 12282388627) (lf 8523604055) (lf 3539327) (lf 1130533257969762312))) (node (node (node (lf 11476770955) (lf 1130517868967493702) (lf 11476770955) (lf 11476770955)) (lf 4362592303) (lf 69826438324271) (lf 6443139107)) (node (node (lf 221203) (lf 7674674275065304383502) (lf 221203) (lf 221203)) (lf 119310502125705) (lf 1720444884563640382) (lf 94563637657644)) (node (lf 7181033515) (lf 12544308438262509879364) (lf 3490133) (lf 918834387998048310)) (node (lf 134702322458773) (lf 1892515) (lf 94566456254508) (lf 1130485979774369812)))) (node (node (node (node (lf 2483101701) (lf 137999715991588) (lf 2483101701) (lf 2483101701)) (lf 9076653869361651925142) (lf 1099008066820014244) (lf 107214464090164)) (node (node (lf 1215997189164187654) (lf 792711608869699592) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 1663171) (lf 7986896947) (lf 94566456066064)) (node (node (lf 10773348927598900822020) (lf 936838889426518052) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 100344827939109294114947140) (lf 3522833) (lf 819750798149206062)) (node (lf 8707709974640019669132) (lf 1108004270018969750) (lf 3309929) (lf 918844283602698312))) (node (node (node (lf 13221798021) (lf 138001998282822) (lf 13221798021) (lf 13221798021)) (lf 499739) (lf 16577781927) (lf 112161125400640)) (node (node (lf 82814444134824463330082835) (lf 828737105206640648) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 98531217821732469624815622) (lf 69826975260759) (lf 100064014286864)) (node (node (lf 12282355879) (lf 936857585956028486) (lf 12282355879) (lf 12282355879)) (lf 16040730823) (lf 3408175) (lf 95665968119854)) (node (lf 8781505959783715651726) (lf 2056403) (lf 3375485) (lf 1130493675550572552))) (node (node (node (lf 11208351879) (lf 1130534360702631992) (lf 11208351879) (lf 11208351879)) (lf 1548349) (lf 7315693645) (lf 109959619084355)) (node (node (lf 14429642887) (lf 936845488912203788) (lf 14429642887) (lf 14429642887)) (lf 44535120453641) (lf 16577667257) (lf 783720897457799212)) (node (node (lf 11879620745) (lf 936856481612562500) (lf 11879620745) (lf 11879620745)) (lf 53331750363153) (lf 3547567) (lf 98962489638964)) (node (lf 64324987412517) (lf 1585320401457348688) (lf 4496818192) (lf 1130485979237498892))) (node (node (node (lf 909820592747806859) (lf 1130533262130511942) (lf 909820592747806859) (lf 909820592747806859)) (lf 8523341871) (lf 16040943791) (lf 10939777108)) (node (node (lf 1548429) (lf 7674521155976508391444) (lf 1548429) (lf 1548429)) (lf 936859236700815496) (lf 3195139) (lf 7527172396562072010796)) (node (lf 11745452171) (lf 12544308438262509764628) (lf 3359067) (lf 918844280247222336)) (node (lf 9002839869819446395028) (lf 8929278100447367282850) (lf 918841538044854318) (lf 1130512368053829652))))))
set_option maxRecDepth 524288 in
private def p17605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x241c02380e9122e010c1f381b08087083c0d8401d922a22a4021801d009206c60ab8912803b010c21889151152247c2b48907036206cc4938425042a240400e806f020a23bc2728925080a11242cd85bb0a560aa422084391226248c08781a902750aa610a890100ca0a7416981571226043c48f82ef13fa24642ce859b0526101c2de85bb0ac213fc29582a902760324509421580ca247c4d38205042a244c0878533027906c62188569120e019414e891f0a2a144c0d885510b06244c2d08531021e10a409e820501c6001c22489fd0802101c15b891894230a4c15445698086247c0d88913085206cc4938a010a6714cc2a885a10ad211220d9c4df008506c652380439152010c0238045141e241a021c917146a010c52288a8808710c414e89151152247c28a81b30aa2010c0248047008a1684489890711de11040d882d30a92249c21289fc836710c414e8915123e145428985510b0616842988a1100ca06cc493842513ba27f4489844105a506ce48f843d147627f42118429124606cc48949fb821e04f2490c10f085228922b4c405143510c648d8431120e15a44898a431152012c50e85670b06167c49089fa943b28744544921923e27a4203891900722482521ca43123515a648d8569148f055c48a4431948e249c48d85691152012c14a891f0862159c2c1859f147e286e2728924836706cc2a4492b821e286c0d4892a948f246c26f856893f727ec5074569922e22a40258a350ad2154428a8a4581d6240408288ef01f627ee46d89fb144302b4037454980c6045410c854892430a6c48f842713d228342008a211241290e454804b0a2a15442b4c569123e16de21382bc87cf10a4087813d0a6615442d085b707cd290603282d2942328444544a3f880a27a251ec427140d28ee14e8065072e0b4a2cac049086616524dcc3d5137128e62068375096916962d985a4946f245c07589008a97173c2a58246946b241c519c91701d222a24e7c9cf123128b65168070946300bc038459593ba126c26385950a6528be2688220945b00bc07389008707014c1c189dc945713441cf4a2985360ada513c02d00e12896103813c94470ef41cc4a2186620ae250fc30906a1277608789dc88cb113c2324a1d8096276a1c1c3830a65286e21682bc8b2b15442db45638b7a16541f445058a0a158a50cc10f0092277621989dc942f0e0410280e2942b060412e45118a22158221ac10f086a04f2507c10511dd24ae2b38a0f02750e0e2a8856913b5080e4958913120e246c48b8207040614cc2a885b709b6249c1c1849b098d27fe4ff85329427026c0004a1181d2241a507c5830a6128362018448941728142244a098892281e15e8a05938a166a4e6c29d05e22732501c419139d25d614d89749403083c10149ff8aa2168422249fd85aa0bbc2248407123127ee00f801b11b510c62188383057d27e62c18512844710f402d82d28443088412882228ba300b42e84027821a009a101c10f040527de071800700e127d60878209027a275c22542038852013c09e41ff8406092c0ff49f385820e624f8c26504d61b924f7c309069d27b61e7808b137e118c0c589eb8b8e14e62d4853893d3109c22449e7883a04ca0a7c283050a053a4f2c281043524ae21384291255278e06080d08ba301d404b45b9822a152621f814e8427084c2e885b90a91278614d841d0571277e08b817b0031275602589d493bb082409e401180220ffa4edc435057b0a5415e45ad8b4e16b24ecc1d104b9143e2c9850e8a2316f428849d78b26166a4eac295057a01bc2b285bb0a1d274e1bb89d18b8a15d62dc8574939f0a6c17d89cd80660ada252c3ff09d612941e149cb848e154c2e7854a8b8309dc14445078b82141c2c383dc9393099427849c7879613ba153c293054d27162dd8564823b043408e49c380ae01c2250c4eb09412706149840705c60a9a250c4a10785009e0f08409004e047a1d5c3ab07b926b613b89ac937f09ac23184f4937b0f7c1d5c28d064f16342c7855a86470c8c1d58326937700f415945018002140427f432980f20ca404b49b987be26de27d89b587c21612292c5b90a4926ce204811c85e70a7417943e7898e0f9c22449b183b209724d7c1d1043926b6132828c935700f406849a98b76166a4d3c0c101c516be14d8113007e0062197c415065e0ae2282c5050b5d269619d83950785268e294859c9343107401f82b48a5316f429442f3871e0bcc169499f818200ec0fb80d0933b0f0c4cdc24f020526660918018932f0d0419f81be932b04540a74993815606fa4c8c57d07bd263e08a8441029d263622c8188931716f42b047218b0a15e62e785788a6f170c29b457d87c6161a2bdc58f0af91426284857a8b4709e413f872085230fa414885a28a8b15142dc85c49313045c08c825c930f05e40ce498592ee0a2228ec55b016e142e285851c9307048413681968a87079c2aa85c30a85260614f82a1078525fe1b5838892fb07444bdc17904da09724bcc0c701e125de1f185548e3709dc13a871a92eb106415b45938b7614aa2aec5d705121436286855c89fb13f42c983e88a8316a42a0453d8b9e14f22e6c12702d50f8e2e185c087c3173c2e642918b76164a147c5cd0b9e154a11cc29104720a3a1d3c3e3074e0f824b9c22d04ea0a3a4b8c30f0699) (ReplayFast.packedGroup 6 0x662452c26d046e048445289d694d31dfc04586f28b73017c2dc4a67807a27b2532c363056d298e0fc80cd13bd246e024891a92fb014c4be421582ba07f209dc215027529861b089ee94bf087c0d8457380a615ca08ec02b08220472008c013002124962088924940f281c2c74a39880e0a9a282c5051471297629c8558885b0b7c2164a5b853a0d32099c03b0265296602582be94af0a6c14e83008657109422442b1882a0be419582b087e30fc42394a55863a0b9c1534a53853a0d52528c46708da0ffa527c2a1053a0e6a526c3cb13c1292e26880e107390b1e26682c70906050c22145a986ca0b0405585a89493045c08a81b8948f036c06f8018826707dc0994a4582fe06fa521c3d307aa1e62520c309146e0cca51dc3a7016e147e28f8590946f10644ba8a291427024c0814967877a0e72107c20f06a9257e1b18a1e91a7257c46982db12cd0dee1b5837a937f098c5094133883604ca0e0c2cd06a906f60e08253037926461e48991137d28d6144828f851e13e2519c53d035528b608d8188944b05cc2b84a2186e20312507ca0f0b892876188807e87b30c941d883d8943711d450bc2bb06a9284e0b9818a94230f3c4df4a0f8aea0dea505c14913c9282600083e888d311bc23483fe93fb09e427c457b84d212cc27943898af60e224fbc1d103f927d64bb84f293db105451449e7930a13ca0a2c1450435278614489db92ee13d20f3c26903ce13ca4ebc12103f5242616583fe915715ac1ec454593d606220f3c54503cd229612b81989147131427c457b8af6175213dc5c70a9a0c92028c13f0371011e023827b00a60144451427b808e22ac02788a4808f011c024804b121106de02f81b6848f10a4024891b13f6073413d81af0a82091a206c375081901ce20e82f900e5128e25181da93ab00e415949cf88320ae24e0c18304b926ee00d8045144126ce20e89b2935310744d449b385f226a601f8a2893430e2c1e1498f8352246a4bec423141125d601e897480e700e4039492b868e0f0a207c1e3081d143e20882a6885f10bc00d80ad0a1d103e207811e857b0b6c15e459988221662216c42d003602cc4ea492783a2087a287c1a900de143c09d418f831e0972492c02903c2047a491c02b05b2047c4d189e892430154513491f806201c248ec2070279246e214813a836f06dc21dc43b1329246606c801883230a0c10f40778322114c03b450387ba140c2c3491781f607fa0c0c18107fd24561de83509227053c085445588aa01de03b8182920f0c5c4e0490186120cca477c5570471236e02789209153166c2e7c9c50861170e21382bd080e282a2dec205027916ee203813c8b1f10142244025804a163a206c40d142116d606b82be8b670a0c08545a9890a0d4a2d3c03300b601c22d2c1d3018911361848334889711341f2844a8b430c3403f459986320a9a2cbc595080e00a42ce898b1421165620384468b1f0c644e0458d877a0d3a23dc5a508f5160e22082d28b030ee41a7457f80ba27da2bbc42913e90aa621482a88ae710b4495457184d627b22b7c03f13c101ce14d80728adb08242ca455f821a26ca08fc10d023d0afe14a82be8277043c09d451f8abe147a2b5c58f0b19159e2c785768aa3163c2b840018b0600022a7c5830acd15362d4856e8a8f16a42b5451b8b52146a281c5c30a0512a62e184a8817f170c05f45338b8615b21dac5cf076914be2e785468a43169c2da43e98b320fa228bc59707d10ed62bf83b48a0716041da42478a9e091a254c54d048d02fe29080be8003140c000443580a610d20a7c115029d115e08989e68863014c4ed43e7853626ea197c29b065d0bce03282f286e713ac2544183822e060a099c11302650ace14d82b285730a6c15c432d89da115a169c29d05a5076e08c81da856b0a841b942b185360ad2111c29b0561080e21e8a3a8363019c4c741a185362682039c32d0569007600e891b0406014c218401d803a01cc0d8801d0342110414e805707ce0b4a039c01d00e606c617b891c80e701cc0d8891680e7244c14e801d0342015c28b822305a6249c21c892300e6283a28bc1a107cf0e3c48e4073803a068402b804d0352277429785b30a2e01c4016807311b504f6214810f042a04f20d0c01d120e14cc02c8551122e039c4808a31120e247400e82d505ee0f9c028891a8337066c12681a08ad30ee41a84561890a12622a8c01d02b614ce0d889071226013c2a882d5122e0074489804f0a66080a2a8c91d07cf241c2a8801d040614ac49383e7123e15842b2c425042a28022b0c01d02b6244a2a8c203120e245c00e82f70a67016c516452b85ee0a741c682228407080c48e451380660bf204fc4270a2626a44f4407380e6027a101c4e704051456140897c840710c409a891b003a247c48b851505aa0b6448c80330406240407389c3120d080e00e8a03124a247c27f82028a2b247c1f3891b084e2822218c91308620072289c10f052a14ac2b2813d142e0afa27fc02f138510c60ac891487cf007448f8401080e273a15bc309066d0aa64ee821593ae1122107c3bd074106ce184834c803b00740d8c4e712390076454891f003a0b9c48c829b123a0b8448d82d5036200f415b83eb1466241c1c78a40836328dc45440438b8615ca00ec91d122a22a448f8431003a0e041c6838f124e)) (q (ReplayFast.packedGroup 6 0x9e41464137827204dc5044abf83962afc0c34aff86c62bfc14e89ee95ff257c57ec4b9096e29fa57dca5105960d324e0c135035501f61e0807d061e270257cc36506052bde1b1835109020ffc528841906652bd6008899495e709b40968ace95e3023403f40578392015a577c2c306a5015e11b805704a609441368121130603ec0fc4a6386de132425b8a9891eb11a419683fe91e7018c53a48cb85b2232a458c1d104350fd61db810280af08dc0e4812102de2b6c1fa864d0ca2015c090826d11612366552810a916323d44c1825714c5227e44f88d9016623ca44ec3b906a902be44f889d015e22c256cc2c10699015e02b8ad895b70484538c26d15b5063e136818f032607bc5384aed84ba0f0403f41eb83d60972575c26d025a033c0fc48f5812223d2574c05701c5148e021852295cf001c0714ae5829606ea47ac26d01f6023454781f891c3238445980ad11e910ee02c843a95c7031c100414581ba0512570ca7501a603ca478c8f10b952b7e151837894f311bc53c43f587ea2b760e281790aa30a142a84acf8122065a566c0d5019202fa535c4d101c2087a1fac26d04ca04840e48add04f208dc556816f022a01641fa85cb0a1a26b41458603045a1c740e881470b3207e425b80cf019a11a44ef819887eb04540e48acd14d6265406780cd07ea00644ef8ace95bb0724090826d03ba06d411b8aad02de01640388adb812200bc4c1825703f12b3611881d10b3212ac27984f1079e0f3422c87a7012a2b3256cc05502152b5e04a8ad587a20ada569c58d073528de13a8a3695a300bc0fc4a81845a2a024c9c26509e5154624289928a7714ec1ad855090af0d8c42b4acf811a260a554caa9030d2a1e1368a8703f12b3609081c903352b2e25c812903fd2b2625b84e8958f0c2428ac3390a2a26a2562ca8b07352b0e09381f89583049c0ff4abf823607ea55ec2c106a50c8e1e887af0f6a118c045835b054a0c8a55cc48515712aee1db83bd06712ae6055895e956f04645474ab589da05f412e4ab384da04bc25c81fa8aa30a942a88322835b29bc0d64ab1954a257a557c4750931142e28580b894d709b40e4812114d52a3604a8a8c954b02a45524a6b83f207fc53584ab08b213c2556c1c90242059a4bdc1d312f52aae25c84e89537029c54d4a13819e284a554c11b03f1067e0cf8493032d28ce13b89ad02e628cc2a94597819a033c00c437586ea165a553c2b507852a960518018954708b43ba4aa1824207fa54fc257049a060254ec257049a07ea54dc0a10031294e14f8a52953307541b94a97879a1c1a282c50500512a562f885f307fd2a4e11686ee865b0c3c1964a8f83a60062546c3d1020505060a080a70379142e285855a95170ef41a64a8386160c340c141819312060412e4a7d83aa097252dca87040107a614f8a5a831f09b40f4818e80f701ec0c145ad896a16b428b4a2d879a1e9a4dfc4631505237613a89848a2b0d8415b41b58eca06d411b83c507761e6c13288dd08b213d42e385cb0a7214344d6828d0e7e090c13a8515038e1df4386813f0312046c0b348dd836a08dc3cd88dd0e1a24cc1e887ae9267099450885710b96090c478c50d051923763cd8a8b11492176141825c907314e44df468d8392048453581f88a2b09dc13a873f0a2a1df2345c2270471114e1de8332836b1e6c1328237036a11642298a7d09ea171c2e585390a1a26b4146873f048609d40e3877d03a204fc2cc8167145a1c320dac79b046e2a2c452870d04ca1a3c34582d5151a1df413a8973045a154c2aa85590aae14dc1f1851b0a4a28443d7826f06ce1ed41e684f509e6117423084ad10721a340fe81fb023606d439f8173030e215e04082b6836b071c41d8499126603ec14288dd04ba02bc0da88f08d1b229438681cb0d1a152c0b9873e907320e442b848d089621742ce84230ac51a360ea86910d1a071c547849900d211fc548c12902dd2a360e8879b046e2a2c452870d04ca1a44346826f03f6046c0948a930aaa26b4146873f04862a442b88a8c95271c343cd82650d221a3429b83e314221ebc1b38a910e7e05cc0c38081066e0f04186830b05062702548c1c7050204fc24c821d099611fa452c1c911492a3e07981d304a209bc348868d01a6042c04c80a1014e02d400c8081019e040a546c3670f5d2a2e1328a850b9614344d6828d0e7e09cc13a877d09aa074409f821c88a70994348868d097212dc54285cb0a1a26b4146873f04e609d43be81d1151213b4229826f04b92a261ff84cf02960872543c257033d2a162558a7d09e5133e26584cf07fd2a0e045818a950307443be4a7f88fa12041ff419183a2064253ec3cd0f6929ee090816e94f309b40e2812f02f20662526c2c1073d11fe23f848307fd28de116828692fb0b744be4a0d885228324ebc2651499248e2088922885f013421745c385b2170a4c7c419146d25fe1e9897e9147101419542bd80960af22ccc26d13ad160e024898e8047008c2cc40bf81ee02fa2bdc27d1145143e015850e881b0f342bd402980521032033c0670b05115e01f845693cb04fc4f248a387ae228a53bc263050d28de11183d1146d29d614280ab021529ce1ea83dc94e30eec08145b381c216ca537c3e109f613dc1d9820b0a9529b61ee89b5936a13e2028c28100a129ae12b824b0242) (ReplayFast.packedGroup 6 0x12ac0c681d104de0a0419184f686cf0a0408a8a49020a22c217ac05700f20744064864d0ca209bc140832309ee07f406780cd153600640bf805081930374505405780ae095c2a8807880af14d41378079019207f407e80fb090a015a0a6c55d09f5015e02b814d05360a7c14e86510be618c41168933125e24c449b866d05b20cd41b3865a829b09bc0fd811303fa03340678079153629140de88f30031032603c826f0a6a12e425b80c9090613840a686510c6208b449a414d86460ffc0c0864d0c5e08b441d40c9896e12e4255805709aa0324135814d0ca206363488b030cf9053613580790a6a045c137832307fe05340fc811b028203b428a814302e205fc0de844302da00640828071018a0bd41db849902061164040818c829b045c067814c81931bec06486ef0e0e09d413283cd13cd05360668a9b148a06f40a680188a6b0a1403c41bb82fe287208bc117022a06ea278c417108d063627889eb0319145613781cf0376050c1ff44f783a212e425b8a88864713b450a42b581ba24620e7c4eb14f900d601a803703fd02be057889f015a02c446f41b587a209bc5094079846e01e20d6c371078503b613780cf1585032654986fa810f098c14640838956031c1bd407d86a20d4c187890880f314540ee807902e609ac2b8807d0f3606d43d789ad04ee155429b83e3150a09ac4c68a81064501f628a807902e615c402b808304d6074405f826f050603240fe81fb019e033407e80fb01da02a4051807d010e16bc1b1833481db0a0c08580d301ba03b44af8487158d03b613f878d0f561e9c04389ad07ae0dac188855307c215e407640c98506074425584d5043e0874082811515fe1e3438087a6817f0a0c53540838a2a01e427b8082810f19a43368018810705cc2b8826b010e16fc05f826b0b7e09fc0b9857101061db4318862f0ef21dd43bd89ad079a0f441eb85530aaa13d41f0853708b213ec4c68a6508ea074c0498ab0810709fc0b9857104d6032404c808307a20d8c18481ad135a28cc2a9855514de14dc23a898d069a09640ea81d3056a24aa0d6c7930f2e03561eb84c50af60dac06b8388819309ac0b9810b0dc214d42a981390f1a0d8c4c689ef03a6038a05fc4ab09aa13cc1e687930cf21e9c3bc87b115fe08b426280d7020a243a043c1730ae209ac02b85d1010e18c43178a770ee9021e13f826b02e606b404c808306c6021c4d68a330aa61554537853708ea26340f4811914ed021e328864d14ed020e13f81730ae209ac3c686670cd61e9c29f89ad146608b41e681af0aaa1f8c23b83e30106021c27984b1095a04dc064836d01aa073c05f41ad84fe05cc2b8826b04de042c2f880d3135a154c2aa85570a5e06b41f1852508ea11dc4af86670cd61e9c11683cd0fc613cc0418087096212b438481cb0422152c07b81368e1325e40fe45d1895617443b687790e0327d44d645d189c213541378701020a0e7c1ce8a4f03620edc1df83711312236406781030126174401b816a8e0312ac2f889ad0aa615540d683e308ea13cc4af8a2c89ef145427b80788c070d8c4f745bf8b9616fc28681390ed913de0b9857109ee0424128826b02e6180c3b6862f0eea26b457f8a5d1319180e12a825104d605cc2df86030dc214d42a9898d02721e32370c3e1035a15ec23a895f0f55180e25584b70c0613ca2dfc5bf0b960f84286857b02721e5a301c3c5079a260433c8af70f4d13de0b9857104d6042413f85f1135a154c2aa83e107c613dc23a81ad0c6218bc3ba8afd14ed13de084825104de294c4af86690f4e0f3427984ab09ed17c63c686510c9a2bfc53b40798a2a09bc02b85f30be21c3413f807903a20a0c37d8a97135a07f43838553019e03341f0857911b22a9406980dd01c20064384831107ae0dac076c387143613ea03cc51500ae1c3413f85f10be61bbc37d8a97135a154c1f0857b0e1229dc30180570df626b42ab8525152617c42f980790dc2031c06780cd01fa2a9446c8a4701a60c4450e80ed04b601b41e18701072a0d942c646e180ae17c42f9826f03fa07fc12b81d30dc2049c55246e1821628740938a4680f309bc08080fb03fa07fc12c81d3006e2a9446c809700f20f0c1ca858d09160d52301c26f04a213de0fe80cf019a2a94129810701f6287400c82cd0c0612f426d84f7073611d41de81c08c07083c1d0848b0b19145613780570c02180c370873f04d61cec0e88729160a24cc13c828d03fa07ec39b87310aaa033c06683cd07a20f8c27a8459028a0064047830d0a291cee02b86e104d61ca449987310c02180c582873f0e3a09f4146855307c215ec39d8a7794c60c241b18a77090e2bea53bc3d104de299407d8b088a7f098c29f85410a6e15644df8aa314ed245e188835486471e9413280570e1a09bc14385550a6e14cc3f189bf064602043d7810306c62994533844c8fc714dc1378abf030e1f8c08d8916931b0f4413781fb1552046c4c68a64961307fc0fe8acb024e07540e98a7f1561038e03280e2955309bc04080fb15512bde184836306a211f457b4a9789561bec13289ad0aaa0f8c54b84f2828b0a0c0a24b0788b2299242ec1d110b92c1602b84ab16092afe29b8abf09512c1639486e10e7e1cdc1318b03827227d61e689f49603059c0b7805913292a0e541825c835b09fc29e81ac8273))) (q (q (ReplayFast.packedGroup 6 0x1752093c9b507bd018e11b816f024e2a440b6803504de018c26d84e1029e0e9453185b302ca122c529814108ce2334083820e82cb12642b0848108fa2bd20a7c06309c2136c137823702de049c548816d02ca00d41b283a3093215840a7830913de0bbc199414f89020d9401a83cb05720bfc15d829d058a29fc0a789131532073c069836908aa02bc1818a430d8e0f743908386860709941fc86ad0db609dc47b4063846e05bc0b28a910606049c0b680350652122c2428467069e0a7c1888afd00c62872194c23702ca05bc5488303006a294c24c88b3096e07dc194855104b6120a194c26f02de049c0b688cd05060ca2459ca5302de049c0b684e9028222ca498c3d513f905060a08285148a2872459c54911650c0e1b283050606295c24c856f068a11f457e83d1094a13a2031c06311652446188834e921f094412481fa919b042c0318a5308ce0d541e0830f0622060c4984467836216cc033444d87aa09e413189bc86930f5413c89bc85870e9c1938238836f139c4214035846e00d41a583490916121c13781b7036a0ccc1e8829b0586138457c8a40836f00d40828237091a0d2c245816d02de06dc2b781d1017e0bfc1d288b2842b09e44dc41e980da03ca0c7c2e712b900d608281090152028c01a8215092e07a40c7849304da24d455b8467089a07e2233c11303260a820c7c49304da138c49a818f156e0804226c0fb019a277c0cf421580c200d203dc07b12c60b6c4b4413985b2233203dc2e105ce256202fc265027100d602f803506c60c2413781b507a2028c05481e9156e01ec24c8337148203ec10a407b815206d40518ab7020a042405583d104de0d8c23389ed00f611344bb80fb077e03145528113121607e2020c6d306b21b3201ac05f020a08dc01a8497068205bc093804111650a861378597156e243a020c105074a136c27083a105420b0a01ac05f046e068408280a901560f2c0f48a4f006a12ac270804111a2244407489528083168c4c040358586049c0678035008126064c689f30d81168e1af835d0efe1e7c2d1826507aa0eaa197c3c9078e1b3a0d0c1a104460f9c20c81fe80bf017c0e48061824208dc0b7405f86ca017c17f8303053608dc2708061058702a45164061824e00f40ff405f80be071c1b2829d00c208dc16184e1065e06c42e68a2c865f138426d823703a20cbc0a885af84de07ea1fcc3d504f20eaa197c28304390b0e18282c105860a8c11b8061053a0414051810907f2293c0d884d30b9a05ac2748ab70b5e12ac0fb80c506d20cba2b3c27911e10cbe1e5832f13020f541ee85850b0e0f8402183e306ee264c2b349819302290c37e83dd04d615f42794981845a260438f4a4f821208dc0e8821f01da1354516432f865e0f541ee85850b0e16441f080430a1a0ddc11c85678f2215ec3b5432f865e0f741e98a430f6608e41bb85670ab50cbe2c38591008614341bb82390f29017e1b2823702da05bc02f8127065e0bfc181829b149d0cbe11b816f0252049c0b6805f02ca0d9424c829d068e0b0c1978a4f89c228b2197c29d060a0cbc2b7846714a212945644039807e00e2331c3c9078e198a524c3d514d924d60678091025a010454384e3007107560e981d49217138c10041d584b2075455348b3921622cc0748934945b028c50ec26f156e07f40fd81130b2d0cce1e883329437044c08a816a82cb044c0b24a1587de0fec23943f187d60fc24c6c35906be2632509c6c113eb0d743bf49f38e3623c20b2c11502c927ae20a822293cb0414062403984da00e401e8a5a931b1b0c353898184ee23c21c9c393125525e61e5899292ef09bc498c989151e0972194c26f02de05b409381b106aa0ee4194810288e311c41b18ad691e309944788992925f08b44eb491987c628421fcc26f07f201ec0e7472d86be0d74396490f820600641db80c492130ef41aa4903921622cc072890291f315ac1d348f787a60eaa472c06d06be0baa285c50b04710e161e98384917b23e445e80ad11c923ce13586de8187042c061825c91c708dc565421782462b3a061c21701850d0e1a5834305f9129e0ed825c8187030c25381da91bf0edc4f948b1882612ea44fc265045210343f1c9770b811eae1388a8c8cd700bc33541978076065a3bdc26104c61ba239dc1d70ccd1cc60708a748e1b0984146470984ca13d21ccc4c906de0e62380c4c9099a11a2370c371018a09641e144a5887a1292348c365074919b61ad80ba86f7032c1bd466b801e0342333c23513c90016002801501a1196e0488102831314dc25481df031118c61d684f48943128425d462f824a059a0a6c279029917ce26d84e106e517c625983cd0196079a0e1c1c302f202ac02845d1822604540b3421381ae084a2dfc1d7043d15c613a82790ef9147628e82388a7f14fc028455d881a1ed229fc25713c9084e13e84c5042615ea29ac2750515145647188bb015a23da10ac215040100360068ae7012d062e131818a8907071c1428551031a050c54f436791f623a405688d080f307f401d81fa801b0034001809680af015c0e3807885eb05fc04785a0837b0b04569418d8156063202bc23700ad063624281bc80af015c03c82f5031a0d9c0e880c9050209bc0fe80cf019a03f407d848313ca0414028825b1301120e00c8a9b02fe2bb20c6c36704ca) (ReplayFast.packedGroup 6 0x2cc3e0843109c221cc0b087db080a26a402982d505f20aa43e787dd12fa10dc3ec443182c21f4a0cac161032a1f3429687d2832b05840b681950862124c43f4431832a05840b6852d092622320cac0b3086214b4439841d02260a6c1dd84ed078212942018421112606544174431880602cc4398421105a06544558880832b27fc50c40b3808e05843e28829032a213c059885102da21cc21c885f10b210c4219452d85de26a2219c859116610ca059c85902c21f14414804905c205b451e84328037006c059806e88672834249885a832b20a40ca885110b205843e280490b85065642c88290226011c0b087c5009206544318433053a0b9c0b6852d0872217c2ca84318b36164c2c184308a5b101c21981610f8a0084149810f09da13ac08983ff082e106c42d88610a5a126c2ce85631316113c483885f091e214a0cac29d09da0f0427583bb04060e5c21e84a505aa134c2008205027a2162023c16109d6095412c821b008e1f144148859101a10a40ca88630aca173442785950b6a214421e84d3071a21522dac4290092166c2c989c50b6a10d22e6c1610f8a21642b2804909da0f041dd8113053610742528851147a05843e288590aca1f5c2e688608faf10a42c745cd89ae21522b2c2e705c2213c428843d10e506560b080470f8a20a440688591402164c2cd81950aca0b5417389a9109d15964518861026603943fe452d880e08261738448832b0824023885910522034500852d131605843e281950326216c3f282bf109e22cc20188290aca203215fc01b08062952023c047057e16ec1048047057e173422582d505d20b9c4d4849710d117362cd85931432202215fc1610faa1f043de8a010b26166c027842902c215dc22282d5080e22ba023c25904aa086c0b084eb008e0afc3ee843d09a60e343e942bf90120afc21e8816857f012414e84ed09d6044c43983ff08020afc2dd87d709a60e342e647d7923a20622e6c049123a204a2ddc0e910290afe27582bf112a134c1c6888a857f13ac173887510da0e34269404784b2095410d81610fae21cc02382db057e109e17082e710cd0afe0b088b50f99011e02382bf084e1f543e087c9040e16ea213c0e9057f13ac40a88191022203c21384d307020afc50285cc8faf05843eb87c1101303a440447d782c21f5c21b87dd102f03a440c47d78842058402384430fae081c3de881510220b8451e8816916f26a416d48b585aa05843ea82d9115f26a43e447d78fae22aa456c403088922ae26d887a8faf10844fd85930b36058440b88ab01d21f542e682dd088a1f2429587cf080600fc15887d69157058422580e90fa9205e3de881505c2163c26a88168a57222c17087d2841305b40b0c15f02c222ac104884305aa14ac4d4883f05b220f2104c8ad115605841df8209074222bc16a83a4915f0b544d488ae915b22b40b048b385aa26a2457c87b05b221b2456c2d50062270a455c15f1089082602d816105aa247a0b0c15f108a22ac0b0815f02aa08223f7c43d072e134a218c1050fdd08262c9825504b2209c41d88db101610c410e884d0412277421a804d107e1fb4421857f85ee0e3c2bf4431908627142958431107d22ae0af81550b36211441384290b1e212c2248407107a280c421487389da13ac089829b083a0ffa213c427085220b216dc87d10de0b6c3ea45d5880e101443945cd880e0b644f445a388521122282c1e50a0904ee214813a8adf29cc11ec3270a6906be146823d035d0a3e13c83d7051e017a0a0c3d5028227f2093c3d5024d084e0e682128aa323e42ad44b9881a12cc50744b784fe29220ddc2371559029605281ba813f014c04f448384de165c55b820088cf09f438c445584ea24ba217c3d5136e0f720fac38f03e90fe613c827704ea1c7a194c8c505c6235a182c26b09e50c0e21e84d285a7284434b42cf87820d420fac06505a5059622083fe80c7018c0b282e105ce24e20d0c8b705b222e20b2c93d05b62502030c94f05b62542006c00d03920184006412f897204ba0a7c039056504be097841e82730ffc0be88f4826301ec03ec8c50272235a031c8b5115a0b64457403587d60b4a006c035001a1244243835106a6294c4af830f0622018c27384e108e6285420b81ff121e042c032859680c700d40068063090e12441a8830f12be0d4c11b84730972105c274890f0406042a031c48709220d44188830f12be294c1a982c500c601f418284e108e6285420b859703fd01f620a847280c7121c2488351061e257c2738473082a0c12006c035046e018c246849712be0d441a983bd0262003426d84e1153201f453a838f074901f61a88311061e0d4c5298467143605ac2e6812907fe0b3c50e400d806a018c246895f046e125c0988165096e12e40a7835314ea019414284b9096e0d44188830f0772294c1378a1b00fa13dc2cb800d0205053e1a88311061e0f041de835314a6119c0c18a1b02d617341ff81f703da07d4167814f04b905960d083cb06a20c441a984e9097a080c0858a7504a20924139846700f2025c0b285a3149201020b2c96f12d6257447488fb11a224b4173842e82630d44188830f077a0d4c5298aef058a0c0c18284db09c22a640b2811307fe04c450e43038ade059425b84b907fe002415c416583fe033c50e414f8032041c06241419156)) (q (ReplayFast.packedGroup 6 0x19cc2468487053a0a6c10c866105fe0824034829b128e24ec1d3831d0b16146c05d85ec84330a7414d8359128a24ec16c893e84130d742f641ef88ea16141f081ee83ef09f44dc41f1853e0a6c1b18487066507be27d827904fe12142fe41a18042066201fc03f05b5065613283aa82cb0b844614161864e0a2a0a8c4e105f901be0a8806e826703d42928557051501860998061117d054e068810282a3194411782390aaa0f8c206867c8267068417082e7129104ae1348985081904a62a889ac81c708dc55040bd84fe10ba059c279149101f61ae83de80f701ec31d829d05360d9417e407b80160b54009807105360a7403d829d053601f2058c22d04ca08f41d3409f85ce232a039c9ad0cad01be2f480570c3d011602280b105d201ba02ec409088d011e273888a807f109c3e682d90f9100a6263844f08f616c2010c25b04aa09640b0803f02a2054c01082d5017a11040338873008e01743ea82e5110a00a4445405d85aa019c220825b04aa096417382e30fa600a43e7404785aa019c220825b04aa09643e4886f05d221a44368029932e07d41c68a5e804301740598113007e0214094812b0836105c2208047004201cc0a98151108a20ec4258847108200a417980e280cb16ec42c4029889616744c58029057e03a43fb80fb0fbd011e023802100e6017401f815310ce21a4427844101d2203c179886c808f008402e803f022610740428877136621ea010c073007e01740898021083602140a9885101d22044075899f0ffd0086039803f02a605440898047013e02f4220808510e61004095812900ca2114223859d1316008442780e9101d01964f180e300ca04cc42c884f10c20dd43fe4133907a213442587fb09361412071c9e30706215205ec05d016700fc0a8883e80430084483409f807e0544278805d007e0544089883f010b13b4275829d02c9011e01f815102a60174039842110e6011c02e803f02a213b41e083bb02260214212883f109a211c14e84170949021601f81511089011e042884f10de219c212887501d2203c1cb8046810b0f940108317054e262c2ce844b108901ce01f815102c21f0a02ec03f02a2058402e87c280cb0e44023405d807e054404f8844808f13ac21f821909a500fe023815d104e0584023815d0f86011c0ae884300ca164c2cd805d0852011c0ae84e500e602cc0428237007d02ce202884a810b2104174844680e7011c27280650b26166c02e842902ba1754104883c80cb0174023815d00e60ba41738843046e20f4420803f88ae00fc12d824f00c901ce023815d00ba01cc2148049021e20f420384e31096112401082930b3a167c4c589f9147200a403787fb007607bc06880bd0a02021407d87e080e70174023815d09da0f041dd81130536107403980b3094a213445184e3109502ce039883f147e212c20e84eb03e212ea039c8730092166c4e28073109210e42db883e80e7160c3f6859b138a107414d8429009227ec27683c10776044c082880b1402035c4268a59094a20fa032c0730562067202ec04702ba2112023c16104aa096402380b300ba01940b681f7043a065443e81f70392064c060813309d20e3c0714195816601744188065008e07dc44a8a190a6227e402482bb055221bc010819501d6200c08287f5015a0be607d87e8855301740b0816d03ee0aec439848d088507de26d888a832b058403782d5116d064e075880280cb01740b087d480bb02cc023816100ba01943e087c90326013408287ba832705840c987cd085213ac0ca859b0b2627744fd87dd040a1fba0cac407085211120c9c4070852058402982d905521f740c9858f09aa1f6a0c9c2d900a628f2032c065013f0b8422582e1009628f2032c05d02c205b405980470226019441580490852027c50c85930b3615dc1748869115a1254438409f90ce13ac43a8193072e10f4101840109a60b542de406585ce01944c5859d0895019602380b3013e019417381f7032a0be441a80290ff10be6173840709d6012409e820501d60e0c3ff8391060507de203802105ce0a9c18980470166027c03284ed022600ec06081f7009204f410280d10252048423982f910fe03ec15f87e685f313b41e083bb053a038c252838f112507de060803b09da0f041dd8113105a20dc14e84a502520342032c2e7080e095412c84bd084a0874224859d0b36262c2c98a19105a20d40328029105e1fe41c789a6813f0b9c20384eb08360be421284490b36164c50c84bb03ee027a17cc41b09da0f0427583bb02260be414e84a5032a07dc25d42f99102135c43d419581d6201a0c9c4ed07820eec43a8867053a129204fc0eb0ff10176059819508620be4216804707060304417819300ba1014448405d85c2168c2cf89f9013e26ec02e87f2832705840b6843310e6100c20287eb112e064c19883f08867065421882f9105e0b8445485a2885b107427584bb03ee0e0e075880085f3065421882e100960be41c184e110690e0e4398421140d0be6218819510e602cc0238383086e135c439842105f20b8421980eb10090be617088730842107401f80c1057226a417c842d110e22242b984050fe2017404f442d85c2173c2cd858f113210b450687eb0662225a1c1c19508620b84439842101660e0c270889b086722a42c7438385c20e0a218c19502c2) (ReplayFast.packedGroup 6 0x26fa0b0c16107b90ac60068056855309e413b86048483099446e84f281eb03d412085f0854f0f2c1ee42898ba20a2411b860f046a18a40e682270be2190a150c2650c16186413a83cb11ed0a262e88227046e08d414482a10c4218cc0e685f10cfd0a8613283d504f21744113828b0aa60f8427d84750ab615ac1e589d707be11641ab84988513186c2b880f50cf1090e12481028317171c2e585390a1a062c1218288845308a411c4259845e091e0e685f0847b09e407ac0e9081903ae03680f481d3172c286870c81cf039c453890d01d623fa073c0e7114203a448240e781ce039445d421d847a02e208bc1bf022e017210dc2c114c108360e88a0a84170d7c1d3420988c60782103c51f0171080e1e9818083c70dc406d839c802b0054007800a83c309944ed828c836f0f541e38507081906be160839a834b09e4386419388a210e40124181878e0f720bbc36b07a60e1a005c00b143905d600584828273002c09c415780160a8209ec00b0b2d04ee00582b4823b002c38040c1801613da042c00b14fd019e00588d880cb002c552405d80162a6a029c00b0301013e0058468809b002c23f404b8016133a024c00b148d00fe0058a508057002c4ef402580160ffa00cc00b0031006e00d803e80470f2c1ea8208803700ac012801b00460f0424b848d069900ae015805907820eec1df8a2714622672015c025004205ba013c3cd0971008e220806704b209540fa838d043e06c40fa8a748037008c024803f00360094010881d10aa1024015887b13d216742948027100225d4448840f003e0132015c025004600fc08a808500ce106427484d1040629d40d84023809200fc08a801b004a2154436804f010a008c2ce802b0406204c074804c8057008440e84090656224a011c021103a00ac204898b0a52143c08e811f0096008a027c021103a1024275887b124627a40ee80230b3a262c294850f023a12ec025c41308c62232024c03f0036012443682e700990126012801b007e21540248115009e021420a888d0096008440e82a70fa60cfc00f888f081e108c4d188ac809f21ec025852a80930124026c7d3009705644214049822a0b84173889110f606bc436403f804a008401f816a808f0f342b3403f807e015451889210776266a01fc03f092e1234167403f804a00840b3402390aa078c448401b908a0094023801b004205aa00dc7d500ca006c033838f1115006e42c87d5003600841278259004600fc4ba81fb135500fe0c9885880472164060819280371f5443e804b10de00fc075880305f2008440f801b092e221200dc0230a22006a023c025008e0564010881f10b220c44e18007005e00cc401886f124a149c2c9804915d2013c44a89dd00a6013443e87f50afe222a027c39111150126418825504b2081410e8435040621f2023c021103e009442c824f04b2205402381dd03f607e44ba886f02b210440158831009e047c293859313ba135444a40478042207c0128859008e0784401802f0cd601c2023c02502b2205442c825504b2086c4188207008b1d143a0829d0e8500b60178102804b06dc24b8047004a138c1584025804a13742738892804b011c0ab82a905b200942ce85a2804b0114016804702ae0b64214810f0a5200942b1404582ae0aa402482d90416089c11b86130be21962016c157057e0aa4023802d00920b64105820d0852089c24d84c10892166c27185930f7222643c3891b034a09944e58288804b055c15f82a9008e00b402482d9041608340128227004201140b4878704ca0a242a9855507c601740e4870280bb05d422e86310a95011621480210892166c2cf859313f2246c23b8177110e20843db801f023e157c0228267048d012601680470552055c15f802100ba20844198409009204f202ec02d008e0aa401082db009204ec02e84dd10490b6e0ab82d989ce20ba09dc423004201244fd85930b36228c02e84e310450176204813c805b009402382a902ae0afc01087c10fb21efc204802d0f7600843df842900ba166c2c984dd0fba280408287bc804b011c1548157057e00940b18021104e206c42487ed081200b60d4804d027500960b180550042209c420881b08520174038859d006600b44c5883d004a1f82154c047036e139c15442bf891a06da158c0210812101441142a982c60a9e3e982e91105055e0ab81b6853f24642aa429b89ce0e720d7c419010901ee247834e80eb002c0ce819900ea2662039c2cb041d01be12b824d03f1004e009806f11d20c5c473406f86360c744ae401392da23b418c8964801701bc009800b00e606bc2c383e300f6191c206861105360e8c038800c85370a6c1d24073853a09940d785850b2215e4286807312e608e414686090c6e089c11782730c4a074409f86830cce02fc4d780d30d1212f44bf429d84f20f540cac3cb032906be0d7829d053e0e9c1ab834c80fb0f5403e429b835e0a7414f8365069908f628f83da84330f2c18242098a0e13d20d0c25b034107c616e82e9118107be1e6836b019612e20d7c06f03e206bc1e482190c8106be0d7820907aa07bc1ef4219835e08240f884750cc608520d7c475041206bc0f885e1090a176413f83c9085d06be10483d5091607c423a829d053e0d7424285ff04fe13ec2e985d70a8214341a78099035e1902104c48b03e2)))) (q (q (q (ReplayFast.packedGroup 6 0xbec04e8357039e074c2a985550ab2156c29b804307c6146c2b5806b0e7a0f540c0873480d7016c1e883cb0e12116448082a314ca0204230845d12f212ac1f0830904ca09dc0b981870236043404483d509f613e40c0847508f2126c088895f0a2e03dc07c80990a4228cc05a806b098d02261e883cb0f6610340c080890ec5074e4d6805f0e79073e17d835d021f0a743d6406b80d6043a04ec09d08e20a74385409d80b60d741e5872f0f5a199413b89ad07aa159c16e855308160f8427d84f908f211dc232849b0521026e17d83cb013a24cc226809b15721eb204dc3cb089a026a04ec09d04ca0f2c56e83490e15027613283cb0692026e094873c81130ebc13781d515c60de2000c2fb0796000455c8add0f161be41ae8a1108c6022c2e385c90a9a15ac1ec40018e4e0bec1e58a430f3209fc000826b144a1e2c1e8809b06be1e0c04e874d0a0e022204ec3d1013a1164011409d86c60f2c48082ab085e11d40d989cd0019026e1e583df1372161c2c5847507c6146c4af84f50132116442b80b680031e6437c84710f16055c2c383e300021d34044c40d0f21000602d879904fe290c37c84710f16055c2c283e109f20f2c1ae89b908f211dc2c5851b0b0e0f8c021864903a608ec0e780b90176026c04e80890f2200044e3845f063a0ddc24e836d1411000602d849b0962145c1f485210002131c1b68acc83a7016c3cc827f07c213e437c84710f16192427a84f308be126c1f481cf017202ec04d809d01120c5400080f70f220db41da41cf80d20ac208bc1c502f209c41428a79039e2bcc02681bf022e03344bd81d3077e27920efc31115e1044602d83e104fe05cc2a584fb09f2061c088849f08f2077c2d642fd809e064a17dc6d90db60a7436342a9899a1324012429982fe045214bc2c106120d841a6429586e20062149c22f01e905361eb814c848b012408540e981d21c2211fc2c109f613e423a84bd0551080e0478093003103961cc82fd0556021202dc05b048a03941e5820307aa0a4c14c8295052e140c1ee858b0a8e0a742ef88e50c720e8c160887884070f541e58299052e140c11f82030c950bde0a3802485e724ac1d040e58bce015c30e80e50cf5091614982970d1e0f2c12286710bd60d7432a83a71266161c2c885f70a661434138831f064226b422c808104ce181a170c7e31421091602d86870d02091425986230caa06d417382e10bd50b9e1b880db019a1692170c68f05260a5417085590ab6151c2b588e5074e197c1ab82c100ca27ba170c9ad12e6181c31a805d0b650916340868f07960a4c14c83770aea171434789790ca9080e1e58299052e140c12283aa81cb0f34173405b80b60394101864501a6035c1e583d30c5a0a0c170861707a60a6414a83dd0b0a16442bc850d070a12f4345892685c309841178299052e058412285028407039414a829907a60e1c2848589054d039633d805b8406016c170864f047a187202dc20307ae0e041498295078e0bcc02d886b10ca0e9417b80e50f8d016e10182f3078e0f5c1c0829500b60e9443c803501ca1f4202dc20305e60f1c1eb829500b603961ee829305320a542c285870af2010c1c380e506f1016e02d887905f61f2a02dc2ef05e21f4201ac05b006a2732179c3c707ae0a6414b850284071a3c1e983cd05320a5417382f30406188c25e85850af20e1c06980d70c6a0a0c119892685e70a6414a83850e42080a170c0570bcd07a617081e885cf0a4c14c840d0966274a099c06d02650b6e0e880be855b0b041cd8ac515a60dbc1b88343010a0ab403242a994462b62150c37d07520dfa0cbc0fb032e0342144c1c9024a05ba125c1d1046203b40a28018832705e412581d70332099c01b801882eb103401385c9075e15ac0c04157879201f2004c00905b504f6004819280eb002403a413b801205d209cc0090271047600481568233002409e4115801204ea089c0090239030600480c0810b002404240678012019a032c00900c90176004805c809f0024027404d80120132025c009009501260048048807f002401f40258012009200cc0090031025e22c8aae80130024144401784d6284423185448013071c0e480090c9a00242fd80090bba00242f7848d0926125c512863f07a2046407f86530366240450f81091312006c1788643001a06dc3074009801217943008057135a186c2aa83e3081a19e2004c265092e124c24681150012044c00b81190202025c4af80ff062624040d982a90212262400d82d505820bc40b5800d044e08d415083cb02560b9c31582130ce90466249849715aa046417942f986ba0d2208cc493092e0be415482ff0232178a17fc3cb0926125c17c826505520a342aa83e315aa0bfc1ae8a11069217d217fc29d0cdd0be62ee85ef0bf6289456a863e85e70fec1fb83ef07fa17943008a95144a19a2173c65d0cde18cc184827515b223dc34242e18a4a23ba08cc265051a15541f1811902260f3420688f10bb612ac11b85ae85bb0f2c0f042db814e028400c813b0e750b660e3816d0062059a167c4cb03b2087a15fc3b705821604082839a84cf07144c3424f858228aa060c2330181027e171809e842708ac10941a1884622b200ac0070029062612781a0826f099c0c4410f821e04da060c2810181053e4f5814e8273021409c42b584d6) (ReplayFast.packedGroup 6 0x7dc25e847500720e3c08280bf019e089201cc2e714c609c409780730596028c03280a90742046404883f4805b0e8c00383cb005a16cc10086cb05621afc531817112e609d411684cd0ab609044eb856b095611641d38357025e06f401c80be840300b42d9800707960f5405983dd097a161c2c883e30a1a05c402f81758d8a10343574171874605c40be8271041e237c081417183c609c4085839f12ce047412982c903a6040c03f8118805b0e8c01680e1049d00b6003802d012a0e8c1e580b3097a0414526402d874609c417380a900ca074c01640b3949202cc13e86b6823b0edc1ce40958dae1ad406586d702ea1ad2008c21505e5001e08e8095000e0b9c0da81710f560f4453182010216094c19d85a10232081c16482d114520044235830b0671081e08e8007012a080417381b502e2042c19d825507a20c2410d89ef078628a41ab8abb08b2048411b83a7121e161c25583e3138d0806003811d036a0b9c032419f866a299c19b411d800e0b9c1388333023a03ec046809100ca067c18b410d846e0432096c207074d0476199800705ce09c415c811d025a067a0a7c271131e053a0cfc10b04a2138427381fc823b09c415c800706660b9c08e812d833e04b4032411d84e2040c1db839d07360ee4085825104a601fc10082cd02390806138812d15d6136410042b9800e0b9c0678065057107ae01081ea85730ccc00380cf02160cec15c80728677094411b8ab282cb234c04f816512ad0cce00382e7020a05f4138820f02060ee4150812d033d0cae13c82f384fe119a0cfc19f04ae242c03742a181be0124015807e841f033c05f417d811a083a003c471000d03de3ae822f047102fe06f80db0541001e07b8319000e0e8c00d8327074e1644286817d14ea054c26885b305e6019427380bf04ae0c52179c37103ae0bcc07e8a2082fb038456e815387f21c34057c9ad0e2d001e07b8271063202bc53a81530122001c193832b021205f408183b714960e7426684c909ba16e4087813882fb09c40488007003603f41f3803b033e095c0be833309a208d410f4333863e0ccc1cf84d50226107c1544333859624ac1a0836f009e04e420f84e312a50cae0a980af0655001e00382c1035e0edc14a81028657042c129831482a702bc0a9810101f60234195801b062e0cc6032837112560e6a18bc10b04a2288400c82cd062e0e6a195c2c1035e0dc4032831795a60c06245890882a702bc07b831904e2054c525839d035e0e6c1668071062e03f419384dd06020d04073432786be0d743cf4317803624ac26e8301863e22f20a9c3b706e2054a14ac9ab005e0c02057c105052a0244138802d015e040c18b849709220c0a18bc569057f12342438302815f041427f803b062e0724057402d85820d9415f802d15f10c861b7839c863f08b4117874486331d443ca823f819605d20cbc3a70a3e02ea07bc47101ed05c606f8105009200ac2d040f787960e040b880e1020a2b7407b8a7300fa16142c483e10a4a0a5404883d504fe13ec23a80d304e208fc0cb80c7020615a40918317839212440cd43158392085a14ac0df01b600ac18c422584e20d5444e83110206083e0488048832f03bc036874702ea1e020b8c3d502e2042c128825304aa09cc539820f0b0a0f8427d84f9097a072423a82cb059a09c40cb804f033a1264080808d06760f0c0488294832f0dbc2f9839c82e30c5418f8a730b0a0f8429e81c914ea01f413f83d509f212f427d84750212026418b83210122001c13883a1076e040c0cb817104ae2704112431781320c9c1658123042e0c0c5808257009e138c18b43278122001c13883a1076e0dbc081803b032e066c0b8804f1382110a18fc1c9070229d407b831502120c7c190c2cb060608d4167804e863f1344048800707aa09c41d083b707ba040c2c881970a1a095c34580be862b02a453a83d500ca0dc418a8a7300fa161413f83e109f212f40f183a107460d1c1a0801b00e20f0c07e84e701ce0c6e1af89f4862b0dc41c0831501ee0b041a381d700360f0c07e80c48633036c138804901a2023408183b900fd083e1ea8a730b0a0f8427d820f09f10be6495839b09b60bca07bc2f901ed0c5e1b78372862b0e8425e80b286070244091819a842f09c410b41d3811a074a107c4bd08ea083a039ca63025e13342408072825f013c0978138805310ac4bc8709093600a217fc74b0e92083c16082bb0e8e0a94472407d87961c3c392807d0e450ad63c4840d0e9103de1e580f7056a1d6207bc27907aa0604059842f0b0e164421583e30a1a26b4388826509e613d44b984b1095a116c2fc80f685f30f2c130827907aa08bc0b0423f874608fa15ac26505f101f6206857d00f90ac636b86bf048e1ad2156c6bb0d62091e1158246847f0d9411f42a18092077e01581de801f0d941564003801e000c06840eb8542148c07542ab81ea166a148c2630755074e0488018839f05fc064800a826f0c7405d4111846204840e8885d00de0514575817b019a0062087c1c90c5d0436090816a81f313ac4d840f7898e148407b405b80b60fa207bc05b0a2d03d602d84fc813b05ec08a409b82e60ad2044c06d0cd90006000808905f501ae1f1870900d62722044c79700ae1d8411780f50f6101ae1d6813680030bec000809b06ba01ac55c810e80d7)) (q (ReplayFast.packedGroup 6 0x89c0e3815e80a7298c25e828515c201a403686f3038e08dc1d182c7155605bc42a84e903da014a0afc0ab02bb0a140df8a4504ae03b412241558d96022c04a41538e62004a0a5c28113b102f64c886f081670d641ae8698812b0f2404a40ad94221a7a01cca110dc5004e0098039001e01041ea80ad0166001c05e4041864e0102096c02b041d0446138811080730c4c01c412983e607aa08ec007000100d6178803481ff0bc42d340e788321282061c263031502f605e835f0d360cbc14840bd8f3a1bfc1e382908073003c009835d06b202b400386a500721a6205bc27704f21ab2059c27704f21cca056c013001e0c6c3618013001e0d64509403984ee00e200bca110dd9004e1c08017000e02b41e58013040a02cc05b83d5042a05041ef857d005102de39989330dc502ce34986a7010e1ab2056c129002d02564c88a1108c60ec413d40178796001c00b83d507be161c1f1809513220c143c484b3002602443a44095800e1bdc009823f01221b9200bc0170d95021e1ea899080e7098c51b403988c60b72019c277010d00c613185c0805b0994170401d8dbe022c39140178e561bf4512878e8027004c007c2c1001d004e00b8013005a00c4054800d003a01c42dc815b02aa00bc0ff84e1020a0e7a018c02d002e004c018820706021632018c00d01be007403884ff0062056c2a4843b03fe0d542708a22805b004c00b81b1059a007611b806e802f00b400b800f8746003c57c4017800e00e41ab801701320f2c1d3858707c600740394017805a00e424583570036004c003835512120c441878033040e060c069810701b6037c1e5806f132a0fcc1f583a703b6088c2c3825d07c6097c00b8073812a0ac40ba405592e61a52008c3d5002213ea00bc3a70b22143405985890a4a161c1f183cb003a0ac403e82f3085e069c00b806901e603bc01184f303ca1d2423186e4802f05bc031811b0efe005c3794039805a001c02a8099020a081c1e583bd069a11d400e803880ab00b4009834f06a61634240820701be2654037803389ba139c511402d806602640164033859a0b040d8801300de00cc1e583570026089c26e84e700aa0ab404a83a704fe0f542c380ad00e50156160801b059a015408080fb144e269448140ad84ca058202ac357074e1624292822711c201a451880f301a6042c08e824280670b3416081b1002601bc02a8351061e001c00982c1093211cc1f683cb0622060c48a801b044e139c019825f128602b415c8095029e15bc360403389ba139c01981e3020e129a02ac2cd058206c40098475067e0f2c01c805500df059c48f816c80ab0ae4273894280730ab405e80948027004c24b848d092600e4531800d02be056402a806f12e20d340a58025077a0c444718207005e0122037c23714c60b041658071005e238c037832d004900e60098099092e1234082802d1516081a016c00705820f2c016801d8572007451d812d00da29a200ec3cb05620c7c1e582b10a16147414b806d01161c0a009c01304920944246849706a60b3455e801d001a08dc0af8ad100e100761e5801d005b0ab404a83d507ba161c2c883e30a1a26b40ba401d891a125c1a983cb122a004c083803304e6092416681b10ad22af41c082b9003a136c27083a70b1616442a3850d01660ac417f802d01f6039a016c10307ce28c428a802d007208ac10040b382a60c6200ec39d097a049c18c831f12a5004e246849706a60b2c1668351061e2af40098a63001a0094038802f11c5004e003848d092e0d44187831103060d4c1838abd0436124c009801c8067137414d40138796097c0d8810b048a03fc1c78397016613a42558013055a025413f83d507561adc35786c50196073411581e680270f2c15c82c900d200cc00983d5069206a410e401380260a5a059c3cb044e058c16482ad012a09fc1ea83dd02c202ca00ec25d0396001c0d8810b0186036c1c784a309d2089c0b1815d003a025414e86af036e1b1200ec3cb057200741648081030a0f541ef858b0b22146c28680b7047206a603e82f3085e06a4496418585720f2c14b831907f2054c13289bd0aaa15641d985330a3612a41928089030a1c0a164c36705730d741af831b0e5a1d4c3ce889f0ee10ac61328348829305e40a442ad8d5208fc3504225824229ec538816700b2002c046822483b3074c07d8a20829713342214149829209740ec814b05f9075e08580db048a0c441504075809e075c03a407f82f601fa14bc7a9047e1d720b4c12502d1093e01989ce844b048454e898281cf0e3c1668a2701cd086e1e08ad90035083e00c81d300fd081e1d084db073508063b58769054a1d9a0dec3b708a5003e1b28513001d05c622c826d0d19053e35c83590d7504be1848363069902fe1d180be81cb08b42b740bf86c60b040728296815b0d7c1ac80ac801f0d94160800f0092028c48840ad855a1b3a01cc9611252230c2b6894a805b23ac46a80ad11f9001e0038039012a0a74003803907aa11c41e586c3005a1b041ac83df0167161c039c3e302e900e6016800708e200e436586d30d9a0d641d385910a1a02444b986be80730a74048802d08e2053c00383cb0d8a1b0436182a506b202cc03984bd12ba00e4006849709220c0c4e1409184660b6a039c00708e200b40a786c30d820d641e586b70166) (ReplayFast.packedGroup 6 0x31c07d836b00f900ce1b1806500ea257c4f7846d027900560358071002a0a7438b401580220f2c11981d101220004014858700860f8c019897908b212ac0398279028a09bc0da83d1002a002c39c89f704060c341b580c700fb2b7c19c407387a60652035c07104ee00441e589ad05ba156c22c856b005201cc000809107a201aa038c3f900e209941e588f70022000416e8459036a0b9c1b1807587a20c240328a65069e0b341014073879629ca038c071053a1d12038c22d04ea09941e589d70a6a09042a9855b07c215ac1e58029023a01c438b83d503021c4a038c2750796004401483d1000201c437583d503021b9a038c40b08b2117403583d509f624c40c08479093612d42d5861501e901ae35a80bf14ca1d5c040806d06be065a034c06b0aa9016e095870680ab0ca44684053839a08bc2a1870c809b118c50888390b8d012e1e78277041100ce1e5870880270f5413e84c500260ea4524401187960042009c57b01ae014a008c0110026012c02687ad005209942c3859107c614344bc8a3709561ddc141805504de08cc0e8802b13ee01e40fd8705025200cc0e7873280ab004407b404d853a012e008878f009609bc0088013000200a42c2858707c2010c1f1857b0c7a1da40e8823305061e2402686f504d60c1401184ab081612b422e89f703f6031c094807900aa073c391405586d600a42c3804306f2162429285850af212dc25e84c3124e016c069854f02ee0af4077404b8022004c00080290b0e0f8c15a4041838e050c0c6403989660dea015c26d050608cc0e889f700f207ec55a8ab30252012c015402987a60f7200bc2770e1900460098011002e00a41ae8001074e0f4c2c8850d008200e411c822d017901460bf814a80730024020801100520d741d385910a1a161c1f18017135a00e2020c0110052005c0208add06ba0e9c2c8850d047208b44d6871e8083070c13880110052004c000835d074e1644286858700860f2400b8041135a013439c4041802200a41ae83a70b22143400b8041045e02ba020c01100520d741614029802e00441e480130052010417d83d307ba1644286869f00e61afa020c3c900a2010400086bf07a608b406b83dd02c216142c4823b0a5e149410880f3026a01a4086405180820c7c1e482fb07a6058413086b48053005c00883c9002600a417d83d307ba161c1f180ac80530f2413882fb07a60f742c3804300521b5c026c1d1046204840fc80830b3100a617d83c907a60f742c383e3009a1ad4130802909e9013617d83c907a60f742c8850d0d6a02dc386404184ea1afa015c09d032100a622c8086802f0a74008c3c90026000452180110d960d741ed85890a4a161c1f189910dfa005c01580290edd00ae06b8237039229ec1128069095603bc27780c702e1007655a8ab3022206ec27582f6802f1d440f78794802301041378013000200ac0ab858507c215ec2c383e30022290c00b828303a208cc00e83230192030403c81fd03f60154005401d86ba0f240ab858507c215ec2c383e3002e15e400e827f096e10bc25e819101a603644c8847503a21bdc0bb82bb01da092c03289168083004c000802b0022290c1ae804d0081002611a81c7027e0b640048051053214fa00ec35d003a025436f404d86ba26440f786f680832644372402b8022004c52183c907ba161c1f182d28023004c52180110056045c11b81c9037629ec11281b115b6093c02c807106ca0542015c011005309c411981d115d62acc1418ab50096064406e80d9005621741e08105025900460098001012e055c2c283e10af601043a08add02ae161c1f183c904d213cc257802308be116c313858b0a8e146c2c283e106ba1c64195801108f203d40e4859b005206841b2876700da04dc176404184e20a0c0208179038a021c07c846f009e013457240418026000404b807d00260f24000809702ae1614141857904e209fc25b842f097a11d4050874b046a072402081050152088410f82cf028e095c03a404183920a0c138810b01a6037406c817703a60aec020849106a502860098001012e0f240ab84b7097a09fc2c383e304d213cc11a81c9095600a434884e8812f0f2404b86af022e1a8c13f8a49097a131435b823303a20a0c4938aeb01ba036408a806503bd025e0f786c4810f07140bc828304e2099c0c4808d029209740dc80a70325014e2628388808306740cd825702f6048c08a821e805316142c383e107c613ec04b84f4802700a4020826502a6021c00983cb14ea16a406983ab07aa1ddc1168052810f09e413a877680ab05fc09440538da607a43cf404180521b0c00980410b520c6a020c02900261cc43b4878f07aa0f2c00386f507be07dc2c3847507c60c1425582b505ce010405080a700ba046411b8ac0808308dc0e3815c805300a400980530b520102029c053002600a4043826306ba0f24398800f01ca053a014c05500a624cc0148013000e014c39880b10de100a602a805302ae1644286858707c60f240a082150026068c1c08973005101560298013000e1cc402a869f0d7e118c22a405587920f541ef85870b220f8c2868a1100a9014e029835906ba003c3604087800e16a405940538026054c029808702a9014e00386ed0dfa001c34b83c907aa0f7c2c4852503ee09f423a81270dee08fc372826f00a6))) (q (q (ReplayFast.packedGroup 6 0x15c01a835700da000c1a085b302160fe41248103010202ec28d85590519004600a802d000a003c03a837106de0ef40018915069a0194165839307160e540098011003f09c432d4011813201b402b8499002200e407384e9044e08d428583f906b6013405880cb0191004607f815902c628bc08d80110121004e22c89eb021a22c402b84e90072089c0b1823512860fe4048835b008600c4058400586c60f44184800f0036004c0d683c308fa12041b7803f004a047c01940038076089c013800505060a141398255002a000c063802d003e014c02680050506005401d8285005e06c41658003004e28c412982510392047410b836f099203440f184e506e5007e18483d106c6007c0cf404d80ae00d4099403d817e032404d8094807700141428283005e06c401680150006009c03781c904e6031c2468091002601340298035026600461168010805f00540018027146200141418285018e042430183e700a6027c24b8062804f001400a82c10746041c103837100e100160078005002a01d2002c027000a00f401782d5003600e401d813080b702c4064823d010500ee1a0810b01fa2692013c3a300360e8c00280c7002a009c2d9810b01a60e3c01d805b016a018407280f10a4a155c114403b807600f40178097014b139c0b74097892e027a02bc08f018602dc0458096804f03f4013405380b602d406b80e50e3609842598052804f015c013406180b608bc05a40278746001401d803d005e031c0168015014a0da4057836300ea018405380270185018603680cf014202f4041822f09660a9403084e51191033e13c82650266089c24b816e815f00f4017809f00eb016c05a80d7047a01d2052c105040d001600a800513c6044c12280fd014a0be41d1801a814b005408989e3035e006c198409181da02fa016c0f5002a008e057829301990056011801701ea0054079873101f208b40038a7501be00b4048817d013a098c14f828a8123005c079826f02060f14132828b0aaa0f8c27a8a1108b2099c04e402d81f6029408c4023802e03dc06780cd01ea0b9c137809101f208b453183cd048212ac01681030102038c01181b5006500b606683cd01ea024407c822d048212ac07b83d101e600b4071809c819f03d407b80cf019a0f34132809101f225cc2aa83e309ea1164116824109560b9c531803301e600b4452809c823f0abc0de411d827207240b4411b929a254c17189548117022c231853b0135036e053806981b6091c061403184ee05cc0348030822f07bc061409f822e059404f81f0822f059408b82e505ae233a08bc8c705be256a08ac2791469044e1b880d0822304542df801881db03b41238072821b044c190804e800f001c2b840f9800e1af207bc0070d5503d600386c881e7001c36840ef800e19da076c0070e390396003877281b7001c3b640d9800e1df206bc0070f41033600386d48193001c3d340c5800e1de2061c0070f2502fe0038736817b001c3da40b7800e1e3205ac0070f0902ce00386e88163001c3ad40af800e1aca056c0070ebd029e003874e8143001c3b2409d800e1a7204bc0070df502560038706811f001c3944087800e1e6a041c0070f5d01f600386dc80ef001c39f4075800e1e9202dc0070ea9015e1a389a080ab001c2ae8764809b001c37d878d144a1ca2021c00700b61ba201cc055007225ac172896280730ba40c74035800e1dea014c4630116030c5084023800e1b24368804d0d39005e00380568023001c3ba8a250ddd001e0088ab9002e001c1e5807504c208bc011801700ee001a009c36303660b340094017802e0f54153801707aa09fc2c283e109f611d400883d108e2257c054801300520002009c12f06c60f44184821b035a0b2c1e1820306de004a014c01707aa09fc2c283e109f611d4008812f12be026400385910a1a06941e583630b0e0f8c021853d03ba0e041098039047e09a427a86f708b205cc48081ab08ae00d409a823502d5005e03e8007047e0f2c3ca80170ab615ac10580290f46003c3d9407d800e08fc36b4077847e1ce203ac007047e1c9201cc0390ed500761e6801c80730f3401c4073800e1c52038c29501a101ae06d82a080470f54011405d8966159a011c27902c1007e0d68202803b12cc20689d106fd005614282e7036a017417a8244802700fc532400d86c62402003c00d002a1c3c39580110796001c000801300521c642c3828303a208cc02183e3003e09b400e401f8466074414183cb0dbe23cc10c80230956116413783d113ee01c40358724800f001c4798363004611640da82e700e900360068015002211c4357875100221b941b1817304fe18341e889f1079601cc3a68029085e292401185870b1611d423b8479097e116423085370a36257c07a82b70132149c0408187016a007c08f407386c60c241ea80bf0e8e006c036835f085e0f0c10e847501322452006c015002201cc0da807d04fe00441e5842f08ea0f440da826f06120d8c041895f025e075406681030212041406283bf04ba01dc48080ff0019020e032895e80e700440da8073000201f653182e7006501ce3658471079600a42c383e30dfa05cc135830509ea12ac22c858b0a8e161c29b83d1036a0c241b1890114ca0a8c040808f030e046c09d80a9069e0aec16288e50f0d01c61e08a8280d7) (ReplayFast.packedGroup 5 0xa401880c908b20f444af8a650152028c0498014801f01a400b806904b2003c05e401781b208f4062401585060442009c017001703d403e80cd001612ac023400b81ea01f413c800b01ee005400980cd046609bc01589f7013a03f407d83cd0096078458380f280170054009823303a209bc1408323018201e400a8013046609bc0e881fb0042014400580dd0419005601180f4802703d407c8265045a09d4143855307c201f42bd8006802302cc50880b0801f084c003c0030001001620182ab0341000e00a802d000a003c55c807514ea037c2428add0e6202ac14280030082071c0df818d148a093412d80490022001c44e810313aa289c01b80a50261001e4d281f5072e0f14080800702b62382003c4e90956036c003822d045e0112003c035000e279a008c48506a615a42b081f5020627ac5138038800b003c001802d002a00140088013077201d4013801b059a0d2c00e810b02020944129807f14420c5400c401d8022003c0098015005a001403a802700360d2c1dc817d057e01aa00dc3b7003605f4083810503ae160424784890605006e23e839b0742137c26882a9021e10ec144401380221204002800f000600b400a8075004e09c400f8103056605f4009801b003a0f0c1b78085009e049420f401d88fa0ef41a2833d07360e8404f84df0552289c02c810e8037000c138810302fa006c1de83450736135c1d0401b8026000c1388103011a007c00a81ad003a1284032801904a611bc20d82cd00f60662009c00304e2040c12a83c10039004600780130036004200ec003003e05f43708066802700540168005001e01d403683b9003a004c05680a101620994152835b00be00942ac80b90a8e026450b82ea8027001400e83c50026032402e80828027001400a802d001e01d400e822f04c201b41e283b900260d6c01780bf13c226b428580250ab20264044854706aa0c7415d82ea805f032c15284b301d5007600a800f00ea029c06180b701960a9400e40138026023c13f8086804f015c017801384f209dc03b4011800a003c016801500220f0c009802701c201d402b83f9005f00bc03980ad0162022c059402f80ae1c341178555009a14dc065803c804f0014016800f002a00bc040807500ae009c044805a805f00b4002800f0006005408182490216026403a806d00ae009c05c835b00b5004e188800304e2007c0818049040e0b341a381d904a20912008c003077a0dc4008801304e2007c08180650382074a009c357005a001400a800f00ea01b402b80270172026448483950025009e01a80258a36156428c83e3051a09e402a4013800a00b400a800f00ea)) (q (ReplayFast.packedGroup 2 0x28405683cd04ca09e411a81e1051a159c22c85530aaa12ac1f083e30006000414783d7097a13ec2748475074a0d9424c81c900220034177812e800b001c08b800f00160a4c00380bd045e09e4077826107ae05340048235022a11d421580bf097a12fc23b8015012a0724238893701920f3c00280e8802b) (q (ReplayFast.packedGroup 1 0x2b413283cd046a00241e881e1051a159c05884590aa612ac49983e1000602cc00081c9051e0f5c25e84fb09d211d41d28365093100260098005014e) (ReplayFast.packedGroup 0 0x98005014202b4000804501aa001a000c00b0026001405380a104f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17605 : (runProg 6 (evenMask 217) (s17605,get4 s17605 0) p17605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h24 h44 h62 h64 h72 h76 h80 h84 h96 h103 h106 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s17605 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6208 u44 44),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1358,Z2522,(R Z4402 u112 112)⟩,⟨⟨Z247,Z6596,Z247,Z247⟩,(R u93 Z1590 93),(R u120 (R u103 Z2819 103) 120),(R (R Z4671 u106 106) u127 127)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z7207,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,(R Z1868 u116 116),Z3320,(R Z5468 u112 112)⟩,⟨(R u93 Z1083 93),Z2189,Z3735,(R (R Z5710 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6388,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1410,Z2575,(R Z4466 u127 127)⟩,⟨⟨(R u79 Z340 79),Z6756,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2927 113),(R Z4813 u72 72)⟩,⟨⟨(R u84 Z920 84),Z7541,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1946,Z3403,(R Z5532 u96 96)⟩,⟨Z1147,(R Z2241 u111 111),Z3800,(R (R Z5769 u106 106) u112 112)⟩⟩,⟨⟨⟨Z87,(R Z6464 u24 24),Z87,Z87⟩,(R u29 Z1473 29),(R u113 Z2617 113),(R Z4520 u96 96)⟩,⟨⟨(R u65 Z434 65),Z6839,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u103 Z1796 103),Z3012,(R (R Z4849 u72 72) u96 96)⟩,⟨⟨(R u84 Z968 84),(R (R Z7654 u24 24) u116 116),(R u84 Z968 84),(R u84 Z968 84)⟩,(R u103 Z2010 103),Z3540,(R Z5587 u96 96)⟩,⟨Z1199,(R u109 Z2325 109),Z3874,Z5980⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6524,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1501 29),(R u62 Z2752 62),(R Z4588 u127 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z6975 u24 24) u44 44),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1828,(R u128 (R u124 Z3090 124) 128),(R Z5426 u112 112)⟩,⟨⟨(R u84 Z1029 84),Z7745,(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u103 Z2057 103),Z3633,(R Z5638 u112 112)⟩,⟨Z1321,(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z4016 u72 72),(R Z6056 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6244,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1369,(R u49 Z2526 49),(R Z4420 u127 127)⟩,⟨⟨Z260,Z6620,Z260,Z260⟩,(R (R Z1628 u24 24) u64 64),(R u120 Z2869 120),(R Z4692 u127 127)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z7323,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,(R u109 (R u103 Z1899 103) 109),Z3333,(R Z5494 u112 112)⟩,⟨(R Z1117 u24 24),(R Z2212 u44 44),Z3760,(R (R Z5718 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6408,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1414,(R u49 Z2579 49),(R Z4470 u96 96)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z6798,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,Z1736,Z2942,(R (R Z4819 u72 72) u106 106)⟩,⟨⟨(R u84 Z924 84),Z7589,(R u84 Z924 84),(R u84 Z924 84)⟩,Z1954,Z3489,(R (R Z5537 u96 96) u112 112)⟩,⟨Z1167,(R u45 Z2298 45),Z3830,(R (R Z5801 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6480 u24 24),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u93 Z1484 93),(R (R Z2652 u20 20) u60 60),(R Z4529 u96 96)⟩,⟨⟨(R u12 Z463 12),Z6845,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1800,(R u124 Z3028 124),(R (R (R Z4854 u72 72) u96 96) u112 112)⟩,⟨⟨Z979,Z7688,Z979,Z979⟩,(R u103 Z2019 103),Z3575,(R Z5599 u96 96)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R u45 Z2331 45),Z3878,Z5992⟩⟩,⟨⟨⟨Z141,Z6540,Z141,Z141⟩,(R u62 (R u29 Z1507 29) 62),(R u120 Z2764 120),(R Z4602 u112 112)⟩,⟨⟨(R u12 Z573 12),(R Z7009 u44 44),(R u12 Z573 12),(R u12 Z573 12)⟩,Z1837,(R u124 (R Z3102 u116 116) 124),(R Z5438 u112 112)⟩,⟨⟨(R (R u84 Z1038 84) u116 116),(R (R Z7776 u44 44) u116 116),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,Z2083,Z3651,(R Z5654 u96 96)⟩,⟨Z1335,(R u49 Z2505 49),(R (R Z4032 u72 72) u112 112),(R Z6080 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6260,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1381,(R u49 Z2532 49),(R Z4428 u96 96)⟩,⟨⟨(R u78 Z290 78),(R Z6644 u44 44),(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u128 (R u120 Z2880 120) 128),(R (R Z4708 u112 112) u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7370 u44 44),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 (R u103 Z1912 103) 109),Z3352,Z5512⟩,⟨Z1131,Z2225,Z3764,(R (R Z5732 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6428 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1441 84),(R u49 Z2589 49),(R Z4496 u112 112)⟩,⟨⟨Z360,(R Z6821 u24 24),Z360,Z360⟩,(R Z1759 u106 106),(R u62 Z2963 62),(R Z4829 u72 72)⟩,⟨⟨Z929,(R Z7634 u24 24),Z929,Z929⟩,Z1969,Z3505,(R Z5554 u112 112)⟩,⟨Z1180,(R u45 Z2303 45),Z3853,(R (R Z5838 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6500,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1489 93),(R u113 Z2708 113),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z6856 u44 44),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1811,(R u124 Z3035 124),(R (R Z4871 u72 72) u112 112)⟩,⟨⟨(R u84 Z1016 84),(R Z7699 u116 116),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R (R u103 Z2027 103) u111 111),Z3613,(R (R Z5607 u96 96) u127 127)⟩,⟨(R u93 Z1281 93),(R u109 (R u78 Z2364 78) 109),Z3883,(R Z6001 u44 44)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6552,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u93 (R u78 Z1534 78) 93),(R u120 Z2776 120),(R Z4619 u127 127)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z7107 u24 24),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z1848,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z5453 u127 127)⟩,⟨Z1042,(R u109 Z2122 109),Z3677,Z5663⟩,⟨Z1348,(R u113 Z2511 113),(R Z4350 u112 112),Z6140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6288,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1406,(R u113 Z2556 113),Z4446⟩,⟨⟨Z300,Z6692,Z300,Z300⟩,(R u49 (R u1 Z1679 1) 49),(R u120 (R Z2889 u116 116) 120),(R Z4803 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7523,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1937,Z3393,(R Z5521 u96 96)⟩,⟨Z1143,(R Z2236 u111 111),Z3773,(R (R Z5742 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6449 u24 24),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 Z1468 29),(R u113 Z2613 113),(R Z4515 u96 96)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6830,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R Z1763 u106 106),(R u124 Z2987 124),(R Z4839 u72 72)⟩,⟨⟨Z954,(R Z7643 u24 24),Z954,Z954⟩,Z1975,Z3531,(R (R Z5571 u106 106) u127 127)⟩,⟨Z1195,(R u109 Z2315 109),Z3861,Z5942⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6512 u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1495 93),Z2734,(R Z4563 u106 106)⟩,⟨⟨(R u79 Z550 79),(R Z6889 u24 24),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1821,(R u124 Z3082 124),(R (R Z4889 u72 72) u112 112)⟩,⟨⟨(R u84 Z1021 84),(R Z7734 u44 44),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2041,Z3617,(R Z5618 u106 106)⟩,⟨(R u93 Z1293 93),(R (R Z2456 u44 44) u64 64),(R Z3996 u72 72),Z6016⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6573 u44 44),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1557 29),Z2805,(R (R Z4654 u106 106) u112 112)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z7121 u44 44),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1855,(R (R Z3234 u61 61) u64 64),(R Z5458 u96 96)⟩,⟨(R u93 Z1070 93),(R Z2158 u44 44),Z3716,(R (R Z5688 u106 106) u112 112)⟩,⟨Z1354,(R u113 Z2515 113),Z4373,Z6184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6212 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1359,(R u49 Z2523 49),(R Z4404 u112 112)⟩,⟨⟨Z250,(R Z6604 u44 44),Z250,Z250⟩,(R u93 (R u79 Z1591 79) 93),(R u120 Z2820 120),(R (R Z4672 u106 106) u127 127)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z7231 u24 24) u44 44),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,(R Z1869 u116 116),Z3325,(R Z5472 u127 127)⟩,⟨Z1091,Z2209,Z3756,(R Z5711 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6392,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1411,(R u49 Z2576 49),(R Z4467 u127 127)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z6766,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,Z1712,(R u113 Z2928 113),(R (R Z4815 u72 72) u96 96)⟩,⟨⟨(R u84 Z921 84),Z7542,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1947,Z3433,(R Z5533 u96 96)⟩,⟨Z1148,(R u124 Z2276 124),Z3810,(R (R Z5773 u106 106) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z6468 u24 24) u44 44),Z88,Z88⟩,(R u29 Z1474 29),(R Z2626 u116 116),(R (R Z4526 u96 96) u106 106)⟩,⟨⟨(R u65 Z446 65),Z6840,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u103 Z1797 103),Z3016,(R (R Z4850 u72 72) u96 96)⟩,⟨⟨(R u84 Z969 84),(R (R Z7660 u24 24) u44 44),(R u84 Z969 84),(R u84 Z969 84)⟩,(R u103 Z2013 103),Z3564,(R Z5593 u112 112)⟩,⟨(R u84 Z1228 84),(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3875,(R Z5984 u24 24)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6528,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1502 29),(R u62 Z2754 62),(R Z4596 u106 106)⟩,⟨⟨(R Z562 u76 76),Z6984,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1830,(R u128 (R u124 Z3091 124) 128),(R Z5430 u127 127)⟩,⟨⟨(R u84 Z1032 84),(R (R Z7748 u44 44) u116 116),(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R u120 (R u103 Z2059 103) 120),Z3639,(R Z5642 u127 127)⟩,⟨Z1322,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z4022 u72 72) u106 106),Z6057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6248 u24 24),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1375,(R u49 Z2527 49),Z4422⟩,⟨⟨Z263,(R (R Z6632 u44 44) u116 116),Z263,Z263⟩,(R (R Z1629 u16 16) u64 64),(R u128 (R u120 Z2874 120) 128),(R (R Z4705 u112 112) u127 127)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z7336 u24 24) u44 44),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,(R u109 Z1905 109),Z3337,(R Z5498 u127 127)⟩,⟨(R Z1119 u24 24),Z2217,Z3761,(R Z5719 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6412,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u12 Z1416 12),(R u49 Z2586 49),(R Z4486 u106 106)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z6809,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,Z1750,Z2946,(R (R Z4821 u72 72) u112 112)⟩,⟨⟨(R u84 Z925 84),Z7597,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1962,Z3498,(R (R Z5541 u96 96) u127 127)⟩,⟨(R Z1169 u24 24),(R u45 Z2299 45),Z3842,(R Z5802 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6484 u24 24),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1485 93),(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4531 u96 96)⟩,⟨⟨(R u12 Z475 12),Z6848,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u103 Z1808 103),(R u124 Z3029 124),(R (R (R Z4858 u72 72) u96 96) u127 127)⟩,⟨⟨Z980,Z7689,Z980,Z980⟩,(R u103 Z2022 103),Z3589,(R (R Z5601 u96 96) u106 106)⟩,⟨Z1254,(R u62 (R u45 Z2332 45) 62),Z3879,Z5993⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z6541 u44 44),(R u12 Z152 12),(R u12 Z152 12)⟩,(R u62 (R u29 Z1509 29) 62),Z2770,(R Z4603 u112 112)⟩,⟨⟨(R u12 Z579 12),Z7014,(R u12 Z579 12),(R u12 Z579 12)⟩,(R Z1840 u44 44),(R u109 (R u93 Z3150 93) 109),(R Z5442 u127 127)⟩,⟨⟨(R (R u84 Z1039 84) u116 116),(R (R Z7797 u44 44) u116 116),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,(R u45 Z2084 45),Z3656,(R (R Z5656 u96 96) u106 106)⟩,⟨Z1341,(R u113 Z2506 113),(R (R Z4047 u72 72) u127 127),Z6092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6268 u44 44),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1383,(R u113 Z2553 113),Z4431⟩,⟨⟨(R u78 Z291 78),(R Z6648 u44 44),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u49 (R u1 Z1669 1) 49),(R u128 (R u120 Z2881 120) 128),(R Z4799 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7493,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1924,Z3357,(R Z5514 u106 106)⟩,⟨Z1133,Z2229,Z3765,(R (R (R Z5733 u96 96) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6436,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u124 Z1443 124),(R u49 Z2590 49),(R Z4510 u127 127)⟩,⟨⟨Z366,(R (R Z6822 u24 24) u44 44),Z366,Z366⟩,(R Z1760 u106 106),(R u62 Z2965 62),(R (R Z4833 u72 72) u112 112)⟩,⟨⟨Z934,(R Z7635 u24 24),Z934,Z934⟩,Z1971,Z3506,(R Z5558 u127 127)⟩,⟨Z1181,(R u45 Z2305 45),Z3854,(R (R Z5842 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6504,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u93 Z1490 93),(R u113 Z2714 113),(R (R Z4550 u96 96) u127 127)⟩,⟨⟨Z512,(R Z6857 u116 116),Z512,Z512⟩,Z1815,(R Z3051 u127 127),(R (R Z4875 u72 72) u127 127)⟩,⟨⟨(R u84 Z1017 84),(R Z7705 u44 44),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R u103 Z2028 103) u111 111),Z3614,Z5608⟩,⟨(R u93 Z1286 93),(R u45 Z2383 45),Z3884,(R Z6004 u44 44)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6560,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1553,(R Z2785 u126 126),(R Z4620 u127 127)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z7110 u24 24),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z1849,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z5454 u96 96)⟩,⟨(R u29 Z1044 29),(R Z2133 u106 106),Z3708,(R Z5667 u112 112)⟩,⟨Z1350,(R u113 Z2512 113),(R Z4352 u112 112),(R Z6144 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6356 u24 24),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1407,(R u113 Z2557 113),(R Z4450 u112 112)⟩,⟨⟨Z303,Z6704,Z303,Z303⟩,(R u113 (R u65 Z1695 65) 113),(R u49 Z2895 49),(R Z4804 u72 72)⟩,⟨⟨Z883,Z7531,Z883,Z883⟩,Z1940,Z3395,Z5522⟩,⟨Z1144,(R Z2237 u111 111),Z3793,(R (R (R Z5746 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6452 u24 24),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1469 29),(R u113 Z2614 113),(R Z4516 u96 96)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z6831,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1765,(R (R Z2997 u106 106) u126 126),(R Z4840 u72 72)⟩,⟨⟨(R Z959 u20 20),(R Z7644 u24 24),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u103 Z2004 103),Z3533,(R Z5572 u112 112)⟩,⟨Z1196,(R u109 Z2316 109),Z3866,Z5960⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6516,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1497 93),(R u62 Z2742 62),(R Z4572 u112 112)⟩,⟨⟨(R u79 Z551 79),Z6951,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1822,(R u128 (R u124 Z3084 124) 128),(R (R Z4893 u72 72) u127 127)⟩,⟨⟨(R u84 Z1023 84),(R Z7735 u116 116),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z2043,Z3618,(R Z5620 u112 112)⟩,⟨Z1304,(R (R Z2457 u16 16) u44 44),(R Z3998 u72 72),Z6020⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6576 u44 44),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1564 29),(R (R Z2810 u39 39) u56 56),(R (R Z4655 u106 106) u112 112)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z7145 u44 44),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z1859,(R (R Z3235 u61 61) u64 64),(R (R Z5459 u96 96) u112 112)⟩,⟨(R u93 Z1076 93),(R Z2159 u44 44),Z3719,(R Z5693 u112 112)⟩,⟨Z1355,(R u113 Z2517 113),(R Z4378 u96 96),(R Z6188 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6224,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1360,(R u49 Z2524 49),(R Z4418 u127 127)⟩,⟨⟨Z251,(R Z6608 u116 116),Z251,Z251⟩,(R u93 (R u79 Z1593 79) 93),(R u120 (R u103 Z2823 103) 120),(R Z4690 u127 127)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z7240,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,(R Z1870 u116 116),Z3326,(R Z5480 u127 127)⟩,⟨Z1102,(R Z2210 u44 44),Z3758,(R (R Z5712 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6396,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1412,(R u49 Z2577 49),(R Z4468 u127 127)⟩,⟨⟨(R u103 Z342 103),Z6770,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1723,(R u113 Z2933 113),(R Z4816 u72 72)⟩,⟨⟨(R u84 Z922 84),Z7543,(R u84 Z922 84),(R u84 Z922 84)⟩,Z1948,Z3434,(R (R Z5535 u96 96) u106 106)⟩,⟨Z1161,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3821,(R (R Z5782 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6472 u24 24) u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u29 Z1475 29),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4527 u96 96) u106 106)⟩,⟨⟨(R Z455 u77 77),(R Z6841 u44 44),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u103 Z1798 103),Z3018,(R (R (R Z4852 u72 72) u96 96) u106 106)⟩,⟨⟨(R u84 Z970 84),(R (R Z7661 u24 24) u116 116),(R u84 Z970 84),(R u84 Z970 84)⟩,(R u103 Z2015 103),Z3566,(R Z5597 u127 127)⟩,⟨(R u120 Z1231 120),Z2329,Z3876,Z5988⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6533,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u62 (R u29 Z1504 29) 62),(R Z2757 u56 56),Z4597⟩,⟨⟨(R u12 Z567 12),(R Z6985 u44 44),(R u12 Z567 12),(R u12 Z567 12)⟩,Z1831,(R u124 Z3094 124),(R Z5432 u96 96)⟩,⟨⟨(R u84 Z1036 84),(R Z7749 u44 44),(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R u120 (R u103 Z2062 103) 120),Z3642,(R (R Z5646 u112 112) u127 127)⟩,⟨Z1323,(R u49 Z2490 49),(R (R Z4030 u72 72) u112 112),Z6060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6252,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1378,(R u49 Z2530 49),(R Z4425 u96 96)⟩,⟨⟨(R u78 Z281 78),(R Z6636 u44 44),(R u78 Z281 78),(R u78 Z281 78)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u128 (R u120 Z2875 120) 128),(R (R Z4706 u112 112) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7345,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z1906 109),Z3339,(R (R Z5502 u112 112) u127 127)⟩,⟨Z1120,Z2223,Z3762,(R (R Z5720 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6416,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u12 Z1419 12),(R u49 Z2587 49),(R Z4487 u106 106)⟩,⟨⟨Z354,(R Z6819 u24 24),Z354,Z354⟩,Z1754,(R u62 Z2952 62),(R (R Z4825 u72 72) u127 127)⟩,⟨⟨Z926,(R Z7605 u44 44),Z926,Z926⟩,Z1963,Z3500,Z5542⟩,⟨(R Z1170 u24 24),(R u45 Z2301 45),Z3847,(R Z5806 u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6488 u24 24),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1486 93),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨(R u78 Z491 78),(R Z6849 u44 44),(R u78 Z491 78),(R u78 Z491 78)⟩,(R u103 Z1809 103),(R u124 Z3033 124),(R (R Z4867 u72 72) u127 127)⟩,⟨⟨Z981,(R Z7690 u44 44),Z981,Z981⟩,(R (R u103 Z2024 103) u111 111),Z3591,(R Z5602 u96 96)⟩,⟨(R u29 Z1255 29),(R u62 (R u45 Z2335 45) 62),Z3880,Z5996⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z6544 u44 44),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u93 Z1531 93),(R u120 Z2772 120),(R Z4604 u112 112)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z7017 u44 44),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R Z1844 u44 44),(R u109 (R u93 Z3151 93) 109),(R Z5443 u96 96)⟩,⟨⟨(R (R u84 Z1040 84) u116 116),(R Z7798 u44 44),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,(R u45 Z2090 45),Z3672,(R (R Z5658 u96 96) u112 112)⟩,⟨Z1342,(R u113 Z2508 113),(R (R Z4048 u72 72) u127 127),(R Z6124 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6272 u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1394,(R u113 Z2554 113),(R Z4441 u106 106)⟩,⟨⟨(R u78 Z293 78),(R Z6668 u116 116),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u49 (R u1 Z1675 1) 49),(R u120 Z2882 120),(R Z4801 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7504 u24 24),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1934,Z3359,(R Z5516 u112 112)⟩,⟨Z1134,Z2230,Z3767,(R (R (R Z5737 u96 96) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6440,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u124 (R u84 Z1448 84) 124),(R u49 Z2591 49),(R Z4511 u127 127)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z6823 u24 24) u116 116),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1761,(R Z2970 u60 60),(R (R Z4837 u72 72) u127 127)⟩,⟨⟨Z936,(R (R Z7636 u24 24) u44 44),Z936,Z936⟩,Z1972,Z3527,(R Z5566 u106 106)⟩,⟨Z1190,(R (R u45 Z2312 45) u61 61),Z3855,(R (R (R Z5846 u106 106) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6508 u44 44),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1492 93),(R u113 Z2720 113),(R (R Z4551 u96 96) u127 127)⟩,⟨⟨(R u12 Z515 12),Z6861,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1818,(R u128 (R u124 Z3079 124) 128),(R (R (R Z4884 u72 72) u106 106) u112 112)⟩,⟨⟨(R u84 Z1018 84),(R (R Z7712 u44 44) u116 116),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R (R u103 Z2029 103) u111 111),Z3615,(R Z5612 u112 112)⟩,⟨(R u93 Z1287 93),(R u45 Z2385 45),Z3885,(R Z6008 u116 116)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6564,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1554 29),Z2787,(R Z4650 u106 106)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z7111 u24 24) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z1851,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z5455 u96 96)⟩,⟨(R u29 Z1051 29),Z2156,Z3710,(R Z5675 u112 112)⟩,⟨Z1351,(R u113 Z2513 113),(R Z4366 u127 127),(R Z6148 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6376 u44 44),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1408,(R u113 Z2558 113),(R Z4451 u112 112)⟩,⟨⟨Z306,(R Z6719 u24 24),Z306,Z306⟩,(R u113 (R u65 Z1701 65) 113),(R u49 Z2907 49),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨(R Z906 u20 20),(R Z7539 u44 44),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1943,Z3397,(R Z5527 u112 112)⟩,⟨Z1145,(R Z2238 u111 111),Z3794,(R Z5754 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6456 u24 24),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u29 Z1470 29),(R u113 Z2615 113),(R Z4517 u96 96)⟩,⟨⟨Z406,(R Z6832 u44 44),Z406,Z406⟩,(R Z1788 u39 39),Z2999,(R (R Z4844 u72 72) u112 112)⟩,⟨⟨(R Z960 u20 20),(R (R Z7646 u24 24) u116 116),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u103 Z2006 103),Z3536,(R Z5576 u127 127)⟩,⟨Z1197,(R u109 Z2322 109),Z3868,Z5968⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6517,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 (R Z1499 u77 77) 93),(R u62 Z2743 62),(R Z4586 u127 127)⟩,⟨⟨(R u79 Z555 79),(R Z6971 u24 24),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1824,(R u128 (R u124 Z3085 124) 128),(R (R (R Z4897 u72 72) u112 112) u127 127)⟩,⟨⟨(R u84 Z1026 84),(R Z7741 u44 44),(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z2045,Z3619,(R Z5624 u127 127)⟩,⟨Z1307,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z4006 u72 72) u96 96),Z6024⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6580 u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1566 29),(R u120 (R u103 Z2816 103) 120),(R (R Z4656 u106 106) u112 112)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z7150,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,(R Z1865 u116 116),Z3318,(R (R Z5463 u96 96) u127 127)⟩,⟨(R u93 Z1077 93),(R Z2160 u44 44),Z3722,(R (R Z5701 u112 112) u127 127)⟩,⟨Z1356,(R u113 Z2519 113),(R Z4380 u96 96),Z6192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6228,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1368,(R u49 Z2525 49),(R Z4419 u127 127)⟩,⟨⟨Z259,Z6616,Z259,Z259⟩,(R (R Z1627 u16 16) u24 24),(R u128 (R u120 Z2868 120) 128),(R Z4691 u127 127)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z7312,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,Z1871,Z3331,(R (R Z5489 u106 106) u112 112)⟩,⟨(R Z1116 u24 24),(R Z2211 u44 44),Z3759,(R (R Z5716 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6404 u24 24),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1413,(R u49 Z2578 49),(R Z4469 u96 96)⟩,⟨⟨(R u79 Z343 79),Z6771,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1735,(R u113 Z2934 113),(R Z4817 u72 72)⟩,⟨⟨(R u84 Z923 84),Z7544,(R u84 Z923 84),(R u84 Z923 84)⟩,Z1950,Z3488,(R Z5536 u96 96)⟩,⟨Z1164,(R u45 Z2297 45),Z3823,(R (R Z5797 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6476 u24 24),(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u29 Z1483 29) u61 61),(R (R Z2651 u20 20) u56 56),(R (R Z4528 u96 96) u106 106)⟩,⟨⟨Z459,(R Z6842 u116 116),Z459,Z459⟩,Z1799,(R Z3023 u60 60),(R (R Z4853 u72 72) u96 96)⟩,⟨⟨(R u84 Z971 84),(R Z7662 u24 24),(R u84 Z971 84),(R u84 Z971 84)⟩,(R u103 Z2016 103),Z3572,(R Z5598 u96 96)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R u45 Z2330 45),Z3877,Z5989⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6536,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1505 29),(R u120 Z2763 120),(R Z4601 u112 112)⟩,⟨⟨(R u12 Z568 12),(R Z6994 u44 44),(R u12 Z568 12),(R u12 Z568 12)⟩,Z1834,(R u128 (R u124 Z3097 124) 128),(R Z5436 u106 106)⟩,⟨⟨(R (R u84 Z1037 84) u116 116),(R Z7770 u116 116),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,(R u120 Z2068 120),Z3649,(R Z5653 u96 96)⟩,⟨Z1330,(R u49 Z2492 49),(R (R Z4031 u72 72) u112 112),Z6068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6256,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1380,(R u49 Z2531 49),(R Z4426 u96 96)⟩,⟨⟨(R u78 Z282 78),(R Z6640 u44 44),(R u78 Z282 78),(R u78 Z282 78)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u120 Z2876 120),(R (R Z4707 u112 112) u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7351,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 (R u103 Z1911 103) 109),Z3351,(R Z5510 u96 96)⟩,⟨Z1122,Z2224,Z3763,(R (R Z5724 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6424 u44 44),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u12 Z1425 12),(R u49 Z2588 49),(R Z4494 u112 112)⟩,⟨⟨Z357,(R Z6820 u24 24),Z357,Z357⟩,Z1757,(R u62 Z2953 62),(R (R Z4827 u72 72) u96 96)⟩,⟨⟨Z927,(R Z7633 u24 24),Z927,Z927⟩,Z1967,Z3501,Z5553⟩,⟨(R Z1172 u24 24),(R u45 Z2302 45),Z3848,(R (R Z5810 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6496,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1488 93),(R u49 Z2682 49),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨(R u78 Z502 78),(R Z6850 u116 116),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u103 Z1810 103),(R u124 Z3034 124),(R (R Z4869 u72 72) u106 106)⟩,⟨⟨Z988,(R Z7691 u116 116),Z988,Z988⟩,(R (R u103 Z2025 103) u111 111),Z3594,(R (R Z5603 u96 96) u112 112)⟩,⟨(R u29 Z1266 29),(R u62 (R u45 Z2337 45) 62),Z3881,Z6000⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6548 u116 116),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u93 (R u78 Z1532 78) 93),(R u120 Z2773 120),(R Z4618 u127 127)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z7087,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1846,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z5449 u112 112)⟩,⟨⟨(R (R u84 Z1041 84) u116 116),(R Z7799 u44 44),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,(R u109 Z2121 109),Z3675,(R (R Z5662 u96 96) u127 127)⟩,⟨Z1347,(R u113 Z2510 113),(R Z4326 u96 96),Z6128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6284,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1402,(R u113 Z2555 113),(R Z4443 u106 106)⟩,⟨⟨(R Z296 u72 72),Z6680,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u49 (R u1 Z1678 1) 49),(R u128 (R u120 Z2886 120) 128),(R (R Z4802 u72 72) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7514,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1936,Z3385,(R Z5520 u127 127)⟩,⟨Z1142,Z2235,Z3771,(R (R Z5738 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6444,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u124 (R u84 Z1454 84) 124),(R u113 Z2612 113),(R Z4512 u127 127)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z6829,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R Z1762 u106 106),(R u124 Z2976 124),(R (R Z4838 u72 72) u96 96)⟩,⟨⟨Z953,(R (R Z7637 u24 24) u116 116),Z953,Z953⟩,Z1974,Z3528,(R (R Z5567 u106 106) u112 112)⟩,⟨Z1193,(R u109 Z2314 109),Z3857,Z5938⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6509 u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1493 93),Z2731,(R (R Z4552 u96 96) u127 127)⟩,⟨⟨(R u12 Z522 12),(R (R Z6863 u44 44) u116 116),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1819,(R u124 Z3081 124),(R (R (R Z4888 u72 72) u106 106) u127 127)⟩,⟨⟨(R u84 Z1020 84),Z7733,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z2030,Z3616,(R Z5616 u127 127)⟩,⟨(R u93 Z1292 93),(R u45 Z2394 45),Z3886,Z6012⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6572,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1555 29),Z2802,(R (R Z4653 u106 106) u112 112)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z7120,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1853,(R (R Z3233 u61 61) u64 64),(R (R Z5457 u96 96) u106 106)⟩,⟨(R u29 Z1057 29),(R Z2157 u44 44),Z3713,(R Z5679 u127 127)⟩,⟨Z1353,(R u113 Z2514 113),(R Z4367 u127 127),Z6172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6380 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1409,(R Z2574 u116 116),(R Z4452 u112 112)⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R Z6736 u24 24),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,(R u113 (R u65 Z1704 65) 113),(R u49 Z2908 49),(R (R Z4812 u72 72) u127 127)⟩,⟨⟨(R Z907 u20 20),(R Z7540 u116 116),(R Z907 u20 20),(R Z907 u20 20)⟩,Z1945,Z3399,(R Z5531 u127 127)⟩,⟨Z1146,(R Z2240 u111 111),Z3799,(R Z5760 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6460 u24 24),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1471 29),(R u113 Z2616 113),(R Z4518 u96 96)⟩,⟨⟨Z429,(R Z6833 u116 116),Z429,Z429⟩,Z1789,Z3011,(R (R Z4848 u72 72) u127 127)⟩,⟨⟨(R u84 Z967 84),(R Z7652 u24 24),(R u84 Z967 84),(R u84 Z967 84)⟩,(R u103 Z2009 103),Z3538,(R (R Z5580 u112 112) u127 127)⟩,⟨Z1198,(R u109 Z2323 109),Z3873,Z5976⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6520,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1500,(R u62 Z2751 62),(R Z4587 u127 127)⟩,⟨⟨(R u79 Z556 79),(R Z6974 u24 24),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1825,(R u124 Z3088 124),(R Z5420 u96 96)⟩,⟨⟨(R u84 Z1027 84),(R Z7742 u116 116),(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z2048,Z3620,(R (R Z5633 u106 106) u112 112)⟩,⟨Z1316,(R (R Z2459 u16 16) u64 64),(R (R Z4007 u72 72) u96 96),Z6040⟩⟩,⟨⟨⟨(R Z244 u77 77),Z6584,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u29 Z1568 29),(R u120 Z2817 120),(R (R Z4670 u106 106) u127 127)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z7180,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,(R Z1867 u116 116),Z3319,Z5464⟩,⟨(R u93 Z1082 93),(R Z2162 u44 44),Z3733,(R Z5708 u96 96)⟩,⟨Z1357,(R u113 Z2521 113),Z4388,Z6200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17605 ok17605)
