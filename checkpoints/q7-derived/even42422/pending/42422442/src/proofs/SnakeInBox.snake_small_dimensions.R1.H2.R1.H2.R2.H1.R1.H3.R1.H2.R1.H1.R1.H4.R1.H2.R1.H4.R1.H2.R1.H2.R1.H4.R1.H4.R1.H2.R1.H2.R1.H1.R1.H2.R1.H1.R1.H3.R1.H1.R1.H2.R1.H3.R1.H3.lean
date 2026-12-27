import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s34838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 8781623039076013375510) (lf 57349)) (node (lf 15772000427) (lf 864777994168942608) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 1008893184392675358) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 138004547862576) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 1335312) (lf 140751984590880) (lf 11476787339)) (node (lf 12282405043) (lf 94568200896536) (lf 12282405043) (lf 12282405043)) (node (lf 12396716463577138528272) (lf 8855355988668131672116) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 131957436268718) (lf 1130538762775740532) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 810731505810817156) (lf 15033720928) (lf 9076861023945032040484) (lf 810731505810817156)) (node (lf 4362543129) (lf 9298113859841822457880) (lf 4362543129) (lf 4362543129)) (node (lf 123709622493337) (lf 891797947766325260) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986913369) (lf 675618012652552206) (lf 7986913369) (lf 7986913369))) (node (node (lf 999886538786652302) (lf 1008911880586788928) (lf 9076861034940148318264) (lf 999886538786652302)) (node (lf 12953575583) (lf 138551351017536) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 137999849668640) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244303) (lf 8560027921910960783380) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3391835) (lf 972867685371379744) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 1080958476085461008) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053954476615417994) (lf 819749695953223724) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 1130538758749208632) (lf 7449976939) (lf 7449976939))) (node (node (lf 112161729912964) (lf 10939383824) (lf 7305658340891777351716) (lf 112161729912964)) (node (lf 134702591025331) (lf 7084261376612771282968) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632900) (lf 954863182198456374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363561) (lf 882782497342226444) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615582834835) (lf 1080953531370700830) (lf 1153055656166457382) (lf 100615582834835)) (node (lf 516147) (lf 98967589650476) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 738668406630473742) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 140747018076174) (lf 2056427) (lf 2056427))) (node (node (lf 87046201075363972919787536) (lf 1135019269370642508) (lf 9003056050843736145988) (lf 87046201075363972919787536)) (node (lf 1153027620231151800) (lf 15033172046) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 17181138976) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 8560181044298291658772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 118753161773088) (lf 11074183301)) (node (lf 61026049777679) (lf 954862082686615568) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062962225558880396) (lf 819750794927980590) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792233005) (lf 140754334285892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95668115988618) (lf 83568655622168) (lf 7231952429390097743908) (lf 95668115988618)) (node (lf 65424767508503) (lf 783709903817916440) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 9298113881832055013440) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8389566565) (lf 891789696731316236) (lf 8389566565) (lf 8389566565))) (node (node (lf 31338296188951) (lf 1135001675037114412) (lf 1107994367903711280) (lf 31338296188951)) (node (lf 2056371) (lf 11677581358) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 1130538755930636302) (lf 6510321741) (lf 6510321741)) (node (lf 210014640652350) (lf 1107963581577953294) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12148121765) (lf 711652306021711888) (lf 9003074066341757288518) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 7527046288075924013086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1130534359360454692) (lf 7852564549) (lf 7852564549)) (node (lf 3326257) (lf 1071939182068498454) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 972885277557686304) (lf 13355835527)) (node (lf 26941189365777) (lf 109956934729744) (lf 26941189365777) (lf 26941189365777)) (node (lf 5302198289) (lf 1008901980485697582) (lf 5302198289) (lf 5302198289)) (node (lf 9298240007368016167084) (lf 140754334449752) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 12885450816) (lf 8560181053094384680996) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 864774696573861912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603545) (lf 9298167936022699835476) (lf 48934106603545) (lf 48934106603545)) (node (lf 9298262528114529304756) (lf 8560181039900245147660) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 119309428007061) (lf 900818892459933748) (lf 7305793459875714990136) (lf 119309428007061)) (node (lf 16980091061) (lf 105565330604086) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 85222217875478) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 9003056021156922195982) (lf 3195139) (lf 3195139))) (node (node (lf 15503646887) (lf 11677319184) (lf 1153055659521900632) (lf 15503646887)) (node (lf 98531217821732469624815622) (lf 7822230222052832739358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 1071947981182058534) (lf 7986815079) (lf 7986815079)) (node (lf 3440961) (lf 882787994900496406) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1153049058022850582) (lf 1138821)) (node (lf 1417261) (lf 954849988058529808) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 8855446048566051340318) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 138005084799024) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 107212987154448) (lf 140753058463776) (lf 42334217707533)) (node (lf 16308953267) (lf 105563317338136) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1008905279020646452) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 639588115048153100) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087049461892) (lf 16107044931) (lf 1107976775717486630) (lf 954862087049461892)) (node (lf 101717107974297) (lf 98966650126366) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627771322520) (lf 1044920335097200652) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 7986683961) (lf 1153003977508569102) (lf 7986683961) (lf 7986683961))) (node (node (lf 18144022437905) (lf 918844288233209928) (lf 7969885260326791331908) (lf 18144022437905)) (node (lf 1581121) (lf 13422477384) (lf 1581121) (lf 1581121)) (node (lf 140752589652184) (lf 107762541953056) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277077) (lf 882786895388868628) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 1098968476816801824) (lf 2483134469)) (node (lf 846771849111306380) (lf 900815587817930768) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167947789) (lf 7527172396562072010796) (lf 5167947789) (lf 5167947789)) (node (lf 15906726059) (lf 1130512371275055172) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789811215) (lf 123156241842192) (lf 9002758795676143108132) (lf 43432789811215)) (node (lf 134702859460773) (lf 8264852997332330070040) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530389) (lf 1080963973643943990) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753663541480) (lf 1098955282677235724) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615985488019) (lf 783720904101576748) (lf 972878680487821360) (lf 100615985488019)) (node (lf 11584834534455200006170) (lf 112161729380396) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827027) (lf 1130494775464869902) (lf 1827027) (lf 1827027)) (node (lf 1711436585662906428) (lf 7231862345302922264590) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 352291) (lf 131954482479182) (lf 9003083072441500418116) (lf 352291)) (node (lf 565315) (lf 123159530176596) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 90170355744804) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 1153049057888632852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 135247849455648) (lf 1543626759)) (node (lf 91277957943850287122169870) (lf 900819985864507408) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302214727) (lf 7527136368864564609070) (lf 5302214727) (lf 5302214727)) (node (lf 132507057873069) (lf 1130531063107223622) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854093) (lf 10940039198) (lf 8707691955289546227748) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 810731501045317656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 8855355999663247949896) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329300533) (lf 1071933684510490636) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 48930482233365) (lf 864786796906020910) (lf 1071975465952673840) (lf 48930482233365)) (node (lf 9224227824150015983770) (lf 131953073193006) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 1130494775867523092) (lf 8389369933) (lf 8389369933)) (node (lf 141304224686305) (lf 9002839848374808018958) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15369412773) (lf 819738698689216528) (lf 9076870049835984470086) (lf 15369412773)) (node (lf 117111747289221) (lf 8855211861385427648542) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 91269867372582) (lf 16443580645) (lf 16443580645)) (node (lf 3424565) (lf 6125057705276382412822) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253511) (lf 3473789) (lf 1107993268392067104) (lf 1253511)) (node (lf 62125695688721) (lf 954875276826345488) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510190665) (lf 8855446057362144362542) (lf 6510190665) (lf 6510190665)) (node (lf 9298240007367613317292) (lf 1099005862830047336) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 13690830915) (lf 9076689887159191650340) (lf 1220629)) (node (lf 9076653869361651826838) (lf 9298023787849274884120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 1130484879725854732) (lf 5973401673) (lf 5973401673)) (node (lf 974935) (lf 8707836057283482812428) (lf 974935) (lf 974935))) (node (node (lf 1302683) (lf 98966985949236) (lf 7969885253729721565240) (lf 1302683)) (node (lf 4362592311) (lf 116560447045686) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 1130512368188047382) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 1153052356020912142) (lf 3350935) (lf 3350935))) (node (node (lf 12416508069) (lf 13422362640) (lf 1153055660595642472) (lf 12416508069)) (node (lf 1035937878814244998) (lf 8264961087021922041886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 140754334040102) (lf 7449927751) (lf 7449927751)) (node (lf 3547567) (lf 140747555078166) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 9076897045045469675542) (lf 1138823)) (node (lf 59926403964965) (lf 783720896249823248) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564270277) (lf 783720898397323308) (lf 14564270277) (lf 14564270277)) (node (lf 16175145191) (lf 17181925424) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797121270329483268) (lf 95662008287248) (lf 1108016358136594464) (lf 9887797121270329483268)) (node (lf 64324987412517) (lf 116558433779736) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309182611) (lf 864791189785149494) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 8707529812508821061644) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 30238650343447) (lf 16913031292) (lf 7969876236634862157862) (lf 30238650343447)) (node (lf 12953526453) (lf 112160789856286) (lf 12953526453) (lf 12953526453)) (node (lf 1008925627771322520) (lf 1130534357749841932) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 7047159865) (lf 828740400520101902) (lf 7047159865) (lf 7047159865))) (node (node (lf 53328528793617) (lf 109964249710664) (lf 9002902928456405270596) (lf 53328528793617)) (node (lf 11806208975238779568160) (lf 13690847308) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 118757658394656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 1098959680723877908) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 828753594659684384) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 95663283355664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 8855355984270085161004) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81605370651179753903570950) (lf 10939990040) (lf 891802890870849572) (lf 81605370651179753903570950)) (node (lf 9002857885867424759956) (lf 7527046284777389129752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 900825484362317888) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 6789140486433576091660) (lf 16443662547) (lf 16443662547))) (node (node (lf 819742003801809042) (lf 918828892922937388) (lf 140749836845104) (lf 819742003801809042)) (node (lf 1548443) (lf 123156845821996) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 891797947900542990) (lf 1728715) (lf 1728715)) (node (lf 141304224719069) (lf 8781388847497343172622) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1400995) (lf 116561319477332) (lf 8707836089169320017990) (lf 1400995)) (node (lf 1614019) (lf 16107044950) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1130511269615927332) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 1153055654958497812) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 972878680487821344) (lf 4764917767)) (node (lf 131403384938639) (lf 918839882200645648) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 8265006131814288850990) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823949) (lf 1130534361642156102) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3288473615) (lf 13087637548) (lf 7969876235535350530084) (lf 3288473615)) (node (lf 101717107859607) (lf 7379517368183718068248) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 1135017065582280776) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 7305739392490930634764) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330573028833030774806) (lf 107214061289518) (lf 1108013059601662000) (lf 10330573028833030774806)) (node (lf 8389140541) (lf 109963242962996) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1130512368053829652) (lf 14832804045) (lf 14832804045)) (node (lf 141304157569248) (lf 8560181040999756775438) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1368103) (lf 83568118398992) (lf 8781695132953935151192) (lf 1368103)) (node (lf 8412670170696942895236) (lf 7527055295275178770462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1130511269750145062) (lf 15906676933) (lf 15906676933)) (node (lf 3178809) (lf 7305649325995941199894) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13490135173) (lf 3383707) (lf 1071965570347876384) (lf 13490135173)) (node (lf 62126769446929) (lf 123151745400848) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510190609) (lf 7379562419573154644020) (lf 6510190609) (lf 6510190609)) (node (lf 7449960527) (lf 1071986464089030764) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182981059645284720644) (lf 639043) (lf 8781623046772594769956) (lf 10182981059645284720644)) (node (lf 31339772813337) (lf 8855337958876459368472) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332377) (lf 1130493675819008012) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986667575) (lf 9003074034455920082956) (lf 7986667575) (lf 7986667575))) (node (node (lf 18144022421519) (lf 1135006073083625524) (lf 8560262128882793775160) (lf 18144022421519)) (node (lf 4228309039) (lf 138550679928886) (lf 4228309039) (lf 4228309039)) (node (lf 6510321753) (lf 1130533258909286422) (lf 6510321753) (lf 6510321753)) (node (lf 3547567) (lf 828743699054985236) (lf 3547567) (lf 3547567))) (node (node (lf 1515685) (lf 704528) (lf 9076897092324469669996) (lf 1515685)) (node (lf 4899528773) (lf 8265006123018195828766) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 138001863180336) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 7305793441184017317910) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 90163174998048) (lf 1204363)) (node (lf 59926672416781) (lf 900814488306286608) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 8264952087519248678956) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 1130531062167699512) (lf 15638241481) (lf 15638241481))) (node (node (lf 112159649513604) (lf 100066497314832) (lf 140753998102560) (lf 112159649513604)) (node (lf 64324987297813) (lf 138548666662936) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 900819986804178998) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584194609) (lf 738667307118886924) (lf 7584194609) (lf 7584194609))) (node (node (lf 84022336846697872777953286) (lf 900827138461597726) (lf 1153040263003439142) (lf 84022336846697872777953286)) (node (lf 864792845495992472) (lf 123155906297886) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778323) (lf 698140415144149006) (lf 778323) (lf 778323)) (node (lf 1693418338057388088) (lf 1044913185855111182) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 53330676293657) (lf 954875284275494988) (lf 8707836088069808390212) (lf 53330676293657)) (node (lf 141300197744825) (lf 131955086458956) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 138004682096672) (lf 1876163) (lf 1876163)) (node (lf 3277089) (lf 7305793440084505690132) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1613957) (lf 3260771) (lf 140748628738080) (lf 1613957)) (node (lf 26941189316623) (lf 864790088797028368) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 8855446056262632734764) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 1130534361507938372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911367) (lf 819744752580083736) (lf 1071946878650023972) (lf 96217938911367)) (node (lf 1499191) (lf 7084333434206809341976) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 1008911876090347584) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 8560027917512914272268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 94568939438124) (lf 1107993268392067120) (lf 1253401)) (node (lf 1564827) (lf 100067235512366) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1062934733740933134) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 891790796242944014) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773348927599370608674) (lf 1135030262339436640) (lf 8781695123058330501190) (lf 10773348927599370608674)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 828744798566613014) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1098979471933243424) (lf 1368199)) (node (lf 1071961176664260750) (lf 1008911876090232848) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583948877) (lf 8855337970971087274030) (lf 7583948877) (lf 7583948877)) (node (lf 132507057627309) (lf 1044953871208480856) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3288604689) (lf 13087703092) (lf 9002893903664964468772) (lf 3288604689)) (node (lf 135801968418983) (lf 8264961083723387158552) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 131948912230478) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980628) (lf 7305793435686459179020) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14563877015) (lf 1080959575597277230) (lf 1108016358136594480) (lf 14563877015)) (node (lf 12953559221) (lf 12080300084) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 140754333892628) (lf 6510338135) (lf 6510338135)) (node (lf 141303352131776) (lf 8781623034677966864398) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10847144912192639614982) (lf 1080947480969019408) (lf 9076861052532334362712) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 8264925058224903012382) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369543845) (lf 1044926383417786406) (lf 15369543845) (lf 15369543845)) (node (lf 3522875) (lf 9076536757075279380502) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1044953867785797664) (lf 1006739467)) (node (lf 11216124835161333661712) (lf 1135023662652096528) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7583899665) (lf 9298023803242437673012) (lf 7583899665) (lf 7583899665)) (node (lf 132507192058031) (lf 140754334613612) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190661) (lf 14228676692) (lf 8781695104366632828964) (lf 99516071190661)) (node (lf 3825655833) (lf 83568655712280) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 828747552983023628) (lf 6510288921) (lf 6510288921)) (node (lf 135805928259766) (lf 6051198666989325418510) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 86441664369572614550798350) (lf 1008906383028650038) (lf 9003056044246666379320) (lf 86441664369572614550798350)) (node (lf 516143) (lf 116561118134336) (lf 516143) (lf 516143)) (node (lf 12986944728738600517664) (lf 1107970730551590934) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244301) (lf 738671705970737172) (lf 3244301) (lf 3244301))) (node (node (lf 1400875) (lf 774706000279355408) (lf 1153056760509939822) (lf 1400875)) (node (lf 7047028807) (lf 900806792664645662) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 138003205521456) (lf 15638257831) (lf 15638257831)) (node (lf 3211591) (lf 8560181045397803286550) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3293515) (lf 9076770944255903072278) (lf 90119)) (node (lf 11745452171) (lf 900806791724777488) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 1080950779504345118) (lf 7047159881) (lf 7047159881)) (node (lf 16577781927) (lf 130852286480432) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 548880) (lf 1071984262045827104) (lf 13624270987)) (node (lf 12148170899) (lf 95667712540696) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473472877428752) (lf 9298077846437966217268) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 131957436235950) (lf 140754334679156) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 954846693886673028) (lf 15033172035) (lf 1153055656032239652) (lf 954846693886673028)) (node (lf 11511056563710617616408) (lf 8855446045267516456984) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 119311307448473) (lf 1130512367516958732) (lf 119311307448473) (lf 119311307448473)) (node (lf 7986913337) (lf 7305586271203111387150) (lf 7986913337) (lf 7986913337))) (node (node (lf 999903581552459926) (lf 1008913531800387648) (lf 9076897063737167347768) (lf 999903581552459926)) (node (lf 12819292335) (lf 112163608428616) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 10402267168) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260687) (lf 9002749779680795328532) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 1044925280483049504) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 810743593928343568) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 8264961094718503436332) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 140749837656120) (lf 7449960523) (lf 7449960523))) (node (node (lf 1171471) (lf 13086867472) (lf 7969741127546529169444) (lf 1171471)) (node (lf 103916265447589) (lf 7379409281792660979736) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 100061330128950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 891789696731185164) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87421443301511) (lf 1080950779504255006) (lf 1153056755678101542) (lf 87421443301511)) (node (lf 516139) (lf 100067101294636) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 738675560569667598) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 6125057700878335901710) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207516176400) (lf 116561319460942) (lf 9076843027138708570180) (lf 10625756967207516176400)) (node (lf 140750441922748) (lf 16107044942) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 17181925408) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 9076689878363098628116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 127550328537120) (lf 13221666949)) (node (lf 91276186993368266130636814) (lf 1008905279020367888) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097464460) (lf 819750795464851502) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016382146554406048989228) (lf 972886381565771846) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95668115988614) (lf 1008913529116033048) (lf 7305739405685070168100) (lf 95668115988614)) (node (lf 30239992635415) (lf 8855220865286147522584) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 1008911876090413120) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566549) (lf 972854491231944716) (lf 8389566549) (lf 8389566549))) (node (node (lf 48930482233367) (lf 1135014320024813612) (lf 140750776483888) (lf 48930482233367)) (node (lf 1400987) (lf 116559910174766) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 140754333843470) (lf 8389402717) (lf 8389402717)) (node (lf 210014640521278) (lf 140747018207246) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11611185285) (lf 774702701744422928) (lf 9076861042636729712710) (lf 11611185285)) (node (lf 117111747322053) (lf 7822194193255813709854) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1130537657895387172) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 1098960780235374614) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 1044942872669356064) (lf 11208417415)) (node (lf 62125695688749) (lf 1008916274136809488) (lf 62125695688749) (lf 62125695688749)) (node (lf 7584096335) (lf 1080959575597367342) (lf 7584096335) (lf 7584096335)) (node (lf 8855504637150434525356) (lf 1062977065811017832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 13087801408) (lf 8707755005684329529380) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7822284261949826400280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 9298239993616737894484) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041811574325428) (lf 8707754992490189996044) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14564139161) (lf 918833290969448500) (lf 8560172056890246201400) (lf 14564139161)) (node (lf 16980091053) (lf 109963377180726) (lf 16980091053) (lf 16980091053)) (node (lf 778327) (lf 1130504671606538262) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 1153049057485979662) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 12080021520) (lf 1153056759033544792) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 8264952079822667284510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 1130534359494672422) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 891795194289455126) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 9076861016248450646038) (lf 1204357)) (node (lf 26941055131685) (lf 1008893184392282128) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270279) (lf 9298239963929923944478) (lf 14564270279) (lf 14564270279)) (node (lf 7584161865) (lf 135250333057072) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887652990688889487364) (lf 94568939094032) (lf 1099008059235991584) (lf 9887652990688889487364)) (node (lf 16308920467) (lf 109961363914776) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 9298167918430513791028) (lf 5839167571) (lf 5839167571)) (node (lf 7584211053) (lf 6051171644292049518604) (lf 7584211053) (lf 7584211053))) (node (node (lf 954862087250813060) (lf 16107724912) (lf 7969822193439333613606) (lf 954862087250813060)) (node (lf 12953526455) (lf 100066161770526) (lf 12953526455) (lf 12953526455)) (node (lf 123159866671256) (lf 1130531059214909452) (lf 123159866671256) (lf 123159866671256)) (node (lf 7852597337) (lf 738668406630514702) (lf 7852597337) (lf 7852597337))) (node (node (lf 35736342749209) (lf 109956397858851) (lf 8560181070686570725444) (lf 35736342749209)) (node (lf 35737953509409) (lf 123158724870216) (lf 35737953509409) (lf 35737953509409)) (node (lf 843877) (lf 138001863180320) (lf 843877) (lf 843877)) (node (lf 3277079) (lf 891794094777827348) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 1107975676205760544) (lf 4630618117)) (node (lf 1062952877763674276) (lf 918829986595848208) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7315496973) (lf 900814488709169196) (lf 7315496973) (lf 7315496973)) (node (lf 16040943819) (lf 972885282054144068) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863553039) (lf 123158389325840) (lf 9076545771971115532324) (lf 43433863553039)) (node (lf 134702322458773) (lf 8855148807692109463576) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007239381) (lf 8855446061760190873654) (lf 134705007239381) (lf 134705007239381)) (node (lf 140753663525096) (lf 1107962482066194444) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 100615985488007) (lf 810742501865848876) (lf 1044936275599491120) (lf 100615985488007)) (node (lf 1564861) (lf 11543363628) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 85221681004558) (lf 1827019) (lf 1827019)) (node (lf 1711436585126035516) (lf 7305649321597894688782) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 417827) (lf 138549404860494) (lf 9076897070334237114436) (lf 417827)) (node (lf 581699) (lf 131955623329876) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 137999715532836) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 9076861015148939018260) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617368583) (lf 3309935) (lf 17180262432) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 100060793061392) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731143) (lf 864786791201767470) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639757) (lf 1062958374113345606) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973581) (lf 10603749406) (lf 9076626836764408348708) (lf 1140973581)) (node (lf 93696104703966975552176150) (lf 8264952076524132401176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232641372183) (lf 109956934778952) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727329169461) (lf 1098955282677366796) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48932092846101) (lf 878307492130979886) (lf 1108004263508508720) (lf 48932092846101)) (node (lf 1548349) (lf 138550143057966) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 85222083657748) (lf 15101305045) (lf 15101305045)) (node (lf 141304224686273) (lf 9076626824669780443150) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 99517413499013) (lf 864774695634010128) (lf 9076897071433748742214) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 9297933719155262193694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 137999849750566) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 738672805482364950) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490135175) (lf 3506557) (lf 140750642249760) (lf 13490135175)) (node (lf 35737416605713) (lf 1080976068271767568) (lf 35737416605713) (lf 35737416605713)) (node (lf 7583932489) (lf 7084369478396991160372) (lf 7583932489) (lf 7583932489)) (node (lf 1957999) (lf 1130537662458789992) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 13691805772) (lf 1153030367264423972) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 900803493592891416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 85221546655756) (lf 48934106505241) (lf 48934106505241)) (node (lf 974903) (lf 9002983962463372509196) (lf 974903) (lf 974903))) (node (node (lf 1269907) (lf 1008905283517022260) (lf 8560181064089500958776) (lf 1269907)) (node (lf 4362592303) (lf 12214517814) (lf 4362592303) (lf 4362592303)) (node (lf 778271) (lf 972862741730230294) (lf 778271) (lf 778271)) (node (lf 3416479) (lf 1153056754067488782) (lf 3416479) (lf 3416479))) (node (node (lf 1368229) (lf 13690830864) (lf 1153056760107286632) (lf 1368229)) (node (lf 1035937878814244998) (lf 9297978755151535980574) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 101165472088112) (lf 7449927719) (lf 7449927719)) (node (lf 3178821) (lf 8781478923887937257494) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1153055655092715542) (lf 1204359)) (node (lf 26941055082509) (lf 810742494416699408) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 8855220876281263800364) (lf 15638012101) (lf 15638012101)) (node (lf 15638257865) (lf 1130511270958104632) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 107214061027344) (lf 140753461166112) (lf 112711552835723)) (node (lf 31339638464533) (lf 10201251864) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089987672217763986) (lf 8265006136212335362102) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 7584210993) (lf 6051207673089068548108) (lf 7584210993) (lf 7584210993))) (node (node (lf 47830836387863) (lf 774708756708950046) (lf 7969885243834116915238) (lf 47830836387863)) (node (lf 106115288703129) (lf 10603839518) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 1130537656284774412) (lf 778333) (lf 778333)) (node (lf 1693418338862825560) (lf 882783596853854222) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 53330676293663) (lf 1080973872671359048) (lf 9076689904751377694788) (lf 53330676293663)) (node (lf 11806208975238779502624) (lf 116561923440716) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1892581) (lf 127553751547936) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 1107966880112836628) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155205) (lf 3162467) (lf 972868784883023904) (lf 1155205)) (node (lf 1062952877763625100) (lf 1008901980485435408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 1008900880974069804) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 1062957274601717828) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 13087473688) (lf 972867685371478052) (lf 81605370723237347941498886)) (node (lf 9002839869819446395028) (lf 8264916047727113371672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771093) (lf 8265042170506912530496) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 7231862344203410636812) (lf 16443662515) (lf 16443662515))) (node (node (lf 819738705199775878) (lf 918841537910636588) (lf 891820483057057840) (lf 819738705199775878)) (node (lf 2056381) (lf 131952938975276) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1130512367651176462) (lf 2056403) (lf 2056403)) (node (lf 141304224653533) (lf 9002749776382260445198) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1466531) (lf 1135023665269669972) (lf 8781623065464292442182) (lf 1466531)) (node (lf 1630403) (lf 16912449622) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 891802896575283236) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 1153056754470141972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 1044936275599491104) (lf 4765048839)) (node (lf 855780147877691534) (lf 105558351282192) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644899552838074382) (lf 8855301942174068244526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823917) (lf 1130537660177088582) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26940249612301) (lf 11678277678) (lf 8560172045895129923620) (lf 26940249612301)) (node (lf 135802102669479) (lf 819738700300075032) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 9298113886230101524552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 8560117989505461846028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893333) (lf 1008901984982138926) (lf 140753058463792) (lf 10268893333)) (node (lf 4094074925) (lf 112162266251316) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1044920335634071572) (lf 16980353237) (lf 16980353237)) (node (lf 141304157569216) (lf 9076689875064563744782) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10846928735012479320070) (lf 954846689523597328) (lf 9003056061838852423768) (lf 10846928735012479320070)) (node (lf 8412670172895966150788) (lf 783713201815928862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 891803996086911014) (lf 15906676901) (lf 15906676901)) (node (lf 3277113) (lf 7969732112650693017622) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646725) (lf 3408255) (lf 1098987168514752544) (lf 1646725)) (node (lf 11216124835161333678124) (lf 131948912164880) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7583932433) (lf 864790089736650804) (lf 7583932433) (lf 7583932433)) (node (lf 7449731119) (lf 1130534364192292972) (lf 7449731119) (lf 7449731119))) (node (node (lf 99516071190675) (lf 1597518) (lf 9002983975657512042532) (lf 99516071190675)) (node (lf 3825655861) (lf 918817892102406168) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 747682759690207244) (lf 5973385289) (lf 5973385289)) (node (lf 16577872102) (lf 9076861010750892507148) (lf 16577872102) (lf 16577872102))) (node (node (lf 34636831121423) (lf 100066497511478) (lf 8781623057767711047736) (lf 34636831121423)) (node (lf 4228309023) (lf 109964048269376) (lf 4228309023) (lf 4228309023)) (node (lf 53332555800609) (lf 1071941933532561430) (lf 53332555800609) (lf 53332555800609)) (node (lf 3383707) (lf 1098959680723746836) (lf 3383707) (lf 3383707))) (node (node (lf 1908901) (lf 15033171984) (lf 1153055660864077932) (lf 1908901)) (node (lf 48933166964805) (lf 8855301933377975222302) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 108862053597232) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 8560172038198548529174) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 828752495148040224) (lf 1335435)) (node (lf 59926403915789) (lf 918828887084204048) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 8855247897879028072492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145161) (lf 1130534360702631992) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891447050372) (lf 100060054863888) (lf 747687701318516772) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 6346391613663047041048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 8855337975369133785142) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584161841) (lf 747674506507845644) (lf 7584161841) (lf 7584161841))) (node (node (lf 84023517438318590189256710) (lf 89620801503262) (lf 1153049059096592422) (lf 84023517438318590189256710)) (node (lf 516157) (lf 131951999451166) (lf 516157) (lf 516157)) (node (lf 778267) (lf 1130485979371716622) (lf 778267) (lf 778267)) (node (lf 1693417238545760312) (lf 1071934784021987342) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 53330676293649) (lf 1080976071694614604) (lf 8781623064364780814404) (lf 53330676293649)) (node (lf 141300197728441) (lf 138552156323916) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 134150821412896) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 8560172037099036901396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 101158828245024) (lf 10000375941)) (node (lf 61026184060967) (lf 900818886352863248) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629901) (lf 8264952088618760306734) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 1130537660042870852) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206178758790) (lf 89620398850072) (lf 1098968476816900132) (lf 783713206178758790)) (node (lf 31339772796951) (lf 7379481339386699038744) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002018649834406036) (lf 1080969471202017344) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 9002749775282748817420) (lf 2007157) (lf 2007157))) (node (node (lf 18143619768341) (lf 1008900885470511148) (lf 972886377069330480) (lf 18143619768341)) (node (lf 2056383) (lf 105564793733166) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1130533258372415502) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 1044913185855242254) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348923200854310916) (lf 1135039058432458864) (lf 9003056051943247773766) (lf 10773348923200854310916)) (node (lf 97926681115943860034904130) (lf 6420241643651337650206) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 1130531060825522212) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 891795194289324054) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3539321) (lf 1107986671322202144) (lf 1630343)) (node (lf 1071961176664227982) (lf 1080969471201902608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5302231057) (lf 9298059828740921819182) (lf 5302231057) (lf 5302231057)) (node (lf 130307497500845) (lf 1130531064315183192) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035244966473436872716) (lf 12215148598) (lf 9076680879959936892964) (lf 10035244966473436872716)) (node (lf 135801968418967) (lf 9297978751853001097240) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 138546787303502) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 7969876222341210996748) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 119309428007063) (lf 1135002774548742190) (lf 1108019656671526960) (lf 119309428007063)) (node (lf 12953559213) (lf 123157382692916) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 137998775877654) (lf 6510338127) (lf 6510338127)) (node (lf 1157563658807279808) (lf 9002983963562884136974) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12282355879) (lf 1134990677302771728) (lf 9076870059731589120088) (lf 12282355879)) (node (lf 47833655336967) (lf 8855220868584682405918) (lf 47833655336967) (lf 47833655336967)) (node (lf 9003074085041038983332) (lf 1130531060959739942) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 747680004737122326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 3539327) (lf 1071975465952673824) (lf 9597722763)) (node (lf 1466419) (lf 123151745466384) (lf 1466419) (lf 1466419)) (node (lf 7584096273) (lf 900818886755680308) (lf 7584096273) (lf 7584096273)) (node (lf 131957436268774) (lf 1130537662861443182) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108257235077) (lf 1335382) (lf 9003056033251550101540) (lf 117108257235077)) (node (lf 35737953542169) (lf 1008889885857792024) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973286937) (lf 1130504670935449612) (lf 5973286937) (lf 5973286937)) (node (lf 16577773750) (lf 666610813397794830) (lf 16577773750) (lf 16577773750))) (node (node (lf 86441664369572064459407374) (lf 1080963977066709046) (lf 9076843020541638803512) (lf 86441664369572064459407374)) (node (lf 516127) (lf 12885606464) (lf 516127) (lf 516127)) (node (lf 141302345490649) (lf 1130538756467507222) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260685) (lf 7231862348601457147924) (lf 3260685) (lf 3260685))) (node (node (lf 3154485291) (lf 783713199668314128) (lf 1153056760912593012) (lf 3154485291)) (node (lf 57730333745223) (lf 8855337962174994251806) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 127553751547952) (lf 16577847527) (lf 16577847527)) (node (lf 3227975) (lf 9076689879462610255894) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 1153040261929697302) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 918821190502694928) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 954849988193189918) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 138004682096688) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 1597456) (lf 1099005860212703264) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 98966247473176) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473472877395984) (lf 1008905279020580916) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 131407344877742) (lf 140753998102555) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087250813074) (lf 15033983072) (lf 1153056755543883812) (lf 954862087250813074)) (node (lf 106115288719541) (lf 94568603549726) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622395033) (lf 972862741059141644) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986815065) (lf 7969669057857863204878) (lf 7986815065) (lf 7986815065))) (node (node (lf 999903581552459918) (lf 1080969471201927232) (lf 1153055657374416952) (lf 999903581552459918)) (node (lf 12819292319) (lf 13422411848) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668572) (lf 16844718112) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326223) (lf 1153012774004375572) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1062939679260966944) (lf 1089541)) (node (lf 130304812884133) (lf 819750793317302288) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996997) (lf 8265006130714777223212) (lf 5167996997) (lf 5167996997)) (node (lf 16040960235) (lf 140754334187576) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204107) (lf 5771911184) (lf 8560036937906308562980) (lf 17043571204107)) (node (lf 134702591025317) (lf 711652309242986520) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 1008906378532208694) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124990184) (lf 1044912086343483404) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615985504407) (lf 1080971123556745246) (lf 882806686598234160) (lf 100615985504407)) (node (lf 516123) (lf 105564659515436) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 1130493675953225742) (lf 2056413) (lf 2056413)) (node (lf 1711436585663037532) (lf 738668407435853838) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 303139) (lf 13086933070) (lf 9076861041537218084932) (lf 303139)) (node (lf 140750441922744) (lf 16912449614) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 1153030366190682132) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 129749620228128) (lf 13221798021)) (node (lf 91277957943850287122169894) (lf 1135006070465789968) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 8264961095818015064110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 1130522267014070342) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206178758790) (lf 1080971123154092056) (lf 7969822192339821985828) (lf 783713206178758790)) (node (lf 65424633159703) (lf 6715425574329711493144) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 8855446067257749012544) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 1044912086343614476) (lf 8389566517) (lf 8389566517))) (node (node (lf 48932092846103) (lf 810743601377476654) (lf 1044953867785797680) (lf 48932092846103)) (node (lf 2056363) (lf 11677646894) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 137998641659924) (lf 6241820749) (lf 6241820749)) (node (lf 210014103650366) (lf 7969822180245194080270) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 15369347237) (lf 783709901133381648) (lf 1153051260267364422) (lf 15369347237)) (node (lf 125907840344261) (lf 774706003098042398) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1130538757407031332) (lf 6778560549) (lf 6778560549)) (node (lf 3375413) (lf 1107967979624333334) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 1071964470836232224) (lf 13355901063)) (node (lf 35737416622097) (lf 1080973869248479248) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510206993) (lf 1135002771931119662) (lf 6510206993) (lf 6510206993)) (node (lf 9298240007368015970476) (lf 1130533264412213352) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161207443) (lf 13422362691) (lf 8781541981979301953572) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8265006119719660945432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 698136016963354636) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 9076689873965052117004) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667668) (lf 98966985883700) (lf 9076680890955053170744) (lf 972878684850667668)) (node (lf 1135012671898681516) (lf 112162400469046) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054815) (lf 1130511268676403222) (lf 6376054815) (lf 6376054815)) (node (lf 3227907) (lf 9076861011850404134926) (lf 3227907) (lf 3227907))) (node (node (lf 127005875364007) (lf 12214255632) (lf 9076861061328427384936) (lf 127005875364007)) (node (lf 126457260597442) (lf 9297969747952281223198) (lf 126457260597442) (lf 126457260597442)) (node (lf 7047274535) (lf 1130537658029604902) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 972859988790083606) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 9076870023447705403414) (lf 1335429)) (node (lf 26941055131661) (lf 1080950779503951888) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012103) (lf 7084333445201925619756) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040712) (lf 138005219033136) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887797105876965343236) (lf 94562496643088) (lf 1108015258624950304) (lf 9887797105876965343236)) (node (lf 8929043885775664726162) (lf 112160387203096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 9298239976024551850036) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 639588116121894924) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 16912769148) (lf 9076626837863919976486) (lf 1237015)) (node (lf 106115288719513) (lf 105563719991326) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311240331416) (lf 1062934733606715404) (lf 119311240331416) (lf 119311240331416)) (node (lf 7852597305) (lf 747675606019473422) (lf 7852597305) (lf 7852597305))) (node (node (lf 53328528793625) (lf 109962102161480) (lf 8707755023276515573828) (lf 53328528793625)) (node (lf 96716463925156082222497824) (lf 131954818023496) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 876645) (lf 108862053597216) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 972858889278455828) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 140748494503968) (lf 2483200005)) (node (lf 1062944631225090188) (lf 95662746484752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 8855337969871575646252) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1130522266879852612) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863667727) (lf 131952334995472) (lf 828752495148138532) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 9297870665461944008728) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 9298167919530025418806) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913395) (lf 140746883858444) (lf 7986913395) (lf 7986913395))) (node (node (lf 6715326495144419672198) (lf 819749701120606252) (lf 1071957873766367280) (lf 6715326495144419672198)) (node (lf 1548467) (lf 116559775957036) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 882790748645785614) (lf 2056415) (lf 2056415)) (node (lf 14020088509751603462204) (lf 7969732108252646506510) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1351843) (lf 138551552344142) (lf 1153056757691367492) (lf 1351843)) (node (lf 614467) (lf 138552693194836) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1130504672546062372) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 1153052356423565332) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3342703) (lf 882806686598234144) (lf 4764852231)) (node (lf 91277957943849737030778894) (lf 1008906378532012048) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302181903) (lf 7822284274044454305838) (lf 5302181903) (lf 5302181903)) (node (lf 130307900154029) (lf 1130533262130511942) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26940249612303) (lf 13087522846) (lf 1153022670682914852) (lf 26940249612303)) (node (lf 93696104730989123407757334) (lf 8855247886883911794712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 1008916274136858696) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 1107962482066325516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48932092911641) (lf 918841538044854318) (lf 140751984590896) (lf 48932092911641)) (node (lf 4362575925) (lf 100067638165556) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 137998641790996) (lf 15101305037) (lf 15101305037)) (node (lf 141304224555201) (lf 9076680867865308987406) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 125906229502117) (lf 900803493189845008) (lf 1153055658313941062) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 6715398556030482104350) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1130504672680280102) (lf 15638241445) (lf 15638241445)) (node (lf 3408183) (lf 6789140491931134230550) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646727) (lf 3539325) (lf 972886377069330464) (lf 1646727)) (node (lf 62126769446957) (lf 116553870327824) (lf 62126769446957) (lf 62126769446957)) (node (lf 5167980561) (lf 7379517383576880857140) (lf 5167980561) (lf 5167980561)) (node (lf 7584211023) (lf 1130538761970434152) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981044251920580612) (lf 639011) (lf 8560262117887677497380) (lf 10182981044251920580612)) (node (lf 1515577) (lf 900803494129762328) (lf 1515577) (lf 1515577)) (node (lf 5973401625) (lf 137998104789004) (lf 5973401625) (lf 5973401625)) (node (lf 7986667575) (lf 9076770938758344933388) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 1080962877555081268) (lf 9076689898154307928120) (lf 1269899)) (node (lf 4362592287) (lf 123157516910646) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 1130522263792844822) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 6051207677487115059220) (lf 3449251) (lf 3449251))) (node (node (lf 1515687) (lf 638992) (lf 9076870070726705397868) (lf 1515687)) (node (lf 126457193447558) (lf 864777995108745246) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986798663) (lf 138001057775664) (lf 7986798663) (lf 7986798663)) (node (lf 3195205) (lf 9076626829067826954262) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1153056754604359702) (lf 1335431)) (node (lf 59926672416805) (lf 819749693805658128) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638143177) (lf 7084360466799689891884) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388489) (lf 1130512370469748792) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552835717) (lf 98966985670672) (lf 1108019656671526944) (lf 112711552835717)) (node (lf 64325255864357) (lf 123155503644696) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 9298023804341949300790) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 9076473701182937939980) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832447000599) (lf 810737553727979550) (lf 1153030367398641702) (lf 47832447000599)) (node (lf 12416622745) (lf 116558836432926) (lf 12416622745) (lf 12416622745)) (node (lf 761939) (lf 1130538755796418572) (lf 761939) (lf 761939)) (node (lf 1693418338862825528) (lf 891790796242812942) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 35736342700049) (lf 1135017070347386952) (lf 1153030369411907652) (lf 35736342700049)) (node (lf 11806208975238511067168) (lf 13690912844) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925349) (lf 138004279394336) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 140747420860436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1220741) (lf 3195235) (lf 1071947978161569824) (lf 1220741)) (node (lf 1433647) (lf 1080959575597105168) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 8265096202707324796972) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 1130533261996294212) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81605370723245044590043142) (lf 774708756306296856) (lf 1044925280483147812) (lf 81605370723245044590043142)) (node (lf 9002857884217955877012) (lf 9297933715856727310360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 918839882334961728) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 7305649320498383061004) (lf 16577880275) (lf 16577880275))) (node (node (lf 819742003801809030) (lf 94568939372588) (lf 972885277557686320) (lf 819742003801809030)) (node (lf 1564851) (lf 138550008840236) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1044920335231418382) (lf 1728667) (lf 1728667)) (node (lf 141304224653501) (lf 9076536752677232869390) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351717) (lf 131954482479190) (lf 9076770970644182138950) (lf 1351717)) (node (lf 1663171) (lf 131956428636256) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1130512369127571492) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 738672804677025814) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1171591) (lf 3408249) (lf 1062950674377408544) (lf 1171591)) (node (lf 1071961176664260774) (lf 954868679756480528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5302231113) (lf 900815588220796974) (lf 5302231113) (lf 5302231113)) (node (lf 139104396091597) (lf 1130538759688732742) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2214731789) (lf 13087653934) (lf 8707745998485074772004) (lf 2214731789)) (node (lf 135802102669463) (lf 7822239225953552613400) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 112155958034508) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664330421) (lf 8707691942095406694412) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715094462613) (lf 1008913530592428078) (lf 1108015258624950320) (lf 101715094462613)) (node (lf 8389107765) (lf 12080234548) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1130531059751780372) (lf 16980353229) (lf 16980353229)) (node (lf 141304157438144) (lf 1153030365788028942) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10847144912193109418018) (lf 83568655269904) (lf 9076843038133824847960) (lf 10847144912193109418018)) (node (lf 1630279) (lf 7822203200455068467230) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1130512369261789222) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 8560027923010472411158) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646745) (lf 3441023) (lf 1107994367903711264) (lf 1646745)) (node (lf 11216124826914795126800) (lf 138546787237904) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7584096329) (lf 7822284277342989189172) (lf 7584096329) (lf 7584096329)) (node (lf 110620845065368920025317422) (lf 1130537662727225452) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108257235091) (lf 14228414548) (lf 9076770951952484466724) (lf 117108257235091)) (node (lf 35737953558553) (lf 8855355973274968883224) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385241) (lf 1130494775330652172) (lf 5973385241) (lf 5973385241)) (node (lf 135805928259766) (lf 1153051256375050252) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 86441664234464075638292494) (lf 100066497577014) (lf 9002983986652628320312) (lf 86441664234464075638292494)) (node (lf 516151) (lf 112163071557696) (lf 516151) (lf 516151)) (node (lf 6510321697) (lf 1130534358420930582) (lf 6510321697) (lf 6510321697)) (node (lf 3178765) (lf 1107966880112705556) (lf 3178765) (lf 3178765))) (node (node (lf 1908921) (lf 16107044880) (lf 1153056760375722092) (lf 1908921)) (node (lf 57729259987013) (lf 9298023791147809767454) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 138001997414448) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 9076680872263355498518) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597579) (lf 3277145) (lf 882795691481792544) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 94563234840592) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 9297969755648862617644) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 1130537659237564472) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112161729912970) (lf 107215269134352) (lf 6789149506826970382372) (lf 112161729912970)) (node (lf 93091568025198314593337364) (lf 6420178589958019465240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 9298059833138968330294) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107241) (lf 76969035431948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84023517546404981246148614) (lf 86866653634590) (lf 9076861025044543668262) (lf 84023517546404981246148614)) (node (lf 499763) (lf 138549069316126) (lf 499763) (lf 499763)) (node (lf 12765570287955020955674) (lf 85221680873486) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2072827) (lf 1098956382188863502) (lf 2072827) (lf 2072827))) (node (node (lf 10625612834976808763408) (lf 1080976073842098252) (lf 9076770969544670511172) (lf 10625612834976808763408)) (node (lf 106115624304824) (lf 14227767374) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 138005084799008) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 9002893894868871446548) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 107756703318048) (lf 11074117765)) (node (lf 61026184060943) (lf 918833285130780688) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 7084369475098456277038) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722466349) (lf 1107993268392067099) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86871016292486) (lf 954852741401444376) (lf 1107975676205858852) (lf 86871016292486)) (node (lf 31339772698647) (lf 783709903281045528) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 954868679890862144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415221) (lf 828739301008605196) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 31337759301653) (lf 1080958479508570156) (lf 1044943972181000240) (lf 31337759301653)) (node (lf 1466539) (lf 109962840309806) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 1071941932995690510) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 1071934784022118414) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348927598900822020) (lf 1135039060579942512) (lf 9076843028238220197958) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 7084324430306089467934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1062939682415673380) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 972859988789952534) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 140749836845088) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 1135012667535654928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510207049) (lf 954858784151945262) (lf 6510207049) (lf 6510207049)) (node (lf 139104127393965) (lf 1130534362850115672) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 13087719478) (lf 1153029267752779812) (lf 1204243)) (node (lf 135802505322663) (lf 7379562404179991855128) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 1080987063388209230) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513849524) (lf 9076680866765797359628) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12416393365) (lf 819754099167117364) (lf 140753863868464) (lf 12416393365)) (node (lf 16980123837) (lf 131953475846196) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 747682760361295894) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 9076770939857856561166) (lf 3162371) (lf 3162371))) (node (node (lf 15503581351) (lf 10603446288) (lf 1153052360986968152) (lf 15503581351)) (node (lf 47834057990151) (lf 9297942726354516951070) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 1062940781927301158) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 1153012774138593302) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476770955) (lf 89620398407696) (lf 1098997064119549984) (lf 11476770955)) (node (lf 3691421747) (lf 1135030259721961488) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473472877428808) (lf 7822320306140008218676) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 1080995317913796782) (lf 1130538762373087342) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136316053) (lf 704579) (lf 9076843009546522525732) (lf 117110136316053)) (node (lf 4362543157) (lf 1080947480969461784) (lf 4362543157) (lf 4362543157)) (node (lf 103971162662587912732344344) (lf 882790748511567884) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 135805928259766) (lf 1153002877996924942) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 122606218043535) (lf 1080963973643788342) (lf 1153049060304551992) (lf 122606218043535)) (node (lf 12953575607) (lf 123158187999296) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474265) (lf 140754333909014) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162383) (lf 7305649324896429572116) (lf 3162383) (lf 3162383))) (node (node (lf 11745468587) (lf 810734797835190288) (lf 11745468587) (lf 11745468587)) (node (lf 5973286981) (lf 8855355976573503766558) (lf 5973286981) (lf 5973286981)) (node (lf 16040911047) (lf 138004279394352) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 1153030366324899862) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1106053) (lf 3178833) (lf 9076843001849941131286) (lf 1106053)) (node (lf 8633859947400709554314) (lf 86866653331472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 9298113863140357341214) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 134150821412912) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 86865915133968) (lf 1108013059601661984) (lf 1155085)) (node (lf 12282388627) (lf 100065759117336) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473472743178256) (lf 8265096207105371308084) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 1974385) (lf 140754334695542) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 16107462768) (lf 828753594659766310) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 95668115193886) (lf 12416639157) (lf 12416639157)) (node (lf 123159866671304) (lf 1130522263121756172) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986815033) (lf 9076473702282449567758) (lf 7986815033) (lf 7986815033))) (node (node (lf 8191210140077751713934) (lf 918844286085726280) (lf 1153056756886061112) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 116561655005256) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668568) (lf 138001057775648) (lf 140752589668568) (lf 140752589668568)) (node (lf 3457297) (lf 828743699055116308) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1071946878649925664) (lf 1409392645)) (node (lf 130303739076749) (lf 864786790262095888) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315497029) (lf 8855301941074556616748) (lf 7315497029) (lf 7315497029)) (node (lf 15906726091) (lf 891820488761327684) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 13086933008) (lf 8781397866791225835556) (lf 25840603766799)) (node (lf 134702591025301) (lf 7822131139562495524888) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771155) (lf 1008906378532274230) (lf 134704738771155) (lf 134704738771155)) (node (lf 140753663541484) (lf 1062926485121400844) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 100615582834823) (lf 1134996726899245086) (lf 891813885987192880) (lf 100615582834823)) (node (lf 417835) (lf 109962706092076) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 747682759824424974) (lf 1810587) (lf 1810587)) (node (lf 1711436585663037500) (lf 6789140487533087719438) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 319523) (lf 131952334995534) (lf 1153051260133146692) (lf 319523)) (node (lf 140750441906360) (lf 14227783764) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 1130494776941264932) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 9076843000750429503508) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3244399) (lf 130849266073632) (lf 1105927)) (node (lf 91277957880799342247591950) (lf 864791188308672528) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970472097415308) (lf 7379562416274619760686) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873101) (lf 1044943975603830854) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 18143082831885) (lf 1134996726496591896) (lf 8560118002699601379364) (lf 18143082831885)) (node (lf 93696104730989123407855654) (lf 7084360455804573614104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 918844280381472840) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852433461) (lf 1062926485121531916) (lf 7852433461) (lf 7852433461))) (node (node (lf 31338296188949) (lf 819750800632234030) (lf 1062968266563715120) (lf 31338296188949)) (node (lf 2056347) (lf 123156980039726) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 1130493676355878932) (lf 8389369941) (lf 8389369941)) (node (lf 1720439936224313406) (lf 8560117990604973473806) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12148056197) (lf 810731499300257808) (lf 9003083073541012045894) (lf 12148056197)) (node (lf 125908377247941) (lf 8264916051025648255006) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 140754334023716) (lf 15906709733) (lf 15906709733)) (node (lf 3391797) (lf 140747554947094) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 1098986069003108384) (lf 13356032135)) (node (lf 62126769446959) (lf 112155421147152) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583948817) (lf 8855392014166615818286) (lf 7583948817) (lf 7583948817)) (node (lf 9298226494919463764140) (lf 1130534363923857512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 9002902910864219226148) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 8855301930079440338968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 698139315498287116) (lf 53332287348761) (lf 53332287348761)) (node (lf 974963) (lf 8560262104693537964044) (lf 974963) (lf 974963))) (node (node (lf 253979) (lf 954862087988478004) (lf 1153029269094957112) (lf 253979)) (node (lf 1564735) (lf 12214452278) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 891797948437413910) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 9076870019049658892302) (lf 3260675) (lf 3260675))) (node (node (lf 8486322024707295297670) (lf 12885426192) (lf 9076897090125446414440) (lf 8486322024707295297670)) (node (lf 109964519030918) (lf 7379517371482252951582) (lf 109964519030918) (lf 109964519030918)) (node (lf 7986864231) (lf 1130538757541249062) (lf 7986864231) (lf 7986864231)) (node (lf 3522881) (lf 1107967979624464406) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1153052356557783062) (lf 1597573)) (node (lf 59926672416811) (lf 1134993975837704208) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906181) (lf 7379481350381815316524) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 17181138992) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017446539126980612) (lf 95668450738192) (lf 140753326932000) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 10201186328) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 7379562420672666271798) (lf 14295916691) (lf 14295916691)) (node (lf 7584211049) (lf 1152999579327774732) (lf 7584211049) (lf 7584211049))) (node (node (lf 17044108140563) (lf 16912449603) (lf 1153022670817132582) (lf 17044108140563)) (node (lf 12416639129) (lf 109961766567966) (lf 12416639129) (lf 12416639129)) (node (lf 123159866572952) (lf 1130533258238197772) (lf 123159866572952) (lf 123159866572952)) (node (lf 7852466233) (lf 78068547059726) (lf 7852466233) (lf 7852466233))) (node (node (lf 35736342749201) (lf 109964249645128) (lf 8781541999571487998020) (lf 35736342749201)) (node (lf 11806208975238779568176) (lf 138551887888456) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 138001997414432) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 1044916484390125588) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 91262686642208) (lf 4630683653)) (node (lf 1062952877763674252) (lf 954858784151683088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 8265060173910305767468) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 1044942876092203076) (lf 15772246187) (lf 15772246187))) (node (node (lf 81604190059559036492267526) (lf 131954482479120) (lf 882795691481890852) (lf 81604190059559036492267526)) (node (lf 9002857885867424759972) (lf 7084324427007554584600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771141) (lf 900825483825446976) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 738667307924226060) (lf 16577896691) (lf 16577896691))) (node (node (lf 711652314142883974) (lf 900814494413422636) (lf 1107986671322202160) (lf 711652314142883974)) (node (lf 1548459) (lf 11543429164) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1130511268139532302) (lf 1826971) (lf 1826971)) (node (lf 141304224719085) (lf 8560027918612425900046) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368227) (lf 116554004594755) (lf 8560262136579375169606) (lf 1368227)) (node (lf 680003) (lf 15033172054) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 882795697320525860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 9076897043945958047764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 891813885987192864) (lf 2617434119)) (node (lf 96218744414351) (lf 900825483422728208) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449731087) (lf 864786791738638382) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091621) (lf 1071965573368102982) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2214731791) (lf 11544059948) (lf 7305793448880598712356) (lf 2214731791)) (node (lf 135802505339063) (lf 7084369463003828371480) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 1080973869248528456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 140746883989516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107210772) (lf 95668451000366) (lf 1099005860212703280) (lf 84628054252200188107210772)) (node (lf 4362575917) (lf 105565196386356) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1130504671472320532) (lf 16980386013) (lf 16980386013)) (node (lf 141303419248833) (lf 7969885230639977381902) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8412526040113556504708) (lf 918817891967762448) (lf 1153056757825585222) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 7084333437505344225310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 882796796832153638) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 7231862349700968775702) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253509) (lf 3359103) (lf 1044943972181000224) (lf 1253509)) (node (lf 62125695672337) (lf 5772001296) (lf 62125695672337) (lf 62125695672337)) (node (lf 7584096333) (lf 8264961099116549947444) (lf 7584096333) (lf 7584096333)) (node (lf 7584210991) (lf 140754334580840) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840614172431630340) (lf 1335374) (lf 8707836070477622345764) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 8265042148516679974936) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288981) (lf 738675560435449868) (lf 6510288981) (lf 6510288981)) (node (lf 7986798679) (lf 9076842996352382992396) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 1080962874132160564) (lf 1153030368606601272) (lf 1302559)) (node (lf 532543) (lf 131953610063926) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1130531059885998102) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 738671705165398036) (lf 3482023) (lf 3482023))) (node (node (lf 1908903) (lf 14227767312) (lf 1153052362329145452) (lf 1908903)) (node (lf 1646665) (lf 7822284265248361283614) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 107762541953072) (lf 7986798631) (lf 7986798631)) (node (lf 3227973) (lf 1153022669743390742) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 747687700647411744) (lf 1597575)) (node (lf 33538393350157) (lf 864785690750451728) (lf 33538393350157) (lf 33538393350157)) (node (lf 1044953874296258756) (lf 7527082324569524437036) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175145189) (lf 1130522266074546232) (lf 16175145189) (lf 16175145189))) (node (node (lf 94567463469188) (lf 98960543219728) (lf 140753863868448) (lf 94567463469188)) (node (lf 64325255864341) (lf 131951596797976) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 900819986267308086) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722695729) (lf 1153003977374351372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447049751) (lf 819744752982736926) (lf 9076770953051996094502) (lf 47832447049751)) (node (lf 12953526425) (lf 10603905054) (lf 12953526425) (lf 12953526425)) (node (lf 761883) (lf 140754333827084) (lf 761883) (lf 761883)) (node (lf 1693418338862694456) (lf 972855590743441422) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 53328528744465) (lf 112163272900684) (lf 8560262135479863541828) (lf 53328528744465)) (node (lf 11806208974138999439392) (lf 123158993305676) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1990885) (lf 138004547862560) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 1153022669609173012) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1351813) (lf 3228003) (lf 1107976775717404704) (lf 1351813)) (node (lf 26941189349391) (lf 1135002771930857488) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793800333) (lf 1008900880974135340) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478765) (lf 1071964473856475204) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911371) (lf 810737553325326360) (lf 1062939679261065252) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 6715398552731947221016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 8265060184905422045248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 7969732107153134878732) (lf 16577880243) (lf 16577880243))) (node (node (lf 819742003734659206) (lf 954857689941966892) (lf 1044942872669356080) (lf 819742003734659206)) (node (lf 1564843) (lf 98967723868206) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 1130531059349127182) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131228) (lf 747675606690611214) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10773132750418740527108) (lf 138549404860502) (lf 1153040265150922822) (lf 10773132750418740527108)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1130522264732368932) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 82466593570838) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1071957873766367264) (lf 1237127)) (node (lf 1071952929991475342) (lf 105558888153104) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510207053) (lf 8265042160611307880494) (lf 6510207053) (lf 6510207053)) (node (lf 139104396091565) (lf 140754334302278) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3288473613) (lf 12080930868) (lf 8781532974780047196196) (lf 3288473613)) (node (lf 100617327796375) (lf 819738700836945944) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 1080976068271784012) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134705544077493) (lf 9076626823570268815372) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12416393367) (lf 1080959579020197934) (lf 1099009158747635760) (lf 12416393367)) (node (lf 8389107757) (lf 116560312827956) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1130537656821645332) (lf 1826911) (lf 1826911)) (node (lf 1157563658807279808) (lf 8560262105793049591822) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10847144907794593103878) (lf 1008889885857349648) (lf 1153049062452035672) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 783713202352799774) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 1130522264866586662) (lf 16443547813) (lf 16443547813)) (node (lf 3391803) (lf 9002749780780306956310) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109961364422788) (lf 3473791) (lf 140750776483872) (lf 109961364422788)) (node (lf 11216124835161333678096) (lf 116554004594704) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510157841) (lf 8265006135112823734324) (lf 6510157841) (lf 6510157841)) (node (lf 132507192090799) (lf 1108015258624950299) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 14227767363) (lf 8707908128071660404772) (lf 117110136283283)) (node (lf 4362543159) (lf 954846689524039704) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 85221546786828) (lf 6510288969) (lf 6510288969)) (node (lf 16577872054) (lf 1153056753933271052) (lf 16577872054) (lf 16577872054))) (node (node (lf 86441664369572614550798358) (lf 107214598225974) (lf 9076770962947600744504) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 12885540928) (lf 4228243487) (lf 4228243487)) (node (lf 6510288929) (lf 1130537656955863062) (lf 6510288929) (lf 6510288929)) (node (lf 3195149) (lf 140747420729364) (lf 3195149) (lf 3195149))) (node (node (lf 127555698213028) (lf 16912449552) (lf 9076897093423981297774) (lf 127555698213028)) (node (lf 5973286983) (lf 900806792127774750) (lf 5973286983) (lf 5973286983)) (node (lf 15638257863) (lf 118757658394672) (lf 15638257863) (lf 15638257863)) (node (lf 3162439) (lf 1153029266813255702) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 891802890870751264) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 1008900880973791248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 7379517379178834346028) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1107986671322202139) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 112161125400592) (lf 7231871364596804927524) (lf 918828891447050372)) (node (lf 101716973740197) (lf 6715326495137909162008) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 8265060179407863906358) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 828739301008474124) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87421443301523) (lf 1008895937332641822) (lf 9076897053841562697766) (lf 87421443301523)) (node (lf 499755) (lf 95669054717996) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 137998239006734) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 1107963581577822222) (lf 2056435) (lf 2056435))) (node (node (lf 10625756950164884619280) (lf 1135019267223158860) (lf 1153040265016705092) (lf 10625756950164884619280)) (node (lf 1153027620231151800) (lf 704590) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 138005219033120) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 1153029266679037972) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 108856349163552) (lf 13221601413)) (node (lf 61026049810471) (lf 98961281417232) (lf 61026049810471) (lf 61026049810471)) (node (lf 990904631520952460) (lf 7379517380278345973806) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792429645) (lf 1130538759554515012) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95667109314694) (lf 954870333587488792) (lf 140748494602276) (lf 95667109314694)) (node (lf 65424767508519) (lf 7822203197156533583896) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 8265096213702441074752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 64329148440629) (lf 882782497342357516) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 48929945346069) (lf 1080971124496269356) (lf 1062958370958917680) (lf 48929945346069)) (node (lf 1466523) (lf 112161863598126) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 1130534357884059662) (lf 6510321749) (lf 6510321749)) (node (lf 210014640652382) (lf 1098956382188994574) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88255274414894044026257412) (lf 10200743952) (lf 1153049061244076102) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 7379472335485979164702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1130533259848810532) (lf 7315693605) (lf 7315693605)) (node (lf 3260721) (lf 1044917583901622294) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 891820483057057824) (lf 11208351879)) (node (lf 35737416622125) (lf 109956397858832) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583948873) (lf 95663283617838) (lf 7583948873) (lf 7583948873)) (node (lf 9298240007368016167116) (lf 1130538760896692312) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1543675923) (lf 12886237248) (lf 7969885242734605287460) (lf 1543675923)) (node (lf 135801968320663) (lf 7527136356769936703512) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 1135030259721961550) (lf 5973401685) (lf 5973401685)) (node (lf 1103514964915290292) (lf 7969885229540465754124) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14563877013) (lf 864790095440904244) (lf 140753998102576) (lf 14563877013)) (node (lf 12685058221) (lf 138550545711156) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 1130494776001740822) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 1153040261392826382) (lf 3187075) (lf 3187075))) (node (node (lf 12282290311) (lf 11543085072) (lf 9076897081329353392216) (lf 12282290311)) (node (lf 98531217785703672605851654) (lf 810734799580200990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 1130533259983028262) (lf 7449944167) (lf 7449944167)) (node (lf 3408193) (lf 828744798566744086) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624254603) (lf 107212584452112) (lf 1108004263508508704) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 86871619387416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396644405983100600336) (lf 9298059832039456702516) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1080995317913796782) (lf 140754334629998) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283269) (lf 1597526) (lf 1153049058962374692) (lf 117110136283269)) (node (lf 3825639449) (lf 1134990677303214104) (lf 3825639449) (lf 3825639449)) (node (lf 123709622493385) (lf 1130511268005314572) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986913385) (lf 6051207674188580175886) (lf 7986913385) (lf 7986913385))) (node (node (lf 855771350710796430) (lf 1135007172595253302) (lf 9003074058645175894072) (lf 855771350710796430)) (node (lf 12953575599) (lf 131954281152576) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 137999715434528) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211535) (lf 7969732111551181389844) (lf 3211535) (lf 3211535))) (node (node (lf 11611234443) (lf 819741997224149008) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 9298077834343338311710) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 129752774836272) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 8560262110191096102934) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p34838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae624686b88e671a7c2e88411080e104c036807300ea488c32f87330e6a44ac0f681f10cf617ec94885810ada1a040fe82292676094c1c181352656033c06c847308ce3c047a08f39099a335299dc07b01794a4639a869f26b64cec9484e8d819e035406c8e8ca52308a404c807b04a61a02895d29122530364894912aa6bb06c40ff8022a6b70e643ac5359857e07629abc37f07394d5600a85aea6a717c48efc3ab07bd45de8ef870d0e1645da8efd1830e22477a9a8c5fd0cf54d3e1d5805307c14d361408348a6971c0c3809170a69306bc2ff85aea68f03942495345847228b2911c4390cba1a7c3a9835b24460e7499d81f1045129e653c8a450d86290253cc6c50d8e29e29a1c4a526591ef642887bca68318340eb933fa46a20ea99ec85d0f713aa606b80d91d5121be98f8806901f21bc438880ea447488c340533b83fa1a0299cc013003202f299bce090dfe383299ac1fd04a54cce2268a5e9aaf38741498d56a6631284997c86710272164409532d8762104401c83d0a61716bc38f86b50a75088e2e7869f0e5e197c111843926161982995d2ef13e906fe0d2929d037d4ca61b5838ea64f182c8a8476b90c61dac4158578a64b219c42bc7170edb1db442b532386a21c9a990c3a907794c7e42e87f6a63b065c541531b8a4e14e421f41bb834a06ea98cc05700ed4c5e129867ea62b27544e4811713814c4e1aa8726a62317cc30e422384461a7c2e7872f0cc2197c3a9931106724a1490586daa6231cbc34f87510afa15ec3a9835b0b9e4c4c21f85370d024a14911927703fa4c42989c5cf08661ac436c86db094e14ec19d920a8d631c7c35842238d3e173c39786610cbe1d4c3a8835b0a9a4c2c2c082230a5a14bc3409285244649dc988c6db05420d22987c3a90b6e0ffc1de530d8ef21e7a985c75306b61a04942922324ee07f436d82a504511ac6358853aa6130a4c2dc802d03791f463d3885d0fa14c1e0fe808101753a2606b80d11d114c1636a8738a6070384081409d813a0024050523d870a48f297bd2f70af14c062a883c3087d4bfe0b38373022205da97ec16706ee02b40bc52d586d64b5297dc6e90e7d4be61ab86410e554bde1c992f5905a20bc3f252f382d2060a978c4d3253e1e4a977ca9703122c6a976c197032229fa39dca95032a2df21d3c5550e75042e38e87390e761abc2e785ae820b0414005810a874b0e9c19583a48ec7010c1e64761800a1d8c3b052eb80ca4ac2974c74525cf48444145145826601ec0bf512ba28a44ac3849150a2534b9c894870722954b9e3888705225d0f2e2e583caa5cb16e40dd52e38966142a970c2df25994b7e040824f01754b7630086af05aa1be296dc28906914b662a88442a217442c382910ca22f1c443839116a5af0a0417152d586a20e4a969c0e102651f4e42487d2a5a30ec40d68045004510d62e8843507a534f669f8d3d0a754b3e2ec8045079d1fce41387f28f3b217c3ce52cd8d5e1be23d2c5f7258d1da63b487a4a597008c042c16d01092076424881ca593020c05e43e787660f9a963c3b307d14b162fe860504a94af61d992bca587070c01152b9803204da3c7d2b90f1d4b063358258a57f189433d52bd8c0a0fa295dc1af03cd4ae6438882881f703d407d8022a56f169436d52b583fa0962959c55109714ac630083ed87660fb2957c3b30c0a0fb2956c1af0c0a079a3bcc8510ef14aae1ae83a28fe31fc43c4c8490f114aa635786d8a54f153421f52a58e3a1cea40ac85f0fd9201643888148edf1dbc40247b390ca1eca951d21d10554a8640a887110c1206e417881aa53f1db440c529d8fe6209c3d1529b86b6499a94cc7ed10be20f294bc16902da02f294ac6c506aa1ca2949c6250cc14a462fd867a8f8b21bc43887c4a51f07f412a528d8bea1872945c1fd0cb6071411552898b261bd2828d2890e161c348285289a0a61c3c83c5287a0b241f43889084a50b167c2d2867aa507164c2ca867aa503159c912527f8bf61bd293ec74324f7484443052798ace19b439f527786b60e7293ac35b24e70c5c1ce520986264822938c2eb24df0cf412e526d836206cc1a4526b81c6008a934d2650721499e0fe822ea4cb0e5c3a252058cda4812931c32f04a9498638e83630cba1cf292fc7010dfe41e292ec05d01791dce3b987cb0591496e1b4923ea4b349141c85257a48a0e3a92ac1c106be08a2929c0b90309494607281828f8f21943e3524f876a0edc29d524d8916134a925c281248d49261a88b8ea48f07f41af8348a48b48743ef524394be02b45015241951606544f4523f84fa0b2291ec169024a060a91dc5c90c3948e62ea83d0a46f1e6c91ac85d0f4d48ce3a18683872e0e52340c6810b3a1a0a061c0a924290306060801101851f9e43d838f0ee31dc43f352318cde1bac3a048338ace1d123afc75f10661642917c745245b0924915c8770f6f213c3db52298cde489e2b58744a44b19b43a2522386fe1d4a910c0e10045487e0b48184a43b2194431521b80aa02f290cc7dd242f21c43c752158ad2059c336837b0e8a05e4909c8790f2f20bc3cb521190e221ba907c39d241b0cb4171520b862248261ac839ca40f0d7c115520586de159c3a2920387260e5e43788710fb90e561cb831b072948060b3855f06da05da8ffc41d087947f617a83690729) (ReplayFast.packedGroup 6 0x4e961c58302a7471abc379539f80864e7a9d0c1a70be207629cfc40f07a14e762589302a73708e40eb539985721be29cbc23501894e563ff938b03ad4e4e1d585ed09860f829c8c007002e175425783d0a71f20543fc538d834e050415e8119182a07629c5c8270f5d4e26295843ca70f169433e53858bf61bf49c1c5a50d094e0698f883aa6ff08ec0eb537d8b4a1b629bdc3a90b8212641df537980ce4af29bbc6af0baa16ba9bac49b077d4dce2ea84af265948e61d89238a6e30b14995411b87560f8408d878b0ff94dbe2f684cd07c10ba6300805b07d50b9e173833505d14db601986faa6130694984536b8db20a14334532b834e4caa057c1a70472075c05793698f561e064288780a6cb001c097532b8bca013c0ec43e587660f92935c1a701be04f415e81d9023a30563d6878b90921e2a15bc06107d10ace15b832d056504d609a8c7906ae305209ac351069a0d3c60e4131826a004c098522386da157c97b512981c20402371c54b0dbb13fc2c046698dc6165c36e46658cd216543324cc18a9e21a63a485848f6b152404492f90c8208844348435909e1ed20c2c6c50d8e33020c1c7530b0d02860c181850822104c0398075014210d439d4f618bb2073a399c2df05aa07da21ac35d06b210d43998f6126dd1cce35586a90ba2189433383c308721b8c399443586b20d741cd84349ec34db40cb8f4588ce2e82764c6250cf910d689484351d921ccc79dc07b012d079e35786da8143060c0c28411082601b4039858701421d341cd83592252079c21ac6af0baa1b6a0f3cec9051a1cca050c1850822104c03980750141060e0c28411082601b40398075086a060c0f681e7014118b62a78752851b01ec04d854d22564cea050c0a10a9a488a050c0a12445079e0c1830b0622079c895854d01434cac05085d50e65079e2c3874f03ce16042a6862c83cf161c3a7874d073214b4297926d03ce3cec05e801901020d2412a928505193cee1e2825b25064a149b441e78b0e1d3c06086811e764bba0c1c183073a0df41e2912883070ec4911851f0a4a149c2a6932b1e7202842cd85930bb23a3489481f71eb6060c16f81e7049e3d127adc385070e079a7a4c38305c13b362d680229d93033c7648ecc9e8f03840974f45816e49ac1a44ecd9e8a3d1c3858f489d933b24388870d1eb53b267ab870f1ec13b162778a908d1302245cb44358822104c03a84350b12035406c8ec51d861cec1c083a324160e74185870b0e0a3b2c76685d50d5e1b6c93f872f1d923b1c3448ec50e764dbc1c086a5073a0c2c38587051d963b34357927e8e67035406c8ec51d861c2c765443580ea10d4399873aa28b01ec05f486380f602ea21ac18500da01cc03a84348df701ec04d4435886a1cea37bc71d0ea910d61ce830b012e162400c816d22890f1637b859f0df50616208841300da01cc03a83c5030a0d6c21a936507020e8c905839d03e20c2c431936b26db11ec54a536b832e2d6c9b8936d26d608ac1e181fd020a2ea45a384f501d609a47c653718d0e08cc93e931d8cba1d4293ec473172d218e1ad838107464dc4319936d045207e40fe936f0cb21d2c93e8197168e2db45ad8bb704fa0dc437586c506aa4c4c431886110ca21c443987d50e86146c194527d952a4c745468a99150a2a1c2a0929506e21bac2ae927ca6e31a949b7ca97032e2ed2928c16924a214ea9b6c43926d705a404c8cd5003204cc0bf5365886a01d42c45361835e4d7e30181e6886b06141e28411082601cc03a85870e9e10d42a6912b25de4d8479dcf3b26bd4d8603680c1260e0dfc93b81ed04a910d62c3874f06b610d4895862ca56b0dfc95a4f3b8d26033c3478f3aa6bf033c06c8f3c8c5b4d7c0c48b1308b62c4221ac3b10a964d820c2c411076201cc03a862d26ca0cac197833124463ce428f854b0a9a4cac0c284350bb233541165365882218b4039807526ca147c9115365876216042a5854d26c34cac21a85d926c518b603a873a878b10440398075078a1654316873b24464cae1d8932a8c5b0f14312862d00ea0d6c11581f1073a0e941bf83810fd21622995c54b0a9a0f4a1e2c3c50822161c03a873b0822161c03a835b07461cce1c08589a5da4d922c3c5890a3e161a1e2c41300da01cc03a873326560d6c9b0833724160e740f883c48fd31d3c34047d990f60ca43f487d8a6cf0b2479fc8750f9f21643e743c586b608cc1d8935d03620d141a1833726c60f0c21883c5086e4d9c29d80e50922060c2d786df260e17ec79f5367820a07f41a1833d0a52039c9b3817d0d021a143a5859f0bf64da636d8f3ea6cf07f498386850b3e17ec36f8f3ea6c34cac1ad87330822104c11581f126c14d9654a818916314d861ad839d06fe1a142fd9128a657104403a932b24454d6e2c9867c95534d6c554819b03222a82554d35b1552063c572535b8312065c0ca8bf0a6571ccc2088413076201b403980750a3e149c995935b07a6165c2c985d50b3617649b1835f0de64d829b1c22b046607fc04c5361a2523ce418c83851e7e060c094802326ba01ec1164f3f819e036479f8f3b0dfe3d029afca8d08e62a5a9adc54d0e754cae2a5873aa5230dfc33e52239e7244ac39dc73b0336065c544512b8ada160279ccf39032a063c53f4f39951206245864cd580f6026239ac16d0131)) (q (ReplayFast.packedGroup 6 0x29840ac938d0c8611340d18f250aee130c1c58a631e6a293c95c9423a50a1272321c5f305da42c486f838b0aee293c53192b90c85068602b83e703414ae63a783a4a4a70a5c56441a3a22e0bb40d1484381c23d1c09987bf870a1ee62b6921e8c874a0c30e458f8be64afa0d0c2ed03ee445c02b8077027205640a993050b960f3c21181a107ee068e8598f2d0716113492941a1a22e42c48508f2b21be3df41c58239009615dc0d18eb5086e438c34c8277277e1eec3dc87bf0b1e162c42192350f32190c0e981a104120ae40b792b9012d068e03c8027011a068ca10c7990ef54f361e885d51e654f169e28a5f089a3cb43888f2ea78b437c38890e0a7874ebc4f4538da72a4e329d7c0cf01aa3a2a9cac44d08963cc29c6cf2b21ca033c2278a5ea70f01e4120937781664da40eb5375a446437c1fc90eca6df20043d881d6a6970a5c5a85305a60a437c1f890d0a60b0ff41fb90cea5f71214972c56f0a1d4a1e858869b21c12b3617690df216243847be869b07fe433c9b982b321ce0a5c566525b82de0ae40985253a16607dc85187a50472012c86f85f1277e075c34c87ab0f5e43bc3c087ff0166477c03c83f11d6e10dc868522388060fdc8705117819e036479246b1a49e1ac208dc0510235442e2f2938c815f012c05750518326488a24bc5e5092d21162d988449eb705a47ad48718bf64e1a432c5e92729217e0a493c490bb014c9e147b586ae1ed2111c6250445216688b910a90a3414494347f780c61fda427c3b126ed212602993ae90730eac9b7483780a64f32417c6ff269520b60d292e4904f1c7498248258ac64bea0bcc16702f106e60d281b8836f06940db41bd834a06f21ddc3a907750f061d483c090430bbc92d417b82ce05ea0bbc16702ed05d60b3817483a7069c0e943e187560f820ebc1a703ad07560d381d4903f0e1c92943e387560f8a405c40126e91f0e41787c28fb720bc41647c18fb61f023c2c7db0f09106e413841a8fff209c3ff4787909e1e1a3e4c8590f911d9e432876686532194194451d90e214723e5c8710f9509fe424827e8f3321243cc480390a2202a3bbc85f0eed1d7642e875c8b2320e42c847d7906e164228ec81f0a391f0e412851c8ecf208428e441b9006106a194c7d7065109fe3e1827e800b1d9c00247658eca00123aec75d0009507e2d28660a83b17c4029844d23bd4f3e02693cea743014c9d042b787660ada7b0c1ad1ec11ae638f86b8a6a7014c9a943a78e3a0e9a97ec56925f91d8e1d88762a8370dfc93b43cb87620f2a96fc05f25bd039e0b580e6840f06c41034421876a1082900c1932401073e0d681ce879b0ec41e643d387620f4a318c7210c611ce638e87388e6f1c7439b4493876e124a0c0c1690301061e0b4818682ff05a40bf473d8e3a1cf21e7c3b1079d506630083eaa55b019c95652cf87624b3a930c55524c1505e85990a31e5a437c11c80cd145a28c41eb8a28a82b01340298f22a8270cf419b82e2a823047c011540f8d0e19ea119c77d0fd508b6116832f046550360748164a817101c963540980b60fb29bac02f26e9501e00c8096a80b102ca01c05b280317f496353ff88160ba61d982e8a7fb189432f44378ba210da9fdc56d0a1d492e1c1924aa7f305c405847f781c21fda9a0c28f020d1ec63ed87b090330ae409947f785be04ca3f6c41f088512762fd86f2892f069c11d869126810f7e99f860c877f020c05f43bd805e0eac41e883b10be21743f687f7077a0efc1f083df093a125c2b084190a3a20642694f5b835e3d6c0bf53f7a7021832408c86510214fbe39786daa6eb0ea42db9374a68f0eac9f746b18d624d1c29d53f580ce4aba9c3d3870de54fce1d483be83b3069c0ec53b5834e17949da53f186c20d229cac1a7279e09049ca532ba7ca4caa9afc063035e0b7c9af53a98b9e4ea29f7c4c507c14dfe0d3937e904712c40b0850c9033206442c8822a7db17949cd53eb80c20fb29f4c5b70bbe1a4430653e785aa0f123d3c85d0f4e4caa9acc6af0baa4d629f2c2b907894f8e35793e18c061bca422c6970c1914462598af10a221d24334440980ca1022254c4a90a750fae1d9806507d520d631086750b22211442f8834a4d7013c93553df8aa212ea9eec5f707c9210e42f88428efb21743be484790a2211a9edd33d04e94f661048096a77f069c9df53d7895e1432426c6750f621f6c426539f8b964e7a9eac20304a54e7e258939e8fab21c43ea8328a7a72a8c9e98abaa737069c9cd53d3870e05fa9e1c4c527854f462e386250d3a198a9e7c5e908a2477a9e1c3ab0be24f0c9e6c2bd27414f2e0af84c1806a01da1f4c3b30bee10341f444bd897a148426053c9852e271a9c9c05327254f1e1ad8228a78b00ac06f849b01d90f461d883d0a7874e2c1f053c1a3be02cc3c087faa77f075c13b933da67a1e9a9dec32f04a54eee2cb86f2a773293c52493b786fa0b84196839ca76b0af40ec4437876200fc21b5393a7264e2c969c1a725a54ece2d085a300454ec611a80bea75f0eac162936f27424e2e9c587fe886f10e41e74431886e10c429d42dd8e5e1d4a16cc2d905ba0d229acc4b5054e1b7a969c5ef26b105560aa92d28cff1a742f9867ea73f0ec49cf53ad8d3a19fa9d5d37d0cbd4ea6357872f0db14e9e1028348881317dc1d9840907d1) (q (ReplayFast.packedGroup 6 0x488c01594290fde200c94384868ebb02cc00281a10c56432423f80490ec2437c86890ed1d6e3dfc1d5844d005650a403c80df13161d723b0c509219e438475a901f1efa00aca1487f110bd142622684c5199511fe7498fb51fa63f547e88fcf0aee1134214802b285211fc27ec8030fdd08ce86890ed1d6e40843b0802b046650a20d0d30500b61e940d090d107fe43b2002c0050a1213f40af816326e63be47938f3305664d2a27ec0b30a12001479684fd1e5e1ff679680b31dfe4f7479584c52192298227eceff007204e49c68f2b00a213142f183e10ffa207427e85771e1513f627e870b092a4f329c6c2e90e0a3cd2284c0050c564e340af816326e6432499985089faf3db47e682971fad142628490c2a7f309b4902538d8c560014059938d277e4fe42268fd1203e05c458753f9a192297a9dfc56d03014e36864800526851d8675b8fd300f24fe20d3c04b034e3dbc74c8fb501be009c03c8760a70f1c44861534394c64ccc965d0df0aee407a872c44f089a4392757ca5f089e11349c69070915312d491c462b80b60f9a002c0050c564f7479583f71e5a057c0b193731df20acc8648f271e660a5c4f1462b80d200140f780050f4a00e42e583d1079e15441d880b3282e057c0b19373268614048648eaf0be6187434e84430c56107c45485af00460a2c0734eaf8566432445492cb28c24ebc9fd8eaf2842012c2f885f5089a18749c38a3f0d0e08e417e93bea59705fc0c08335066e14ac07392ca9153228422e88a8a8c3281c22e8a0a9d5f0b9c15993af27f65084757844d1495505e00280390b960f3c1e883b1016607d4a0b54219d6a3df487290e70196113ca1054178f4a06742a890c9108605940b880f528be05fc0c0912b066e0e1c2958085282e008c2bb88a8a8bf281c22f845d089e11345068a0b21ca1a842c3545da1860fdc862419d9fa60fdc7e840058166067402d805928760014566545b9e5e50c40b193731e4e1c347994bdfa1c243ec7c0844d052e2f7aa2cc41f0109515e6d98db50a75514e7ea83f91fa100169ba8163287a057c09c945307560fe40268fd51d7242947c082bd01be05c403c8027034e04643c58004a4e30e0c93854559faa05c4811419d833a0f541fc93752876057c0b19373089a43247c0943d056643eca10c297147d067601c80b3033a0f9c795419d827243241f38fd126ea3ad4a1c815f02c601e49118f7d159a50f4013838b02e20234a10819ca8a74dd4870943d26e6513638690e6a7f73f240b89016a75f3f340b8901a9d5f0af415f8fd88b174c842c591de81674fec02b8eaf0f4a02cc01993aea7f7015c75787a5016600e4005930502b204bc099838527f6487a9e1cf2b07e23ca23aec75d0fd54ebe8648a5f27863c2c226901ea1934ebc78580cb1d313abe05980330072009402b90c928923abc7978f2b1d163ca42f19429102a20f4a1f869b1e493abea248057016600e401990c9289a113452f80d101963abaa26c02521c23ad486780cb00f210a4a1487ef0ef20232a24c05707cd511e94c943ea84f4cfca1f50c987ce3ac6a1390e107fe433a0d0c40307fa434a059c05703420f9ca2481ef03ea42b484e8f27218603442f8804b047211340eb936f26d21eac1f887811006430405985cb00f20f3c75884230872432480d8699288e4efaa24c05703420f9ca24944d00ed5146a1f85b7005e20f440a93f2a89f438479590a121624a1c2f293ed246a20ec306943f0b66433c21b90e2a89b055c79390c3089a406ca25c0cf14bd512602b83e728564dd2a23c1930905511615c8154a887139427c8aeca70f3c9484d90b91d5e012c9c3525ba4b63cbc7958f230d3650cc9a9525ba4b612144039235263e510c87093532149510e9f690a1282a51062f191dea7db012c9f6525ba50e1a6c85285f126d2496c9c5543f8b6e1832a1ed0c707f2430aa1dcf2f07f23caaa1cd0b107f242d2a1bcf2f07fe3ca2a1ac5e30d36477ca19c86f090950c679684031e5d4da6025823903ae4da405a542f8d361a4c87c41a180ae50ac0d0538ba6a62bbe9c593a083430684577542da6d2074a577caef00ae0f9c7858843203e11349e2c1ef27892bbe02b8aef2857056403b542988524c3aa13c3f907e2434aa12d4151e5a42cc9b790a2a78b3c2c80f9017203201349b7c5f10472494e9b79352a447108c214842b219e438c87bc5d1079d32be34d869921ed2bbe810871120452b3681183f9203d210e81083f7203d142617682b31efa4d2c87341a180ae0f9c17681a103de14245668aef24a6143c4218caf089a3c947978ef907161a6c9114caf85da2bac0a38f791f020e2c34d8caf2572333a929c3e705da42c4943838b0a1e210c7be9223828e488a577c3e705da494c5778843278a2bac2268f251e5e0e2c34d9222a78b05340a38f7e95df2e142268f2d0aee0534577525385da42c494390df071615dc0a68aef24472b7495c8af0959b445c0ac93c48a1306840f7805707ce4dd40ac850907f20fc479790d3089a4dcc9ce90fb05da3e04159814724a5142602b83e726ea056491182ed216243841c583ff219e4dcc873850910863df41598147052e2b3495c8ac68a13439c176850909623df41598147052e2b2422e8aca8c8750742f8823926dd068e94193108343068417681f7222e015c1f3807714be) (ReplayFast.packedGroup 6 0x17f487c400581660014046819d0ec23bfc02c92bd1e5607bc0f68f2f1e4a1a6c3cc47fd8c1a50fc2da87111e523ccc9b98f2c8f333c947938f0b02820e2c5768af115ba131495c850f1e591d860ce81ef01660014046819d0ec2016495e81ed0f321ff2551c0f701cd1ff685887fd2185217e015942890871abc24e47fda03e05c40a0838b1546262c56e47619faa016495e8fd10bc6013422691df0ff6200c0f687fd1f96034434d92fa833b023400280b3033a1d840fa8f231dfe3c9c15e8f251e1605041c58ad1276e2b723ccc44d0f322baa2e0c5c127e51d8600280b3011a06749ee81f5108611343b0885f03ea42749e2814115d5217e026936f023242b2421c1f527ba428485890c3047236cc7e8901f02e205049e947f18fe22fe40888c988fe304540898be68f33332c08a8113192e1e645fb419d8fe23c8c0fb80b3011a00143158f2b1dfe3c2c88b88491e6a2734530819d02260b3c0bf8a028fe318ac04680b30fe12076240860d084620723f8c78503421fc422690e12142407ca2790b10bca05c475a8079015d1fc60d08a5e8f0b3f4422687f08eff0ae49c5419d94c20454524408d833a02347918059257a07bca1d408d8166067477f8005011a1dfc9ee93c3273e3be49b98f331e5617c40fa8f27056604f414b926b07ae2b223bfd43b1e5e50dc17493731e6a1bfc799419d833a07bc0ce8059257a0014758803900ed1df601c875d8b960f3a0cec7850c56023400280b3034206720d3d42d0169068606780d1203106763ae81f5033a428484e9017089a14220cec75d03ea067422690c3203e42c415e8141071627249db89ca833b1d740fa81a100724dcc2e5939f034e0f3c1598437084606742f8885f0a123dbc3be9028833b012480f90b125ca438c0b882390d3206720d0c1a10a121dfa0d3c1f5273e210c2f881a710bf42b49d79368834f0eac41b87a90a12069a421d0c3203e05044df475d83ea3f343ae8fcb1f6a4dcc9cf80d11eda3f5c1598147138d1fbe29585848f0b18ac3c280b328a60014a1c8eb1007201dc0088acd009208e43f781d70f561ef4068817126d202bc22f844d00f209d49ec8eb48fdf17942f890e08f0b42841fc90a48efb04f49e445098282033c4e8448384724dda058c0d126d1023604694311e5a4f741fb8f2a811b02c4315808c833b02d42418785101902c605980050c5651740ce8843019e05c40ce8843028227040bf877d07020e2c4e540058a12058c0028f27016602c43f781ef1e5e1c1c79a86030de61c343578f328fdf058c7938f0b1dfe3c8c15e8f25222e0e2c9dc40058a1218ac05880050166217c0b181ef0fde3f4480f90c32142033c0b882bd14061e64524485f82c6057c019885f009a1134a2590232032178c068869b23be1fec98f880310761204a1f860d0846207480e47ef889a1fbc52f80cf2036046480b485f9fa243847be901f2186012406f80cf02e2442c850805910bd262e1c0817e90bf280c7ad85ff1d5d142631585091e5602cc77f8f2d098a02c4785911714c11d8602687611f9120762d883ce8ffb3f4c7e687111fa9142631580b1016614223f8cfc900963f443b0d36f1f9514263f787612042142480f4761819e1d823f7cfb51fa2033c9994799870a05fa08cc2bd271502c605980b10c563ac40f7862b0231068686183f1218104663ae93c303421dfc0b880cf1d62058c0af813902320acc4f6845d089a433c7be90c321ce0a5c24f8a410a02290a08cc0490f3211347be90c32142037c15e90b1023208e460a81d28f3329bc503817f066a0cac1c08233055a1dd437490ca8f071a8430e477fa03a0fc480f40b1800a00cc058878328763cac2e583f707a23cb4280815f02c64dcc77c8f271e660acc14b8799272a1dfa3cccf271e16172c2f9861d1e4a445c350838b074a28e23c1c05b0f4a516a3bed0b307ee42c23bdcc5f022e3102119c5f5274502c600280330c5602c40af815d26ea51742e583d101fa02cc0ce884302e2033c9ba945f02fe4efc1c283810ef902c63158005006602cc058816326e60acc11985cb07a214043bd901f1ede406c814844d052e1dfe6428477147d1dee2e5877f00660f3c1e88551086e05c406782b328c205fc195838507021cf41e287550ef643323bfc2b31f6a3f447eb80cf089a28fa119c0b126e602cc3158163056650f4a298acd02e208cc0bf8381070a4efc067877d878a1dee3ba845d089a293416090e88eeb28fc17e8a5284672f7c1fc944c833f0a1c07340b18c5602cc0b2808d83ea4dd2002c13901660014119815f219227a4864808d286e4f749e1408d8c561d74024877507e211347598f7b203a01e4013817101621dfc3c187770f320234234819e8eeb01248678eb5203e00ac214807902e202343ba877b0efa1e64058845d033d1d767e883f11f9d08ce00280b3034208cc7458f291dfe3cb43ae8f2b00a213143f78f2f03421ff23f7c02b0bc650a49c783e08ebb016c3d2938d1e5d08ce11993dd000a0684059875d21be3f4c810844d02e2332c5fb84cd02fe43d41c283c48ebb432411993dd000a0684059875d0a12407c3b0c17126864efc501475d9d263ed47e88fcf0aee11342148ccd198e153421f847f8a561602119c62b000a068405990c908fe01243ae80350ec2113428482328ec3433c8708eb52596)))) (q (q (ReplayFast.packedGroup 6 0x21c0da8213045a012650b898b13f1009e8aa80c900f2402c024808701be009ca0681f1220208b40d28213111a022c3bc876493ab101c4ea4cc7a80247b260ad3dd23852fe642791e497cf016c1f44af9a55e4472537c0cf089a13145374add8f121e8256bc71123c92b4601885b90c1a20f440a879d264206ec211820926d929de34d915493ab46947b2844722a9213e3889180903b00c49f981bd092a4d02223c5e515b911062208523088d201e91a87fd2742006440c48038be2014c11d844b24a51ff62f88053246a1fee9d881d68fef196435247998bc60fe48ef87fb263e200c41d881c895b17fc95d44a9a88e217a248c4910d6e039a0d0c5e3107a20ec40a931f261e116c8ef40b3895a12a2002c005034202ca3c2c051268d023630192e0800b0684046800513aa3cac3c28eff00a20fbc0f781ed1e5e3c9c79285e30d361ff441d931f23be1e649ca478583423c2c4ea8f2b011a00141f781ef03da3cbc7938f250bc61a6c1c587fd107e1ef413b823526be1c1c79a4643861a0e7230fc37d073d120601584290901162e2bc8767105512062408809100e205498f858a8bdb1314321458d85020ab2284c2050b5d12160738022834302340f6808d034207bc80d90230e0e1c3481593e3205106860678785009a1134046800507de07bc03a81a10c3e1044427858d218e14243fb90fd0bda1c0c8ef90fb0ff6200c53b848515f243fc1118cae94ef15bc28584b315a11636026844d0bc61a6c8ef87fb263e211c41d943f0c1a43042c685b50e0e2f9c86c90db1086435a427d0b5215e42b42f187070e1a477c56b931f1829187e026844d07aa06bc1f78417218a43b485987070e1a178c34d90f521e6477c301884f10861fec30f90f1108e2f9a0d0c00500ea02343c2804d089a0fbc5ef81a1286a29da5f3c23d0ce92be622690f9285e50cc9e74af1896a0f4a284c5091fa91fde3fb8ad19f02051c4e841a183de07b403a9023218e06840a689d094f7167432f4785811a00143c28a7b15a207b486187070e1a43a49f190e695a30234002840b0c0a2b440f690c495a31c1c38690f5274643ca3c2c08d0f0a27540f790e08f0b023430489d503da1e1205ac049016929ee53d90e1082a437a53dc40b081a43b253bc71103da42b24ead3f501191e9e1c083a2816b05c405a47998e0e1c343cc8f348f0b4e1c870477f884e4c3a321c14513a917be02793b489070a9c25b41a786fe0e820aac5fd07d9023600283ef011a1054206861b0c2607d40aa8f23213a426c85090a30e1e1c24068844d215242ac42190a70d2629ca0aac1551e4e3cb4795870f0e123ccc79a86af10861be49ca877e82ab012c0aa90df0c8642ca0aac155077a430c387870921ce08cc5f34155a16242b49c9870f17f22f9a059d1171e150236002806d00ea01cc1f781f702aa3cbc85290b501a208e41de90e10816101c04680b3090617bc87e83c51e5e012c15c9455034d120e85283bd21c20234a2a80b0816702cc2f793e721f902ce87680d1009602c4241816f00f204bc7a38eb901ca02cc27a84f909da29dc53d87618a9612e21dec04b0c8505560fb800500ea0fbc0aa83bd1e463c9402785e50d361d8479588491e6a1e1479684111e5250fc41d923526551e1679584db0e16131420b8f3326b2210c77c9395027e2be23b0c3ef0816101c7968f290e0a1c2c2db8f351e66125c4218f30877b00140fb815500ea0fbc02483bd0ec2426c85080d10d3611342f191df0ff64c7c401883b090a50fc84f8411284a131427c89d48ec3001403a83ef0bca1d843c293ed0d361ebc91a87ff10765074a1f90df0822433a3c2c3ef21621134424938b27ca2f9a3b0c3ef09b61c14385841717ce2fe406893ed0f5e1ffca0e90e726b2210c7be90e5027e27421dec3ef0816101c1de90a30e0a1c2c85590a90c024e8a1dec5e515e21794382870b15ae0ef49f69235107650fc30690db21b243742d885b30c024b3435790d5060e4fba1dec5e5215e42f485d943f0c024b3441d82b90f4d05560fb800500da0fbc56887611a423bfc7918f251e56179434d94150f0a3cb42088f290b6e50fc41d9235263e4e841f082b90dda05541de8ef88f0b1c149f38f348ec300140fb8ad100ea0fbc3c2876121364284068869b089a01342f191df24b64c7c41d943f213e1044a128bdf89f213944ea476180ea0fbc2f2876117be113494390b121be4fb42089235219e305641d943e97bf0fbc03a8761009617940368bdf05720554098816f016242c48598f79283a219420887f9263e42e48578815107616dc017943f27e61a5424f90bf216e088c85d4bdf8bca0fbc0ec938b246a4a1c86f883b082250fc86747618bca1c143858bdf026205bc5f38bf9016211343b04bf9809642c485d8865108642e25f3c04b21d2190c85e4bdf85721ccc874844d27152b4603683ef0816101c5ef8ad11dfe3cb4382870b1e6a4b747994bdf9f92428c382870b21564b748544ad18bca2b44578d0b321a22b769f6869b284d2b462f2804b0e0a1c2c56885b715ae183441e883b102a48d440593ed03b23de4a228fca95af1a3c34d90b9217a210c85d4ad19f9e436c96e90d8959b051416084c715ad1e664218f328ec30f14874419d8a9a10f2059d0d321da006407080e51f02126c4e984b90aa20262046c44f07da) (ReplayFast.packedGroup 6 0x1e048d293730b964e7c99691f11f560acc2808297027a2b123c1c15926311e0628881f3220200c42e2802703de44744ea82ed22aa043415e881905ce1ea43ce884f037a3eac17f815f0f062722181c37d241506de1f883bc816b1444013841506063d940db915513aa07bc88e804b04724e6c3d58781016a143a181c0270a2210544ea915500aa28ec01981ef00ee4f2c84681f3223a04e40ac8fab071644048058293057a20643e88302947701548aa8ef301ae009c2888415147607cc8aa8ef301ae440411682131432117450f4a3b804e144420a93cb1f561e948e182ed14be0fc48d2937323e207cc14b82b3147d284e0259237273502d6013915502b2423405a900a94074fdc8ef49ffa6424a643064511a3ca009c38691f126e646948aa89d50d360ffca1f84a910763bcc288840b23861ec488e84471eca1fee02a807b0ff91ec61ff91550d3612a4779943f10764c7c3fd91df009a1ec2288c511220227fc0f5911c93ff4554013870d23e24dcc8d289d507fe1a6c2548ef3006650fc41d9235088e20647b2900b13f30154a15451193aa4554013870d23e24dcc8d283ff0d3650fc41e879d23ea20049848031037a3eac14782ff02be14424eac02713aa47942ef85e323da50148e149d5804e10540f7911d0be217ac4e6d1c3280647b24e1c029042606ea427c02f052606f240cc04f057a0762400c0270b6e16d48d2937323e11fee8aa869b0bc611343d8cf6515a207ac88047a185020e0c172478ba58e17f4352478986be499a279c37f24150f863ce883d0c190a36302940a836f113460a4145889a50d208ec54b0972041e294858081e300c42e28765052603763fa8769037901260fa91e4804f47648aa80dd238605148808027004a00e401a8033234a3eac77983f30936084c2f64027a3b203748e183f723b2009c06e91c3028a04748f2910100ae455402485b10b8a170c8d291f1082613cc454807703de0f447d58139223a12540168107036e1e843c480f0820f42348ec820904263bcc1de80d90aee3d941468a62809304748f2910107c21e2c08391a501c200c47d587650fea1da40de829300910f8608e91e52202455414783e102a6055c7d582b3005a17240de879b0f4648d43f991f50eca469420981ef01da44748f680530be24dfa3b2c49b27e50f8602b915500ee07bc209911d234a0ef40188f65037a201c3cd410780ae1d943d4878b234a00c408387f50ed206f41f081ef223a20649d043e182a6055c1f0478ba2aa104c2798a3b0f070364846476580ae20543ce8107234a104c2798077037a054c0168faa820f00c49f9849509363eac0a9810689e7015c209807703ea054c1f0d18105263eaa08ed101109e055c2dc83fb0bc6015c8aa81ed223a1a6c1de811d0c1905160a291d8823b3d94403883a81bb009c02b91d922aa03740128039006e00d401991a522023eac779849b0426047410984f3080217b208ec3ef0bd9037601391d901ba3d941d9805722aa047488e83e107de101c20691a523ca16dc2f2869b0c1a12a441e8ef3102a01ec568880b22023eac0d6922089e71e948f2411d80ae181496381ed2302103456b40dd804e476405183e1081a479408e80dc87c3015c03b815723022b5c057c0570f49009e05791c300b6009c1f491e481bb037488e4027815e470c02d802715f218ac08ec3ef13a9046e22b89d0816b033405a40af804e02bc8ec40dd83da213a057d00b1eca29bc8464027804e3bcc80591d9015e037488e81ed03de2fe206ec3ef028a440406e91c3080e10348d291e514ee179456840dd809e01ec02a84c50be20f8440087b10ff502be8ec900b004e3bcc0a2910100aa00cc8aa8077027202bc8c081ed03ea0c5c0ae911d23ca42347d5804f0bca16e406f80dd23860fec2628a611962063c08d40dd8806125c66340af80aa00cc03b813900f6402c388870f23ca47c48fa81ef0b92447402782bd015e1eb43d7878b0ffe03b48f685eb01ba047496391c2823b13141fb83e081bb16842d185f70046470c06e84c5023903b62f98782815f4ec40e94027a01647640138f65015e03b40a2c1f103e62fe2076c14500aa021c8aa9101045a00a41098a1907fa469401c807702721d948c081f502ba47947d5882d09e6037c3d0878901d91d9609c80390eca22a438791f08ecb0bb48808fab01be0a4c50981b705661e842ea878907a2125407745ed8b8a06ec94e93f2828b05148aa40afa3b24554057814581a64232057c07507de402c8aa80af223a05148c081f103ea44048f2820d8052084c2dc85e5105a1e7441e869b0c1905161768145057a0b9c4e440af810e17b48aa4027810e402c8ec915500f20324013820d02de01d4057911d0bdb07b40f59181220208b40a28213138502be8aa80af0be217948e1840d23c908368059155019242340b889dc804f455406480270419085e53089cd0226280a106d1d9041a298427689cc841b402c31591c307f617b48f2804983ea4602013d1550192028c043900b23b2009c7d5803502ba42348c0838b02e21d945018a0100920d6c1ce808b866e08ba024d1550192402c8468171071628040459101014639dc0248217041a27e49048f6103e6469420091e493f30d9c1bf837d13f627fc11e82bb0fb21d023b2c17f277e0e045278a5909c6295a045c0c90146)) (q (ReplayFast.packedGroup 6 0x316e7e9831723ea190c1bd855f06a6059c64e91ed0fb221cc43a81fb0f8e1f3c3b6922118b5327664e8c3f0a864a5443092112136489a853c55f06ba2e3c2a1837b214e4a5292dc46314bd495e1ae874d17f13f5e1ae92a49f030d743a683a2992f15ac1bd86f124ad315e3f88b0f0fd2315c59343a186b20c4c1d04c579d16496c62b8c970e9a21cc90e8f810c760d5c18b839d066a3f5a7c0cfd318b6098c7c04fd3862e4d5a64bcfd3061a15ac8728eb3192d3f4e92d93571fa6489a943d1a510cd496e1a5835d06b22e3c31d8b510d8a0dec2b58727214f218490890a6a44f0dec9134f818ad60dec0fd866f0e8a21dc3db8249015a334262bcc57062e0d743438ccd8ea20e9262bcb27062e4d5c7c08c5706ee098c0fd856b0cde1d1443b87b7199a09227c0c55f26ae2cf41bb826303f619bc3a288770f6e3e04124522986ee48a2912c357171d3c9e1bf92088fb31bac13e87d90e851ad635a84928fe31fc458787e915160dec9128b2724b62e3c1ae874d1e4e2e147e98b3d250207ec13180ad2459496e2b583570c76496c4398875243a4a7c39585151712044c27686e909a549ae908925ba1ca2e127e4c35907412bb61ac8f268fe31fc45c64aeb81d63ec23f8cb0f244a4ae4176874f0b0e136c2b5837b0fe20d741ac8b5117122e3c36286e915771c5c79487428fe32c3c2b5837b1e4e0e8c1be8b6315761fc45c28b3d0dd619cc7e48f3f0e8d2aee2b5837b15d62bb455d86eb015a19cc92bc1170e8e494e909817aa47f028c9605225951606345c5522383b60952910c27d06ea1b1417986eb05361c5416381b50c1207440fb51f58e960e928f8c313074947b62ae8eb0a3cb152497c51d986420a728e1c48b09be134a8d2c813094546060f18f48a2ab194c32485aea23b0dbc852c5632149445e374910186de1d0a3f4c7e9161d190e1be8642a1fb206c26950fb86160e7287cc1c105060ab287ad21121e7157475950f18dd61c5a407c48b09be1ba4251880f0e8543b62b2921121d30dec8524fd186c63f42873c54d0b0143962b4837b244943861409028a1bb17e430e50db8cde1d1286cc2810561435e2958442884b109425050d58ba20f42869d2570e5143462b58eb29cef151c38b8e770e51433e1c787dd24223ac2866c38f2193491439547e9a17e1fa2863c54f0e711fa63f48b728f9309f43e450c583a20b1a3e4c3550f91430e1b98565022e1bb40bd82c90f9e1e4a7e8c54f1fa1430637587431e521c5285fc18f13d142de24780e690b71dc442d4fd18e923f42855c7490b0d42a690e8728a14f2e24852c6e90e851f2614e87c92043219c39447e98fd240844f450a383824284397822aa1430704157509f86b63c9a84ec6c70e2d426e3398c96a11b03f435d82b0a05307041565023838208aa810c1911715407e5c6901d862e4ae27bec6e90dd632623f4cf7d0fd23a2a80bc6eb09b61c5a3f4cf7d062e1d3c5c6941b0ad60dec3f48fd30e891fa680b866f0fd1405ea0d8b3ca01711fc22147e9a8360d6c1ce837d10f21e5c43b87b70ad60dec4f48b63014e09a40bd824b057a1fa48964fd78e561c9c2a386bb0d8a2e1c5a88fd581fa0ac27e9c66f0cda3152690c5971a4131f636186c518f93df67be8a8a9fa3195c9524fcf8dd63cac7594fcd85f21bac75986c309ea3caa7e4c2ed06222d44375923e9f6b2e3c7d5c54725293e060568b849eff19b45c24ccd815a33327bec18913d13dee2b6923c9edf0d747934f6d86f61d0c7b2d21302f13d6e33987449e8f21cc79ad21d25293cbe7978ba29e670ad419e822a9e63151c36187289e5f19cc5a44f2da4f61ca2795c7171e531db443a47c38f8621e2793c37f07453c9627491b4894f129c29d4f2387ae135a77fc6f10e853be6375811505913bce9088eb29d73159c759c3751d631bac3a14eaf8a5212da749c54b0b053a2e18b83a49cef1db4433481b903621e26d9c6e50e8534862d2865e998f12cc3344cb1821a1b941724c1583b6094a5fcc37d061a0e824e1c5c513852bf60a98f4695f327444e280ad13812b7602e922095af17c40eb4a778dbe1b6414093f094df119c2398a6e8b830184a00449f893e1702537d321271e4d4a454c5d9115120762e2881c94772bf422b8b02943300fc1e64a158b72270a1e9c5d9008a0f4a501c37d241127562d285950dbd27362dc85df0d220f844e148a9808a0f42024c0490379101620292c68ec712c43b1484f8bbe1a3c2258a028df7171499081bb0846082437d4801808622a23e8c5c313851ec62f5937e8f0317149904409883a18c2077c28105c9012656e80ee804f009c02491c3016b102c3154049816a460420485e30091102605a918100924554400840900b2015488e8f6527da48d441d8510881310240198027016a46040b1807710021024013915507de10448d285110f6220ec88e923500a60ef40eb8f65046a4512288c69b07f21832204cef3016a46048aa81f103ea07b488091e5223a16e410985e513861e7c3ce87bd107a1a6c06b860d04ea0fbc1fc823b139902d601391550a22105405a8ef301ae07cc3c09101045a402c10984090f0628648e1803907e246923c0c10d22aa02d477980d70a220bb40f981ef220208b488e82e704260af450a40b5816a009c288841505da00cc0f7911d03e61e0c80582e7057a) (q (ReplayFast.packedGroup 6 0x166429c8527076210fc3318687088a0ce412992b7129a4dfc9e889511bb2373c2f183f909513b2622280250a720d0c0b583390a4e05b40d692d1006e10fc9a98023147a4a5c12992b701ae25349bf8ec90d0e1a744a88dd91a4e373c1fc844d009a12024a8c5f1047234b41f884a91a6925364a689510852113469652b799e63394226823912a128f61d98d01147a389a3bbc1ad006e008a047c777011d4abe2e3869d2621388e11486649c0f1fa46754deb8426303a6a5c25526bd296e1c58e22917b22f45588a1704c6296a558c25f04ce288245eca11117a28d245fd2b70cc122f61368a2690834c3404747f98fd2364a24dc053092d120e3129348888b11146fd884109061c446f54483908211146fd81690906100c6c180750fd1120e42084451bf605ac0b48483025a0b549574483908235843fc8ab109b605ac293853502da37bc2418d4b0972126c09f88bf117a008a241c16b0a4e14d4081848302012ac66b084451bf621043fc816b02da0ec401187051c1622c409f8d4b26b21c2c70347f9908211146fd80250ff2372498d840115614c6e2f2931b09b60d0c19885270a6a1c1470593690c1a1a1c3858e071c1e173c357872f27521b6c07f82a5097208a41e48664a6d34da441e52af8e0a382a3fcc7f9255e37ca169c2d30de91fe66b08dfb0bc60fec3c287f926d3205401c80351bde202c6a54841888a37ec420936900720ffc6f75369908233dc29c8527007237bc21f842900e62e0a98dc5b70b7237bc0228da8908321046fb4ecd82d605b42d58ecc908311146fd8cf7004a0d0c0b5833102da4c6c01181ad035e166c2d482291b52372401485b90bca4da4420938f0c1a20f43ce81bd265a12c42578d4b0532381a9c7c59b07de0fe41e88df3095e4ffc70386ff1c15210601284451bf605b40b5931b0046166c2d48331068606b411481af1b9217949b4860b02d21044420536999ee14e42938def087e0ffc25486870cc54c6e67b85390a4e0ec46f7843f147b10a4475444599ee009429c816b0a4e05b451e844500460ec41d98def1be610fc21483f113124c6c20a8df6a6370ec46f785a70b8e149c29a84db1c1e1a8c32f872f1c0e12dc24c8998888b06b41988343045216a451e9353004a171c222861b0cc6104c98d44458b8e11129a9c16b02da4eca6dec59d0ccd28f601c80250b8e14e41a183310a4e28f434e8625006e08a46de4a3d807237bc01a8037147936f621f8662947b33dc98d84291b52352c1a1833106720cfc0b6816903de07d412a8deb055a02ec1498d2b019628f2222c4450c3921063f48d82888b1a8c7074025908200942228ab1807237ba222c02519ee37fc4208445043600dc6d444458a4e14e41dc8445004a33dc6ff842d06620d0c1178b289437035c50d4025804a0cc41a1822f108200e471980371b7a149c29c84451a1a4a5c69c80c9143710a450d402586620d0c1178841004a086401c8ab11b12034c4ef4ab18a4e14e401c844526a5009601285390662149c19f8039006e00d42228cfd1b7a33bc9c78d0926d201bc0fa8ab119f20ab417f8c16a71f20b43d187f30efd4e363ce87baa70f157c9665353843210b45944dbd9b7a4d4c6864dbd842608646de537fa6fe08f411c8de0a6ff14e429785270a6a349c9bbc23b1a794d7e0b68169018921061988343045e14e429388411bfe33dc9bb84431b52086c215935ea6ef33dc6ff853902d6149c0b681ad25a2008c2228def085a23aa731cdcf047234b2420c8410a7205ac293816d1cc6085410c8cef035a4b440118445076634049b48997089a4a5c6724e6386620d0c1178e62a6df0db41c8535f82d605b449889330045398e0b5816d119e2344011484182d605b46868841004606b46de821306620d0c11788ce90830cc41a1822f26be3774686816d02d20ec41d98e331c9600ac2f88053108236f410985c503764dbc3cd4841908207cc731536fa46a4e6c0eb93971a7121066ee83b31c960ec471985b710821fcc42f48418be22104288535f82d605b40d7802326be34349b781eb1b794dbe10988d0a6bf4dbc9af537587c220b29b7c5270a720ec4222821512664da6215842719f94d7e9af821911a14d7e0f58ceea6a7085467748278aa60d8441352c183364b029a5c6470ca216ba9a3c5d10b9e12da303c1dd0c0d4d0e0d881af04a54d060cc89bea667080c12c532f87620ed421e46458c9e19142d7532b8d9e1b4c2d7530f8aba43cc9738578a5f307ec05592f8a60b167c2c986dea5f70e14092817ea5f30984970c3790ce648ba96ec6a104a94b360bc878f8f1e15e2965c9e72583064458652bd83b6095a910c5470d961cb49979220a4a7189c21052218916138425151ed86f6494a110c34f04be088212dc5d7039d095e12d833704ad08860fd8220a1d3195421e50c38aca43a285fc1db05cd31b617e82f718d9429e1c1909d83b6426ea098254a11b1d0c79482fd2139316e37491c298af0e5c3a147e98fd22c3c85f8b728fe31b143638cd28fd31fa458787f118ae316a80fc37f04a9327613e82f3014e430a64dc5432529316e593831718b6407c5c691f519360d645a84c9b862e190c1ce833516a22e2c9128b8f16c6157c2a18eb310e648747988729211a2e1a62dd01f06f62e2c8538fd30abe0d4c0b38c5b18b207ec32187d91935) (ReplayFast.packedGroup 6 0x490c51448a3867201641a1805504a605a46f98d2b07f2113462a8bf7014e297a3fcc7e91a3914d629a8e471bf614e4012834306721fe402c8055129e398c1298a3d10cb03442268a2c8ff305a422284371a961fe229cc53502d605b41f78539082237744328dfb1c8e253c6938dd9035e008c94b8d3501a211344514d27929e0ef494b8d34929f016402a8dd9077a34d2432c865129d348e0b68d2290cb00940b688651a47089c04b494f90ca0fbc012816d012e026410484230c9a246c450805900aa00142dc89491297389c6e783bd1a5922860b680990846025c104816b26a62284011894b0b6e252434d88af252e296a4a5c69b115e4a5c67348a1a52e22824a4c0311bfd246e6d48def0062382a450c1af067205a49a18e711c56253c450891b26fe029c69545398a72219603684448a73009401992ca8a6b105401285c710ca437443280250b8e4c4443280250b8e0d0c19c82551296252402a937f0a6a14e450dcce506860cc450881f3045114e66728331067208240fa8a1a8a6b2524003816d27b200944a480070b8e21944a58047086e01540dbc1b7004a05b404b82271a4506de29c852f0a4e14d46f08e371c9e06dc69e4d23a6fe0d0c19c8255253a296c67389510f3648d43d880d11a4d339e0688d2c94b703446914951806217140dd4949888a00cc01288650b8e25224a5c343067209546f98dc91c660f8c222803312934d4c30e43e39be6014c701816900aa015c6958ce71ac2114412087af17a61ffc03483e302262af2432c0250d3a1a8c7078445086e07bc4a889491be6380c6e48def1a56014c1f88864929325441a1833904aa11140b5833102da4dfc01983a303ea296c4a4894b0045383e01280071c1e4b2e0b68097256f196404c4e0f804a339419c86a3066207d41cf89e714b6383a94ec169018238ac5164e7186860ce498b4e5982da026432e80969c97005c9aa4e338bd217c46f04e0b804a05b404c8097084608241138da90b8a37fe990929d037535ce4f180eb137d35ae2f185b70a21359e2db932099cf17ac3d881d7048234aa4a6c169258225323bdc24108a21dec5e9425d86860ce412e8d6b1a3235746b38d731af2130c1208ce69a97352c7234ddd800e00cc2224d0d9e7226fa62fc3390686094c6958df31b92380c7058e590482133462f40498b860a64024489f86860cc40b68099013a00f41154025804a343444f8343066234e61158d3880cf05ac0b681af00ce008a69cc5390a4e05b404e8097007e10f244fc0251a1a14e40b5852702da00f444f805b1c9638cc6ee83430672015469c844d1bfe094c06893449c6701640128d0d02da00f4293853902d6227e968843d0e69009644f8d39010e0092254c3ff09511dde0b5816d0eed227e29c8527010e110c0b5816d01964adc227844d1ce2392c1d985fd00b64b2c9638e33085201cc44f8022a597016c01c8cf3080e166c1e752b7819627b2910c50507c93b269a992c69b5f15ac0bc402580aa00924a6c1691b5e05a44a64e69a4320e42731cd3507f234c2715ce2b1cb3113c2268e4e886b10d43f14e2b8a7214bc29385351a7a112c6984e0789d6044c6b5414587f205126d7c9dd032627ca684c56b21a2484c97f4d01942a33f69c6827499f308ec9ed87b099ef4f949d04ce788a2317a672cce7088a339467b80c700aa34aa672c0d3019a01546724ce7888a360c67580c900aa34724e1c0310b8a33f44e14a1b873a22f24a6d2cb14b112be4a684af07ea1004721494d9c4e38bc1fd8e2a895f391c1f98e58888b14e429384af035e33cc21f8445068605ac198816d19ce035c0f781eb045233e41d9802300e627a450d83ff129a277a50dce2f143636e267cccf91c5e36e472384290056084c2e281bb07e233f694e932099f314e429785270a6a1a6c6778cf910be12a43fa85e30ed22854a2b4cf99c4e36bc2f183e1942a16e41f04cef87f20ffc7134ce7895e06bc6798cfd088a05a40f781ed03d6342467c8cef07fe339c0398e0699cf00c42db83ff02d605b401183b31a02178c288883d102a1e749f981bd26121254147810919cd25364a68cfc9b4b03ac9104a5b94b63682257d297095d354e20385c0945714e429785270a6a34041099456895f0cc41a18ec904521114012833904a628ac257937f0cc619fc1098a3d142a1e8c3f98d5310be398a6a9c0d7111633ca51ecd350472376233fcda50472348a331c6250cfd12be19c834304a6234c2228a2b01ae0ce41a18253095e14e40b5852702da33cc21f8a3d0cc6008a679c16b02da0ec401c802294570ce41a18253095e11146808cf319ca034411c83b302d605b4331888f0045198e29c8527007210fc5158a2d08aa01cc51444af888a0d0c19c929704a612bc6798ce501a211349a244af86720d0c94b82530a72198c1988ec9045211140128527095e39a421f8d53256e286e1098a1aa56f035c6d294151a4617c4226807904724f02734c3390686094c06b816b02da00e49a980230b52223c342937e895f05ac0b683f11aa600e49a980230b5212bc9d6937f1252253c10993949aa736bc6968dcf0426113411c8c109a970fc471744af86620cfc1f783f907ee43546dc8e59095e12c41098e691aa60ad414c892a92a30d0c19c8d4a8cc74a5c331494d842636ba331c5a706620d0c7648229004a))))) (q (q (q (ReplayFast.packedGroup 6 0x54c1564c5fa44e48fc6d74af186de07f41af8351038208ac31986590c92194c0238f610e562184436877116da0e44482890118be2bc41c38b189b07442c9b48d851b0536ce1c1812517420b942b38db2a6d32db417b903aa6bf36846d1924aa6b309c45da53558a3e435a98dc65919a9360e6c1924aa2172d1c98d910aa68b1c841008348a6370dac132835107261f7490b9211268a300498d534585020e1409282e50dca1d043398ba09c8f15ac723510b96da1c8c3aa910aa683317c6f9531b9b5e2c6286ec1232821398e1a88e63072531a686e8c68a62f0d7c1a482ad03964d72988c11f216d0c9e0e081f6847f0c9c11f82c6a61b0ddc0bc530782d60a0c9234f6d81723db273bc6c309ea39da97cc0a919714bc602f80bea5cf0bdc5b652d1a43e01ec71952cb8db20ac2957cb191c0e2e8294ec30105ee2b62944c5511c15490e90c8392a2ef0db41808e69145145d61e18440a2170bdc82e50dd814e302286dc41f1c65430601d8102a1430cf419783430a113db605b80229ec315245cb4f338506008a782c35f248e49b414285ae9dff15441e18dcf096d3b361e180fd0a064aca764c0fd1c051426936850906913a2665280a917d139c61b6836917d100f601e8f3a9cc71f7c90e87f88f6b09ac3da40cb9d123a740658f0e9cb34c1c43192549c9f0a141a44e47814e05e2721c597251138de1a4926d040216ba6ffc35f1bfd30066008c6101522f62600c0a701563002719d2f3243e017405f4e2f803204ca715c6d9212d389ea0484169c1f032c7674e0b878610f2103c081040d381e054856902f130e6138826b1871380e1e18503097937fe115829f853e0d226fdc26525a937de10084089be71dc41c84def8aca05e23dac35123ca1ed443683230ee20e4a6f0c3850691377608b8dd98aca05da6e9c35f03823cca6e7c531087937261408d30839b0d7c0e68db983fa08aa6d4c6770cf216ba537c47914dd36961ba90c083430fc40d0448187e2120210bc3f9042d05160688144909f0fe442745118bc61442223c3ff088d364e027910a9ac30de486d494b8ab2252a1efc18907bd0ce62e18338956309945584d5d86aa36926a5c56725f134f60cd93409a6b15ac7b64d3186be42822f6c0310bd91d96017876489ef13dca214d2d80964e6a13fc1ab04fd106e1d6841a9a3315ac68c4cef86ea33ba3c0c0310f012b5e0298ad6893f00bc24f4afd80ae2bf241cc051107134ae1c087b89a4f45dc37f87070e0a45d240fc169103d0b362e982cc80871754021477d88261df2691c0451ec134762b685010b0534661bd87429a0f0d8407e86d5056134160ed8f4899df158c77f4ce78ac60dbc3748c5714b533962a6857e871b0d3c135838c98bf15ac90b921102ee0b043a14c158aba15e2578ca610b5e1c7c142924694c3077433c928e94b70c041ca4a3d9a0e341429d4a31a5e205da515c337065608aa514c565022605da50dc267265126363a592aa929f15b43a78584929b15e4973874292971374926491b87063052451c125070a0b82450d21f0fd1224e19e832d20451fe61a88f308e6b130c78243218cba0e9a166c03d044e073a165c2cd06420b2a33fc8150f3a2072021c04315e1196e20993dc8a6b00c42e293f2895f015c070815302650f8e2e793aa87bf06344f94339853206f212ec28f0cd1085e029884e836f20546b3406787be075a023cddd004a05ac0b68067088a1cd421c8047035e008c1d981ef1141011e033844502d24cec03384451bba0094691804707de1cd421c891b02da025c1048423068605ac19c8253036e085c33f888f1126008a10bc04707de00946ee8067088a348c39a8423087205b404b8209123606dc965816b0cb625241d9840d1c5e008c34d88ac836f339c4a48a5a80cf01b4023c535008e1114672805b00ae019c0db8dfb1be635846fb825d098a29820dbc535008e1114672833900b20d0c02a8253036e019c02d805702d228f412e83e300d2085a1f1cd5d0472346212ec3f90806390a0dbc05702d228a451889fb00d2381c4e24067808e111401292af036e07cc03341b7867201641a1805504a6016c6f98dc91c660f8a033c44500b6015419c80590686094c672937f143628a45188a2d07ae28aa023cddd0a6a00940b680971a4610dc104806726a6011c02d805900aa015c002865b095e17cc2fa81b718be097232dc16d012e082439a8423004a348c48d89491295019e0128ddd02da025c39a865b086e348c72c853502d614bc29388a3129a3b3403b88a10766019c01181f7062a0c5c2c086db0ff2366c6c9870b1b21228639a802502da025c32682090846348c9658535095e246c4508db91c5e25262e28948929b377439a802502da025c32682091a464b2c29a804700b6016402a84af1ce206dc48d48a3804a3774965873502da025c32d861c8ff3253448045358a6a016c2058ddd1d9114e603b816303ed14d629a8539004a05a46ee87f9088a10dc67787e91b1a228c22692971a39228e0b5816d131a263c01147f99bba14d429c802506860cc419c833f02d2016402a825311461fe46e98d3127da08e434d80d10f56253c3de8cef04ea17449b9932d086e082451584b1039e07c415847f98a7214d402a81691a4e0fe43fc4d278a7214d4451833900b20d0c02a825302d20fe452fc0d1129f) (ReplayFast.packedGroup 6 0x50c602a933a978f2acc5e38d09184550be2e98660a85b077412b542b8de21d1a9d3c721274d50a61278f48a84f15441e184b6a84b16743305421825604a401153a985024ea2777d4211dae1c3477754218e061bfc7694e4f8e3e393aa0bc33d0406025c9d6c03b275950563758b6ca823001c05f540d86c2010c1d386891d5950260218b308d131a24598422184424feaa02c81b099d30d635d86d50e2e13d461a53fb869e0e4a9e0c5630de233bc270848b022a43f2658c56b06f6485c9088cb0a7370ab42eb82b09bc30a046f052158aca138490a53958a9218e4396538f86ae3cc29bfc8790e8d4d8e0fb805925754d860538d34a5f30dec7034c018aaa195439e4bd998022f6293ec8790f2e28a2918d2111a31430607c93aa92ab2d1c02189548f970dbc1c9423f86e248443e5823f0fa908760fd821c9e3349141c94f0b86f2092633782489ba70e0490f48c38dda122c26f811709a5184e1c0920884030c0446140438086080493086130cae49f23a0c2710729184e100804324c207041af8dd325f24f02100cf0b0086080432b872f16fa2ed4138904a84030d7c0e08db92462080418382ed00861b5435d8f19152a2ea45a38b6d09ea09948fe86eb10ae1f82100c04306be4d841908f0b1e321d6436986cf0daa07041af874127820ab41158095218206c4100802100264cac309861126921fda9b0c1c106be4f040199362a4fb49f45da52f980764d8a518c56514614a963ac92a4a56f218c0038cd4a4633c2c5be50a38c1e1a9278ccf0b1127224c5be4127824e4602785c35f00860c44785839c8c2707dc30980769e170c441af8335066e428c1d24e5986e248c2666c5a10b4e19ea655cd350dd632aa600c0c318c10bd62b5837b05020b8c97181df8dca04349c7404385ea077c021837f070e2fc41c18c930dd64be469a45ed8dd234d2021d2b7062233340ef837d26c24ab41c08337066a0d7c10481c11a6208ac15686590b9e010c1d286a300b2396495d859f18021b6478c8f151e163c4c24a83f90bd94d860ef833706be33340e0822b03ee1a8c1d2534581a240ea72cc0551cb148562458a3083bf0bd40ef8b7c9d130dec2b5937f244d32ae5f48cab194a3a2490a41df8622077a98bc37b2735077ea0d81dea5c70a0417041df83be4ade17a8b7c83bf0c440ef5057a56e08a2818d2f300ba487a661d21119dd32ce8178f0f0482411a4c0c6110b5d12b63758d3483bf0bd41af84ad1302077c1ce8c5103de32cc5f88e59014e3c6478887071a6932ce0e0835f05020ab469882f5073a260c6618cb315ca4b8c2768755210132ce0b4828101e648f42969316895b26041af839d095a4d846498c51198632e43788673212126061af839d1302260c0e081f71966324c14082e305c234c415685f5272a015c35785c9006a008c2d7816d268932ce1af839d18a207040fb8cb315ca0be481d903104d208e411d8cc51e22415c34e861b00aa4f049fbc03300ed32ce1af839d00ea32cc2308cb8810b0d2429b8084a7e317d437a53ef801202ea9f1c055228931169f18c448927124c29d53e78aca0dec677811726fd4f8e65593b517d14f6e1bc90a490db0de465c86730ace21b49158746a76b0ddc9da53d980ae04ca98bc35f06924c5c07c935ca73707f4129928f014619ac9cd8daea7a70e0490553d183ee4d8602c9360895b016425653b58cde391c9cdd213244d0bd61c482f4856b09ec15a5247870e491a0e6c65303994936270924c90db19cc436502382220b22581c56b25fd21b6055824a85eb48fc1388bb5247e0bd4581838303fa0d7c0e0830703b608ac947869d03ed0bd65db939b03fa0d7c4498a9520460d4431986591ec21cac436877116da0da417a8390a73748fc581c265168d2bee581920515f54e5614180e105594b9e1a88728a55f1d5482e51318dee368a6d9c1fd06c2195c39e82a504552bc63ee83949127224c9ac889315e20bb4184836f25ce4e52578c89315e24e5c1b783930fba485c9089131050236cc9574af191262bc29cbc34f16612bc65a389559662352c5d04893862a224c1388bb511262bc41b0939b272e195c132836103821d049e0822b055a4ed404a8093036203cc4aa806900454f369408ba091270c5444993c98eb2412a449caf10cae224c07c80f306c20704034822b120a4d72973c7dd242244c65b686eb0e8643862b38ba091272bc41b090e1112607f4578836103820acc115872f25ce44c2449caf106c20704156874116da0bdc1b783950fba48445a3923117691d0632b8892847f08fc3a053c581fa0aca9e1c6e50cd61d1a9e0c1c104592bc65788bb6a7730c7c1214221886a08829dac1fd27670d8485153af8eb241729d6c1c705594eae0e382b29c071b5470153a983b6228a9cdc3a7272f0d840e0865726c6224c07c82aca72b0e3459843a78caa0e9a9b4c65904553d6e2b38f5a95e30c54578523f8eaa412a0adc15b25e5442e1b68e069be737cc43d4af195e2442c1a8836f247e0a041c19369072609ac0ed8d0505c6228c08686e5178e15ac9c7cd1926ff484c0bb536987061f7490b921126d22c642b58cb19a3232c40bb53698fba48446d9523f95e248fc9acc26b166148fe1b7835107261f749088b6d1d722e826c1c0fd05064c42578caf126b2360a578d10b06be2bc414081c11a0a)) (q (ReplayFast.packedGroup 6 0x2772799d26d1e660d22193c315064d40d611e82392069525e9228394a4b3167c2c986d89e330d4478c92e6a1671fe41a892589d873b0c10d90b2a92b0ddc9c3539b8ade2aa49cd818d033228029cdc9c10326272a966c55f06da4b32965d39b2595524e17b89c8a9230be45234e2f802238baa47c36f0fce4292269c4d325295236811827d28de1f32a45c6bb0e7151ce1b99472a913171c9494ce18bae1b6a643cc8719c2322a643c6c5190d4b7e96f82d8a8f75194a3d85aea7df01549f78076a90f017409754858ba6073aa41cd23039e174c21e5481803e04caa08c009282151fe0ab92f2a8fb002400380bca8f7392c00e80baa8f307dc03a861ca8ef0a541498f9084b708cc12d495582422552a3acb7d031e2c62915c7e719dd1c667948718848f48ac1235397822e1a227e4c3111f914e0e1ba93969c8f0de4723424b8706092a643c6c3190d49f631d927c8a370d341a78c18847f484411f851b1d654c2e300930aa1b714ac86d4b03a7062c0aa39c7930f9e408aa38c31723e94e0e3c987cf270551be0fd835306514e0e3759022a4fb1b14393502384fa0bc48114c698b3e4e0a622c37b181349f485241df8706076c1bd856b1a0a077c1714291988a31a42568c08843f1ecc1948291043d4d6e949862526b54ff694193fc86430d8c190546d8cd65132a35c363069151a60e2822c9303185c4c05467845218942e9865ea8cb006c00a80baa8c71bb426f8716a8c3006400980be99c31b1c6704c7780760402619d461186631daa30c2fd05e6324aa2fc28905c5513e0ed8383262d0a6e13e829aa89b076c1c1928ea4d30dbc93454479d3e035c81d544381ae3ab2902c271240950e638f828b069150ae2d185a90cf5505e00c800b0131503600c8098853b485c908829ca79b19ac39f53af8ea2427a9d3c34d241d43ee1be90faa72f158ca15423f84fa08fa9b3c26520954d660758ba8a53b06b40d781f6a52f00cc04c5273870249ca938c1150d1148fe1c0923186b60e8a11fc6eb047d483e1b78982a18b195439b509b8fba3d1690890a499d71bac6754cdd865e33726eec61b0d55096e12d81f699d70dd4179827d02ce15ac68c8d350fb221d405181f90f9e43141294cbf9e8a2ed262fc35d073930e61bf90fa986b0df4185839e98670bdc637498d87022632612c1db24e12f1e1c181db06162f1c3cb88791a32489c372866b21352f1e185837b0ad636bc0bb8afb8146043453bca7712352b9612a830f14ef0cf4682498385fa0e424aac2871a0922fe18583a490af219c17f88569127076c1c0920e8e63028c48d425b806e096a344c3750de24d9c67745098b9e22fa191c1e304a50b5e16b82528497485c9088cb1067a0a72123c24b0646091a210c7c705350bd61b48390853b0dec62f413f84fa21cc43a87c70f9e1db414e82c9027e1c5a152c3731bb90a862c986da8403172436d412b8036003404c408598021d62021c2a10086021409583050a1104ae02182a106062df49cb8085184a510c9d7830115f502161508307247e2554150838305020d840428c010caa076c171823310861a92042c04312aa48fc1508893054a29dca2e838305020d8438e8689289a33ac93693a7069234140ed82031d3a0b8ca1c82f5025604a42108731055e071c042820113051cc638e86d50e62210c358817d25790bd618082f494ef0e0c14083610e3a027460086d50d9e1b4ca239417000e29dc94b891a854b010c91f8361074e1a24152489392aa48fca2e8892854b027475642a19872010c918929d054230945be8395072e2f1a150cc39054248fc1b08043054a30043448e9d26b22df2152cc3924624f3465f929d054248fc02186bb0daa1cbc1528ae518660e5474e904520321f8410d876d18694f3661c9231253a48fc1b08043289a30045be8c33207532fe150940d247d2f1e1b793cd17690a8661c80430542142661293c8854330e4918929d0086512c04e8955178e0e1c91f83610e3a05a49368c010caa1aec36a86cf0da62b946d48c33289e0a8465f8508a89f48c461c929d207548c64498c398622255491f8361178e0e1c1ce4bc79872513c94e8043178e517c738838d1632505491887dca8bf513c5be545d86fe263261cc893247e25541bf83a10e9630e2a2dc36f250151561a7821e997f18443524c3384d6308c61986eb186a159c4299211220130d66118ab30dd630d2572cae5197e32e464984f51d721bac795523386d21bac2b39232a7530c549d45453800e040a020c2b100820aba66ec25904aa017c99d4cab878a461a61ccb19187233740548caaa89700740078096a88f505c04b816d069150f62b5837b02ed50261b086d50aa61cf26d7c37b1b5d48fe5db923f28121d54a25904aa47f48fc1839409008648fc176943ca8130c4491fd447281248fca238b7ca89f0c44a2342f585ea2fc291fc26b247d513604e86891d3d512e1358b7ca53b4a745be544792aa51161ac9356a887224c904895506fe224a269c51509a5036e22780da998b08443934c3981862e82612cc39184a09bc662543d984a308c619835128770dbc2b38391072e3acaa1ccae504d62aca90dc25504ae080c90d52b38cd6028c12b518187864aca042c0231eda080c042412b82564602a1bc5cf0cc150d630186f8a86706c40d782549ecb489c1bd856b1ec9) (q (ReplayFast.packedGroup 6 0x2b646c095149a9312bc6a44d8180a61c1c72a4c3f9b1e014c6c04ad99c2a014c6e6485983d607c442c8ad88e4b1aec319872490b302d461f88589cbf0cec0f880b5076607cc390871f066614b429281ad0bfa19ec2d785d30d560e7469fc5810ded30fe05a8c3f2a46388261fc0b5057e1c4472f4ad986820cec0f581f105c600042d88cf7246a1c841a28ad904a630fca9393ed047654a469f55278e4234a411e95291bc530fe0ea8d2901a2289256cc3b306820cec0f581f105c616c467b85b5107a205491a8721068a1c7c0d6952703aa373456c82550bfa354c2d78dd10ba61dfc6ef4ad995b230faa93c1eb03e216c467b8721046a549c6f3823b1cfa54a62fe8684aa4f07c405a952295b302d46eb852d0a4a01d46c085810aee053456c55238e0e1c1470b4cf7a46a33dc6e54d4d9bda1c1c7064cf79bda1c1c70687111bf24ffc67b8df48b6307c40f9871d0fd616c46fe8ded0e1a38242eb87071c1a1c446fc93731be24aa42db849527e612cc0178d4c90931a3c70245b190761fac0f881eb03e60cec1a085b51c32376c2d88e492a461b949c98849057e0b8c72d8d6f02b212bc6aa8e1906660cec1ce8d950716051c567552383e607ac0f8883b0b6a1fac2d88e491cda548ca92c5fb2a41548e6ed88031ccd548638f86f2aa3f164c379551d8bf61a12a8cc7210e3e06b41d885d90b5d16ee2dd951c8b6307cc0f581f10e4214dc1a3852d0a4a06b41d98d6b1c625464736930b27fe16c42e985d71cb63994735951d8932109c1dd551983e607ac0f883b31c321c8438f833b068206b437282e326a216bc2eb87031cd5543e11a8684a6a3376c15f8345067617f412a8e67047630fc03a840b18862adc72d84c7029635bc2578d549ad70ecc6ed8e190e420d1429b871f068e14b419d8525068206b42ec8407261616bc73682e30bfa0afc12a8e67047630fa2dac7210a6e0d1c2968525035a16d41d98d6b0bb24c2ca874d6b8e4235ac6e68e130bca4fa4a1f8e1b0d0e4d426b5c3b30e4214dc38f83470a5a14940d68d6b261616bc2fe95190e0e38faa8cd3e90e0e39f26b5c5d30bae35ac2f2870d1bc935ae422870d1ce916d62da95192a3654746b58e290d3650fa6b5c71f1ad61c1c24e8e3eaa3b38546b58e12aa37178c2f28dd4aa331c8438f81ad076217642d785fb2a1d545e6e695158e0e379aa87d50f2a271c443828e20aa1f543c70b8e2126e6387637f8e1caa1f1c34a8795118e0e397aa87d3730e0e3a022dac5b51c2a39449f4870d0e2238a472993731c8916d62da8e1b0e1a39ec6b58e3926e61c4472e45b58bc61a449f4860d0b6a543c4018dd0aa1f200c6e68de50e224dcc6eb54fb86ba53eaa86c05300cd542e10a81baaa13012c11c80669d6f085475b538da71a09e2033c5e500cd4dfe2b5837925fa19cc3cb937e85af0cf416b54f786de150ca7b5507a5e61fa217ac2f705e954162b6950387024bca0dfc5c5037d4e960a093a4a33f467c8ca83fd236d4cf6029823b0f624cf4139519f87ee0fc48cf550180aa01da9a7c5f1269d315e1b7856318ae5302a7fc32b065a50649bc82e0878314c429184b6837f06fc1e054538026514aa7ec11106e61e3aa7dc74d0e7149c613e9270a9f309b49fd54f786a230544a6882b106248743b892e70e060e42a7ac28106123f52a79d32525cd53c61ad8642a99f09b41c754cb86ba1d2c1d34aa3a99e532c551865529df27d4a5bc46313d92a8e2ba853f13de533ca6585132812278c4f6846308ba27d44f483c313e22a8c220841f0066025c190874b13ce1ba41a694b7241d192e17e948e8813192c2044983869a260aa76c56f0eb20c82a75c55909ca15e2943cfab0d964a1aa74c37b02f5539e37484d6a9cb0de44a648938616224a461c5651185380e07e8e0281973a340654145809a0512a6cc18b29b125561878954a1c3157487050c1862a4302988c0f526213d862a18f609eb70de47ad4d1d8a96347219cc02d067101960328154a9c70d0c0238633066208ba403c05d100d1bee01886fa901f158c40747d986ea1f62846c36f211950e60b59438a5d315749748578a9c30d5c39454df8a8624428f2d1e51649537637982e6a98f172ca6354db91f21b0c4885495814e5252a6cc36d14514c36053930ca9af00440038096a9ab0d8439e54d38aba4402a68c33506560aba04dc0190016026aa61c1ad2985533e2a189f6a99b11c423b8b8287bf15bc1ef4283891e0a0aa65c54113d512ae14284aa9bc305a46f054c98cae5022a63c03f07a1531623489eaa98706c411554c186a21f2aa5fc633008d52f6a5e8b2504ca2c7aa5ec26b04c22cea9bec5cf26fa199aa5dc5cb07a152e61888754a96f0e5c88054b58a8214fc5c943df8b120f7c2b7858913b90f7e1ef89bea9671bac5b54c0589ca13bc60254b1a61e2792a57c36126561cf24a6c55d12992a8e2aa843c85070a0c55154ad8b3616a43334dbd8b2636f2a55c36d072552a601c83cea94f1b5c15746b98a8615045cd44ab8da21ae2253c4ab094d52965b9819b13d138de1af8e36a947150c29f8baca9432dd40c98b10a93f0d3c1a88b349d8b13e4762448582ba055c242478f8abe1e3c0bb42a381122c4214fc2a3053d52762b78d3d0e76279a65ec4e509de32f2578d21715e1526e02e805f25c5526696089e70326) (ReplayFast.packedGroup 6 0x36542168d969b1b239c29785990b561b8ca6d86d91b3536261d98d891c26379c1f88d8c9c270ecc1f88d8e9bcf379c6c483b5076e384c2bd857d0a75384e1d98e129b130ecc1d88d8b20d6417c6c483f7134a4182709c3fd07e241b2426c053047621343d84de787660ec483583f120ed375e1f785a10b3218726e6c28103570d7c81441a9835206ac1944d9f84ce4b526c0d2111eb535de1c392f2934b15f42bd924e93331b0c4cc455b8ab615644d24d7589ca26c26b8cd71132e11bc4d44d7188ae118c4ce4d6f9c9602fa6b6d14b099a3f926b5c6250c5209626b4c5b90c19359e36a94f49acb0d5c31d85430e55358e7bd83c49abf10a44e1402b8b7a00aa2e1c5c3052a0e2c9c681b89aa335447dd84c720e9354626284c31f8935262df950a9a83152c2c04d2d874a0e741ae87509a3716e42884d1580624fca67bc54f29f53386203862a992b39f43838e1a991f14b42928d3e893f127c7374c71914236122ffc721068a0cec33d86810bfe094a636c5ff0d09319e68986ff1a2930fe4d486931c0130f6026844d288110b63bf92990bc61a54a1f402b805610b256cd5071b450b4e38f860305a5295e73786ff1d0525de339866f199d16262c483df13e5216639d949d13e5212672483f11c6120fe73e86ff1cf520e634d8848859b0aac16646fd8e3e180c16f86fc90331c7c9f048078e3e180437947d38bfa39223d6cc6d191e0bcc638468d8ad647b22e9c66d18b110b621693208b771ba462145b58dd225da1a3c33306761c741ce875283b31c7c9f841d383d607c40ec834703a512ce20183ff1c590d1e1a0833b05c20f120eac4b30db1074e0ea81d303e216ec1a385d30d1a16d43838e148b6b0fd42da468d9caa0fd471f45d3a6e6174c710870d1d01174e3838e1c8b77074c1f7862a8b6b38fc3838e128b635264a3a89f2895f4e6c54a8b1903162df224fce250e0e3a1a0ecc1d307de51240ec4273aa2609ca0ecc1d503a607c40ec43dd87f20ffc7144347868e100c722434787f609cea888e1683b307641fc8e150e2239120ecc3ef006e1e0a0eac1d303e207ac0f98e191bb607540ec82b9057e0f1473641d99bfa386438f8333067609cc1ce8d950716076493f8e6d0dd232420eccdfd1bb60d1419d82551cce08ec0ec42739bb600dc1a2833b06820b8ca9085fb04aa399c6fe823b1c320fbc199833b073a36541c58c4f09d21e0c72d41d583e607ac6ed81d51c9207c470c833b06820b846b78837057a1eb43e98dfd1c321c7c199833b0e3a0e746ca838b274a325414786c519c239aa0eac1f31bfa07ac6ed81d307de07c40ea8273047608e473385c11a6d09ce6ed8e191ade0af41a0833b05c20fbc1a282730b8209540ec42739bb638646b782bd06820cec170834504a607666fe8e1906660cec0ec41d583aa07cc0f58ddb03e238640e983ef283239b415f834106760b8c6fe83450666397c12a81d9873a36541c58c3c83ab07cc6fe81eb1bb608ec72f8e6683a707c40f581f306760d042d8923503b238646ed8dfd03a635bc1398e4903aa4ffc2058e6d05c64d441f5427383b207cc2d8923503e238640f58ddb1bfa074c6b780530be22b5c9d087b11a5a08d415c8807270a399a0eac1f303d607c40ec8dfd1ad60ecc2d892351c32376c39083450a6e0d1c296833b0a4a06b472f82551cce17ac11d81d504e60afc9858e6c84e7399c7188e5b1bfa149429985d30bae399473584b709321a343528c6683a71c840278819057a1ec42ee81d32a1e399a0ecc5b1246a07c40f5872106760d0467b85b5107a20540ec82e104e617949f6849f07ba1c7c6b18d1b1ada01542578d7b0b7635a402986fd0f6217ec6ba45bb8e4214dc1a3852d0a4a06b41d98601261654642e985d71aca35c42dd8d76895f35b415f939303aa35a411d81551ae9127e9f685e5093e358c68d84af1af60afc9d081d51ad208ec20585c11ae912be9ff8d6900a62b5c3d88235270a35d224fc5e50e420f76027881926e2075c3d88e1b1c4208d4a8e427383d60d0419d81f103b20b842d8931f0e3e357c1ee951b1baa014441c91df1bce1bf42fd883e83b307ac0f885b119ee16d441e881503b217742f2849f2a3507660f581f10b6233dc91a8273095e4fb40ec8807246a4f940ec48078b6248d43d8931f03e2201c7108e1b1cbe3854378934e900f16c491a87b103e20ccc19d92d31a8239f472f839d1b3e39541c5880700ea2dca257c27303d616c498f83dd1baa477c42c9525095d21666ea883f8896378a257c1eb03e2545a1eec1eb03e237342d88cf70b6a20f440a83dd2a29127e1a0833b03d607c41ee82e307661c8438f81ad2a3216bc6e885d71bca127c6a443dd87661c8429b83470a5a14940d6860127fe4c2ca8c8dd70ba6175c6e88ddf0b763792139c85925d621640f581f10b6233dc91a872104e6014c1ee84af0476547472844af80a62b64199833b03aa0ae41ce8c3f071636040a384af1aa10f761a2871f067608d412a81d50bf64e62139c1eb03e22b6442c80010b6233dc2da883f0f7a20f440a8721068a0cec6ea804d1a520f7411a82550bf654646e88d67084630fc1c5940f04ee09cc069820926da33d21eecdd515b20ccc19d839d187e013469480c1071614b419d92d119ea034c52b83dd14a536066238075157121660f581f110b2)))) (q (q (ReplayFast.packedGroup 6 0x26f4414883124221dc48798395071a237413288d1289a23524dece131829268e1a682fb072126861a89050933b16142a5850c91f314942968584919b028c4ce4021899a40fa00bc0170042268c48248af86fa22ba2d3c30525ad16661bf928e813f47dc88f823b22b5005e04f835b11f249cc00b4241a21209048ac40178b42169c4de85ab0b3251ec00b8c3f2576027c3438209004224141c4893f0766233446a8cb313423c54786933d1e3530fe47c94f1013d26f604f88f9135b0d6c7e949a1814624fc46a899da06a32ca47cc8f9013e26661ad90fa91f323e4010890529be239c45984f9261e237247cc09f127e195c3a586a691cf444c45948af860a03ba444c6c329c11dee37491da8ed713bc6ba409f8ef601d404f88b30042444c482409f8ef6027c0108905076a0ec4a25843f08824c0429e85550c66157447c84ef0ed615e243fc8150f011dee010890511ce1174479476b90564874488872b06ae2342234c76b0e55027e0108905013e11a2168c4f91165027e01089051ae2027c20a893f0b4e166435486a50e96199a04fc3b10766105c01089050c3635c2012c5e31249008649f85a70b320ecc2f4809f0e9e1d342be857b004219846f38889004a493c7268e73089630fa010c35b127e17a404f857b0afa1d3c0108017003a1dec3198047249e0cec1a3887f2a0a056c719928f05a204ca43fc5e9002e003c6bc85e90a0a2674457477b9342379c44f924f0b6b0d148c7409f8bd2008400b809f06b648fc1d183a506fa058c09689bc813f16d42a7854b0b3216ac36c893f076615342d3800f07620074333809f0d4e22248e28ef523de469c8f9844b085226644d645b59af616d4010887f109a005c09b85a10b561bcc7b7877a9af721fc1ae8c349af3058c03b48a7861a4ae243fc8a710fd333605485ec914f24fc1d281f50d5121fe45385850ada21fa4dec5a10b561bcc1ad909f07460df44de487f921617a443f846711e5229e2f485a10b3216ac28085050de61b6430e88a6937b16d43bdc0170b424aec00e80c5127e0ecc8fc91cf202a3dac3bd9122936b151c24580eb250d26961c292f2914f058c453493f999a24fc86f89051bce19641d883b50a9a512c21f49a1802e11149278333068a074c114499785ee3f3a4c4c30d283511a64c4899708d2263a4c4c45708ba26224a1c1911c8d07560ea82ac8c3f0d6430f493386b649ca2e1c2150b8524962db803113fd23161b694f8914f229c46291eb0e0645f2462c6ff0e1a461a453d18523f61c1c8f44889926626f44a1863d134121fe43f88890b42008400b85ab0de6229c09786e9022635e480a8d7b134a1d42457c925115e23144da8189188916d637585b4a31f074c115513f83a60d14199822a919b22140c888cca227065c44251118a7e23e2874c2fd0d8a1b94a7950d3a5ea0e42709c53d1c26434a79acf351055437e442846511e5434e2a088eaa0531bac01343b781fa0eda7f2c5530e96195c7eb4e7ba4f6489a736c6571b71397e3a5882690b7216c38d4e4586de391230fc3050c3d0ede1d883b70daa154c25f4e558dd228c2722c34d2136483a696c3351a5938b61a890d29c570a04182837d05c138761bc92e89347268c4854e17905648747d54e13876a0ec487445e99c2e384c2f4484d8a9e1c741da83b71099385e485899d91e6119c442493f910a23ac22d88f2909b05a4426493392662674320893e926718e431d89329baf35447de4d6d9ada44ea67ec373160517a62f488e693631c743a948ab8d0e187244ed13f2162086c760462186fe4cd22f4c5e9113a0ff4310489d8bd20ff41d983b119fa26c42f483ef03ea44cc82f8dd70aee03648c7889d11561a4c95c88ae9baf0ec41d991330b32417c06c889d01da0e9267ec3f70bd126c62f483f7076226c41d985e90c4244cc0fa91610716417a4d8c3fd0bd126a6442818f119918861d983b107ee100c8c545e987660ec467e89b103de385c70e91111bae467c34389b10d421a8c4d49199089618842f44dd799fa0ec46eb89b09c3b0fc467e484d8ada14ea2f4c5e9109933f61d983b1231233f488981ef1c3933f61d983b1231233f48b481f51c3933f671683b31c5644ec17683b321be07440fb8cfd01b241b267ec3b3076246242e28031236e1a1c35086a3236646c411d821519fa542a716c3b3076246241f785a10b320ffc30e91ae9c570ecc1d8918903e638761ff91ae9c2f0fc489a4d8d84263ba24d8c3f907e2465a4d4c3f1233506fe01881be9347118c479442d885a268c2a688eb1216116447949a38e4636246c689b1134616642d589a9134a13fc36c94db1b3926a621685a70b4244ac33d8e1d0b4e168433d83b320e226a42278e171e2926a61d989a90d2640fa70ec8f3089a112c78d8e17802e007405e49b19b12161c47385990b5613fc4d8442d8e4616642d58e17085a152c4d8d4db1c5510b670b8587076641dc21687231b1236342d085990042005c1da85ab076e14ec2b68e1b09fe141437986d9025e426484b8fc7099a1b0c4d84e1b931e2464226844b1ec9385e6c488e70e4636246c6842d134a384e1d983b10c36105a6f3c54d265d366e10a894893473624473442d9b121c8c2cc83b30b560ec429681d31b16368c6c78d7f085a3664225898f0dc6268c36c86c31b3910b601886a10d3e) (ReplayFast.packedGroup 6 0x125415394511a8d06962ef83ff0b6e1a6c390852d06761c746af89251ad2108c41e883b0f3a254410486670b9e0eec56888a11b3a00c43ce81bd102a34540d283a90e3a076435f8cd10ce21d7a1ddc5b700621e740de88151a2a1b1c689427983a637046af8d1084bb1a6c0e98db104ba08241098cff03da37440e98db10b7200cc13c95091e7634ba13cc62b07b909761a2833303a609741148db10b721a6c296833b006609e471c81ed1ba2085c714805b00ee14e40ab84b32a0e362a13cc69f0d0207b413c42d380ee51fc43142799ba2074c6d885b9068a0cec11a82530b8238a41ee950c84bb1a6c3908345067609741ee8d8b01b209e42fe869f0b8219f40f6825284f34de471c83450676374412a823b142109761a2833b185a1a7c0f68e391ba2095411d8c0e805f07d405781d3068a14dc1998525045610f40178db11c6238d434d85bf042a0974614842b19fe07b4169425d84ba164c71883e507b9097671881d31b6238d410a85bf0d361c7c38e83bb07ba097471d805b1b161b6c06c828f03721e7c3de827907121e2c3a943bb801e38c40e98db11c6a08542df869b0a4a14dc21e8345066608ac390871f185230b421586a519fe4d24169d36d1ba25424697425d87ba201c37f8e3e805f149429b843d03ea074c12e802f0bb60b4c00783bb0d2e074c390871f084e0ffc6648845130e1a946e185af0bf61bfc6e243bb801e074c1a2833304561c8438f8dbb042a109c34c8c29186224c41f886a50fa616ba169c00f0a4a14dc21e81d3068a0ccc11587210e3e17742d782d31b760854213893085a70ffc2138986805f07d412e85250a6e10f40e98345066608ac1dd802f0bc217941ff8427185208546e282d31b4d0eee35d81d3068a0ccc11581f505da14b419d8dbb042a109c34c8c2918620fc41fe86a50e36392433585c110a6487c9089227178100be1ff86970b7a211421381d30e3a18344ff883d005e20546a383bb054e125433448458d2e16f4018821526e909760e9871d1b7e399434d80310b8a0ffc422885d287e20f440a879d1a2a06f424a825c90bb17842f2802705a6377a422c00f1cca074c390871f0bb639d442285dd0bca16bc0d78dde908b074c6df85c5006250fc41e88150f3a345436381bc8ba70864678449f92ee174c62a449b83a6370410a8e7283b300c440a879d1a2a1b2c0de40af815e211473740af893e398442e81d905a637a40578e57110a39fc24f8e6107f6074c6e385b90935221624f8e612a4a217224fc0af1cae0fe40ec849f05a637a40e98dc70b7202bc72b95210bf639fc24dc49b1c2117de3758c1e893f3a1c0578e570bc6384424f88d51166390224fc0af1cae18241fa88d11c8102be390871f110a02bc73785f7093d02be44280af1cc2201c74388d58c1223469b98a56910b221472088071d0e211473785e11c2222ce0e98dc70a5a0cec34d8d5f1a2e2b444508da2910b390442283ff1cdd213606485aa908b07d40ec40af900e3a1c19d8341108a39040578d7d098e4de46f482eb058a32642008be71cdd02be4038e870e0a02bc7374845900e21142fb884c90bb1c14743484d909a3a1a422c8071d0e2114426c7051cdd2116390871f093f172c72592c683b338941a2833b068238440ec805500b2016c02b8d4304a637a472b8d7d05c208e415e88851d0e133462141d9893e07640f7880f8e3e0cec1a082e30dfb17d437941d583a61c7c199871d068207520ecc49f0dfa074c199871f0e3a0d040ec81d58b92075410041d983b23a1c71287031d05127e71286fd093e074c6e3871d051e0a541498e83198e356224fce6f0dfa127c9ff8e570bc6074c6e385b91c221c7440793731c8200c41fa81bd0f461e743f9883d1a2a4c843068845092a108c34383e31cf1203e7378e250e1a3a0a37ec84d1bd24de47308e5710ba22cc71286fd101d22ce296833b15b1217600781af0e421c7c1fd83f31cde39042fc85cb0b5d21367308e25109a35f44598e5707ee2172459c1d103a61e940fb484d9cc238944269419101d21367128e111cc20744199833b073e0d1472b884d2a4a39fc12a823b07ee311c1c58da2910b074c38f93f127a121367308e25101f1c2474347a1806a015c0a980768eef1c743348d9d0fe231f463f476b9bf64864723422f801e08bc115807b25850c8e007838303fa0a04925930702da538c9d6802329360c8a2f4c33d065e0ab22d5c2131a0110b62168b308b43003c3bb455b80164d92216cb0503262c92007c00f21be24121d9cf5b24264bf21d8c3090f410b46266906c802f09ac9fd400f8b4216ac37982d1001e0ec449f83b31b1224644c886e91a6a263c70d844f2391003e007842d002e241428085e8876f30544149211222d005e2ad842d0762005c00794f7122223fc72283b711b1156e27288fe81df0e14092830901dd10b6216890522220ec43b58c15105248442ad8017222e23fa216c3b105a210b44268d8913290ed6374908c8763005c1d88905033622121d8c0171352003c2f485011ef6213426d88ff11ba536c2b1899685a30b44007438d850232c2168c5050bd1005e00b88e2803b1b0c2a3880e801f22141688905001e0ed41d8801d11e6119c22d88eb254e379c04b865912150b46168801711c6239c44288b306020e3423d890a871b24fc1b794f71222)) (q (ReplayFast.packedGroup 6 0x3232047c08f000602bc0e9833306760d041ce8217055e07546474217801e02bc001808f042e0cec199839d0e4214dc38f852504f208f44d886a3053210f412e4299801e056402b87210e3e172c0f78611101e52042d74279815e000c19d8333073a323c007852d06764bcc38e871f015e000c10b8333073a1c844d8875504f2172c01c83d103de140440786110b5e257445b8969122a257c0c593e684f302bc19d800306660e744d88217001e1a8c2928537087a1c7c390825d930225844b1845512c9085e19d8333073a1c7c38e828f040208f44d8800f051e085c0af80350e421c7c30886170b5e007c080423d86760ccc1ce8c8e842f074c10b8dad1b860a5c6a342179aae0a5414c8d4e834b171c048c6a30cc1023e001808f0122074c1a08333055a37f470c833b1b2a0e741c58b4e8123074c0fb8dbb1c3237f4199852d067600d46ca839d071602440a9815f2a0e396c10b81a5042a399421b83fd1c6106966ca8dfd0716085c12e81a5047a38c212ecd95142e033479d8d36842f37f40e98dbb068a0ccc68582290426034c50b4091806a016403b408f83a636ec70c81f700b20a3c1498d55011e38c4048821702be396c11ec3f326f2392210bc1d31b760a4c2608d54812300d4296833b1b2a541c0a99128811f074c6dd8295052639ac4008d548007024405781f5000607b404781d31b9636ac70285b9042e18ac6fa409183ea000c6fe408f9bfa023c017840307fe37e46f8880726e64cda047cdfd03a636ac6e585e50e3e023c6fa8091274248d441d849d1ad2383434a86ff1c02088c70440918e3e0ae493f86eb1c19023e296833b0b8231c2026c3dd109100be6fe83f91be9000e0fa80af0e421c7401781a5007201342e8843721ee198421186870d3e08f40f685370a5a149429980031a1609742018a3d100e4dcc633400383a614dc29685250a660adc0018dbb08060fe46db827928ad000e01482130122376c06b823b19f209d4001808f0f7502461098029142a1e7c3bc80d701210ade733840307f23974728880726e620fa12ecd0b07f2340a11ec1f5005e013421b80af0e42069438e85d10cc21a7c0f6825d068a0cec12a823c84bb074c7338dc11a2208346f1423d8a5a074c29b85250a6608f46d388030c56515a11ec23d1bb6342c11d8dea847b273467a823b167907660e98d7f1b3236544e68cec809b00bc24281d903da01320ecc0390a5a0ceca3f8076809b0fac0fa802f047a06941a2833b0fd2013411a825504a619ac05185c103b208547328e4d1bbe16e434d950c83b33d945df404d83ea00bc11e848507d600e40d281d904ba0adc0268239077a303c10a8e4c809b03446ed8dd50d3601342268798856f4b1c1dd85fd0d4a0adc24f8de284bb34dc69482d3096507663f485370a4a097422181d91852365c2158cec89671fa469b8d291a7634cc2dc869b042a014c0338bbf076630aa242c3eb068a14b419d805900ae0154a83818704a6297c68f43eb83ea00bc11e81a5068a14b419d83eb00b2016c02b8055090a061c12984990472126c10a88651c99126e6088a1101522eea24cc4991a6d0fae05781f5005e00e40e981ed0a720faa24cc3f91a6512166ed83f91ba90fae01c80770a5a149418b8d3e8777399434c82151bb60d1419d8d3704a608e43c58c1285a7500415bc6a510720adc6098c63093608542278d3a856f14dc29685250a6608e49bb425d8a5a0cec169423d834a074c29b852d0a4a14cc6dd825d28ae08f42018db704f3201c9b98dc50dfe370a11ec5330a6e074c29685251b760974a2b8dbf0b6632bc1a2833b03da369ca848d250b8208f4352849b04aa08ec62c425d83a60fe46df85b30a2220ec98f8c3d1a4a015411e81d900f607b43fe8da6847b01540e98dbf0a6e14944978279088633c42158c2883b3074c0ec85d31b7d076610a82131a1d06960e98345066608a421b85b4805f07d40d28e31005e0d1419981d3045208246dd85c5006207b46ed81bb0f361e8c3f9823d1c9207640b1815d1cb635541fe8764847b4c7c1f8941d0ff634da0ecc033037b016c03b402f83ea0694718802f015e14b419d871d037a0fc41fe8e491cb6016c0b181d904ba08f415b83eb25e64fba15bc5370a4a1c742d18dbd04f210fa11ece671a6e113c11e8b4084bb1a7c9ad41d9868a0cec15b825926861a7c0ec825c856f0d1419d85c104aa181415b41bd83ea069471881d31b761714018802f0e421c7c292871d0a660eec72d84850cce108c3c087f50ed206f414786db1cd612dc24c828f0e3e1c743708cd30d8a39aa242c1f51cb6074c6dd85c50062149438e85330b9e4d1c735937b0fea1da43f881bc87771c84296833b0e3a36543f4815b07761a1c34986612506399a1ddc33b0a5a365445080d903a636ec6af8d0b26da0eec211887f10110eee9b6842325ca121a12ec1d3068a14dc19985250e3a0eea0d2c02f03ea02bc0e983450a6e0ccc292871d0d3609741ff81a50d3e264c0ec83bb887e388a0ecc1d90bfe09e60078033068214cc03d848500ed076602a85fe834b0ffc0d2827903b2397429685251b32160406c857714c50766019852d06760eec6cc41a5834a177c1ff869b03a612a467881d91b8612cc3858db6896700cc0e9852d067635fc1ddc8a113f2541a0ecc1d30e3e1c742e786d90db6) (q (ReplayFast.packedGroup 6 0x16b4048871d0a4a0ccc29b920b0db6218c10d839d07461d4400186870dba06943e988a102c2382c4cf84571355058690580910e3a22844b8859b0b5a1b6c43183330746086c3a88687034a1f4c001839d05da14dc2928533295a4c0421c84bf096e058418588c7136e49c44bf48a18122482c2cd85ad0e3a1b6c43183330746086c3a88687034a1b141ce86dd0a860d5c2ae88a10d8a0d5c38e87d3000614dc29288b30c82382c4b148b38d8a1cac43092111d660c2c4ae48a1835e06c4319869f0e560954430894524224f6c4b441a580060fbc38e85a9035e06b46e18de51c12084c10a8d131cea52b40d28423087239ac71d85e512491b762cd85ad0e3a1b6c2d188a106161bd44bc86eb1d01086e04883330746218c905859b0b5a024438e86db0a6e14942d4874f0006198436e821b116626ec21e83c30d321f4c70446dd8b3616b438e86db0a5a149473a86dd0fa522ce2cd85ad0e3a1b6c0d6863b1166370c10a8e0890c7482c2cd85ad01221c7436d85a9100e382474188630e9e198449e86991ce9218e905859b0b5a024438e86db100e25047418003125624ec3a885430aba186c94a929d10c20c2c9088eb312590806188929c812302440d881b306ba2342048c091040223641cd81f50c661aac431890691b306c40d988d191a20d22100c201119d23563458744840308041ce421b843626ec31e899e8437190431d899a840302441ac85ad253a080400681ad0036235c46a809711b2086c10c90ba91b33aec10a8eca8fe7457410a91028fa71fcc36287d281232204023926d11b20244006801b012e238c94e839b2885238e006801b012e0d642d481f5074a06942d681ad1d4e415481287fd040224ac14a908a81234114048839b209502462d4859b253a02441d248d9801a006c04b80d911b2003400d80970b52166c33080d50b52168c2cd81af036216b400d80cb11c609546b748e38d3e3b3a46ec0bd0195236606a8ec691ab1b1448648d1801a005400d8097088922de0d881b306b6530ca5f8348916725b436289ba914325ac36289b88cbf19741b194c2846316a42cd81b1035a04ac32f8230910b0d6c00681b1035a006c82b94c290ff065446f486f8a9a402a432c93d134e352c4ab4863921a18ec467485d915a029c4ab484f86de3eac92289a2909303ac46b483f8a9e339432a90d69073237c0c78880903f085474e480f8b4606bc2d694dc900f24ac36289408ffb1fd4812821320891fd610d821920311fce4b886c713651fc619582e08fa71b0c4b347bb8f62496c53247b188ee11d422e8a728f5b076c96b47a38dd629323cfc56f0f3e28ec57a479f88c611bc579434784b20d1c129479988f61194601478b9fc244e48928acd22691de612c943307d51dde008800701311dae1c08f808ed339a40bb475f85020c24158471b87ae3c9224fc56d093d1bde1b6826524864c32204c3870f71081610284088dc3044c273878e8c970d3432546bf84be4ca2212c545084a147234ac4e70af119fe2ac84b288931124225876710e61cfa333d3d900161e0a322c35121920e4a302c56d103d17de0c7876a8bc30d8439c45dd86de25322edc6c505fa53ca2e9c1132429170e2fa86b7042d0b0616082bd22110afe7f382bf1fb501ae038806b004516f61fc847d10de51022dac07b0076003a025c04b0f6116be03083e6896714fc2bc449f8a9a1612007c00f15b912660078e36890b003ca574483801e3cca234c00f2841114600790dc87d7003c7b643dd801e3c121ddc00f21410d1e00784828677003c8aa42d3801e36a207dc00f01f50ade00786448533003c9a5425d801e4caa11ec00f26b9042e007810a842f003c2d74023801e008a0ecc1d91eb211348d941d98896113c7a741a1a0de41cc386904e81c3016ca0540af89621432047c5f100a629bc0d08d68809b150c2ae84688007000c10b402fa4822dca001c04d005e000c047823d26f218240e983330a5a0cec1a08059015e057c0ac82ad2a0e03846bf8d871a8a07641499145053102be026802f0006023c11e93790a5a0cec057950701c209720ecc1d91b0909760e98d8f1afe36646ad85b900a3014442740e1805e0ada057c2b710324de46a682d304ba074c29b852d0a4a14cc64a8691015e20f4070945708962e12070c79d068e273467d930919d200d4070939d19fd0d1e01989f885a70974296833b114235346cc852d0676228434880af05a6363a057c1d31ad202ba169c52d0676228441d931f279e347a057cdad0e0e3712026c02f015e000c047823d0c124de4026834706660cec1ce86f70072016415b86a521aa140403b42b78e4231b2017c0af000608f404781d3066614b419d834100b200bc1ce86f727960ab415b850102b2541c3bb42b780b2074c1a2871f066601dc0ee81db00661bd43d682291b5a38846f68cfb042617da017c00f0c124de40268347035e1c8438f802f04a21a942e881dd0b5d00be9bc82b7067618240269373005e0d1c343834504b2126434f80d107f2074c70a8db51ca6170c72642b787f2363a14cc52d0676228463d8d8f1b32114468f42798a8e4a1a139c039079909762f085df1cf908f610b808f00061c7c9f0827281c303840a980350cfd085e04786090006074c0fb41d583aa085c60b86391835085e320863b190107566418c1d0c7a) (ReplayFast.packedGroup 6 0x22aa08cc69b07c103c69ee811900ae1e0c03b907f03ea054c078905a823341d40fa8fc503a2416c173883702320af43d48a49102a116c3c040f181e23dd2027c05b036a074432d8407210e01dc2dc849703ee055c0278fc4809707ac1139049206e4db40258f1e91a31c3482d47118e22416a467c5430d8a4c9494a48cd861a0f12005c00b000e04ca464c35704da525c39548c7963a3eac58a449182be124437948bb83fa246a45cc56329cd088612f8220907f1d2441f48b78aba445a2e1c169248d0b5e19a82d685e30bc493841b38366170a45ac69d2911169e1be85a691670d846b348b187f230f2456c56b29d10d1619b83448c9b19346fb413f85e604fa110c36b044122860c992cc91330d4c93e489585f23be2447c2f724650a7e0e9829e91174b04a3a43bb86e6408a1a2c34507752206876882890ff0db400b487da1a615e2403c2f3100d21963a7923e8b33233c2cc884111a622044428269120d218e38e946a8b33233c2d485a3035e21042cc88850cf5210646f8537803614da403c27d0d1108c6a159093035a50ac81381af00360cac0d8884107020dfc04882290412530ca32823108723c6c2119065100e23344a48479111d210600d8752837700a442081ba901f2334407485d8a0a161a424c8b70121006e00d88808d07099c34192288037006c480846511dd20e61b18e6c903f0dfc45b480f9e1a3c6c11d8f0e900f217449047fd86c23782175c38305d5197e1cb8a5a80371ff43a4865f0a9e005400d85850ada23723fec90708ce23ba32fc00d0036025c32f80988feb234c33789068fe7153c89547cda1ea1f723d6c36f21651be618387ac8a6f0e2448683510a6e22c4180836f11f6429443d8771072221fc4404609831645da29bc60911b60bdc3f985a30b5a1be447d86ed230e14dc1c487550f9a416a3f9c90d0c12236c1a888fb0fe60bd466187dc8fe7243430488db05ee23ec37687f311ea1f34480854309ca176c18a88d68fe7151c36184df29e51f361c486df1072232236fc5010a9644aa304c8fb121a06bc0d986091192228c7bd8125070a0c2448082eb11ae150c27290e88c130c3c30446dd8326150c1d186d9a54653aa33ec4e50f1d1826407810d0aca0db448683510712182446b82fd10721da2304c90d0b3616b40d6860911ea1b642a3848b0ff21b0c26f82b310ce03a48d246098b4606bc2d681b3035a03f4156832b0de60b8a29bc8db11f623d448685a30b3616b436c86f905ee1bb436191828a6735042a58eae8a4b1ff475387f5103e3a621d1c54325cd0d9e27c930e858b13b43768716858336bc9599226857f13bc2594249a43a326a120c55f09f208062a18578834b13c42594161801a005403b40c58a863c6205dc8b1109223d204fc36f24ca483a048c09f062216b4048837d0b461bd405d809f07020cac0d781b3035a0ab40628161034a080415f8fde84030b141609106834b44bc1608fe682c3005400f8153025903160d680910656027c0d982ad055e1aec05d838106ce166c2d682010c12031436c80fd119215ac375874310ea1db438a82f911610316048837f23ea03140b0892904de223a0b0c26304d2222a062c865115902ee048837d11b5027e048837d06fe027c4a3892d034a031439181610b46166c0d785ad035a1b6c1208399049251e405d424984821d3c4bc821f10c2485c4a1889884830d5c0d781ad22ba44843f9823b1cf61c9a04fc0c50e460584048837f06fa168c2cd85ad0dea1b6c04f894505e61bac8c1839923f5027e2cd85ad018a1c8c12086db02c202442d6837d0b461bd40d786eb23f6027c1cc86a125390906062872302c202441bf837d0b52168c2cd85ad0cfa1bd436d85a90b361c8c33082411252255c31d9028848306bc375809e843f150ca7041a581220e0446440c581220e0406288c88177007c048837d002a0e04096837f003602ec1b385a30b5a1bd40d2892d113222e413080a703123c3a0d2c1af034a029c10f8261125622d40c48b02843f3cdc7a082c51e0106960b38895111621f4375948c818b0244062837f11a503160d2809106fe0df41c08367043e16b42d186f50b52005400d8685018a09044b989750ce602b43748f668483059c13e946f126a086c49c421f92ba25944b4821b8ce602b464b41a58ad602441be836710e606944ae86eb0e8e19cc4b241a581220df41b381a50436236c3e688730ad61bac3a390230ce622ea10dc09106fa086c439856b01220d9c758421b8b3616b44bf8cf70e9a1b7c105c5010b0d0696439856b02ce069487988da834b24ec10d897882c31aec048837d07020d9c19585a30b3606bc0d681a519ee05844958913125a24ec36386eb21e624dc43a85530f9e1ce4811874b073251e445a41618d760694048832b02c2082c39e4161834a16b4048837d0b461bd431986bb0656058439c820b8aa6235c36388f482c30e041be837f0d7633dc0b083670b52168c3a5839925221574105897b12ba245c4a382631ac20d4c0b381fb043e21ca105c55d035a1bac87988770f6e09041798e1f041509060d7894512da07ec13182410491082e375835305e61f64897820b2195058648f897912a605844b5421b83f60d4c3ec41a58122201c1c0837d06fe069436288d6834b25c4493897f12b605861a981670ad607ec3ec40918b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc406e43e187060c2c84e43bd86fa341485f81db067a1b949e6825487330dbc1a894f70a860e44384870f1e5a534a19dc65925350c8e19a926e85a71f74908836f0aba235403c406b8b9e189c0b0400d801a01aa166c00d064508be006822e801f003400742b7801a1212155c00d08d10a66006845084eb00341f5425d801a0cea118c00d05a5085e0068cf281f7003407d41b1801a0ada0d7c00d053106b6006825c821700340854161801a085a011c00d004504b60c694fc81bb14d42e280dc825703f428180bba51214c48c040918aaa431200fc379245d006e2b58fce801b06bc0d6800d108202441ad8209298616646c2904b1092207c1cc81f70d461fd411840158dda00a2006c01b0a6e166c00681b1002a007c2d681ad11be024413a835b041208ac095843b084610e4096831706160c440b081010db60fbc05d84bd097e13fc29481332a06162205dc59b0b5a1b6c006801f020206b405d87d31f0625247ce412d8a6e237c048835b035a06c41158275025610e42118209110a16a42d1859b035e005400f85ad03ee506c1ce837d07021664a3d94790c3a1bd409683ef082a1e2c4a48004852b14046a0428d8dea00a2111c25f03f60dac1114275836206b49e38090847336043ee42239eb619cc91641d7a5fe48648fe41c58a9613fc2bf41bb8dd600a20dcc6e90051054e3fc886101e3484488e40e19e5a430a04dc75b211d01e62a1864480cf07146dc405f8aaa1cf2027c6a90c4a1aaa025c6e9214a13b438c402b806e07da014c1d7210e013c83483ff0056009c824804b206e00a4815803703ae421c2f2804f20d21a6c25484471d563c7c1138f3a8057075c843804b206e1794824804f20d216dc34b860d2a1220f478f881500aa00ac755807b0efe00049d880668097412402790690096009c2138d9b00f1012e0eb90870096026c2f19075081641fc2ef909103ae421c385805e813741240eb90870d3603c4025804f20d2075c84385b70c1a27fc41d8423263e109c25480271d56026c205907511623c7c568936d044e40aa04dc04f20d2075c84380f10b6e18342548eab13fe20f440a879d0846012c83f870b0eca42547ba80e1205601d44a882090066026c40e40f1809e41a4018807983d640aa025c04b206e01e483a904903ae421c2f1804f20d207ac8158845004e07b482d870d212a426439780f1107a346a078c8150f3a1e0429a895108461254104937c80f301e4025d049009641d40eb90870bca013c83485b70a221a6c41d84a902a63aaa025d04901e2012c78f40f1809e41a40eb8447210d012e078902b0372009c82481d7210e179402790690b6e170484884970d224fa4000883b13fe48d4211804b09523aaa0dcc0f1205600dc0d681d7210e179402790690b6e06e4306883d1076205491a802b1d5607c4824905b27da17bc78f8fc50b6a1e0c7ba880b20fd06e60eb90870d2e412208cc1590ccd0386027906926421d9421384291eea009c1668eaa809f013c84381b9009e421c0f98222809f06ec81580e1082241fc1f7823920ea178c027827510764c7c3c288b11f8a3c7c0789037035e16d482481191d5509d60dd902b047241d468d90488377038402781bb212a12d41558075020906ee0708411037508e632d840701c2421a111c0f1205503860278801212a1c340278801212a038481588a9096206ea070d05b03da03820ddc70b20fd03860789036809f013c82440c98b260f3a03cd379206d013e0eb908700f24dcc84a804f205607c4468407983ae013c81581f1052a421a02fd09904464252027c04f1e3e075c7ba802d005240dc84380790f3a20f402f8d1b20e9017e02f828c80f328544168d491d560824013843926d9013e0eb908701c240ac2dc804f080e41d445893810a21013e070902b005240dc0eb90871eea00b403c80270d2e35243ce883d03ae421c0f6905b0472178c6b483fb009d01e6070902b03ae421c2dc85d1086e3aac0648079042606ec21194a884734de483a40e183d6028c0eb9087206e08e49f687af0ffe09d407085fd04ae07c41de840728910ef682d903703ae421c7ba8fc505ce04f415e870d156e42549b98164852b1c4483f4275916241d20ebc1d703e640aa0ebc0f1037307bc81b40f180524122027d07f26e61c3484a402981e241a4014907503723c7c6a990910cb6421c01c840700b606d40e88539009e100c83f41b9805241d407890690cb6421c34d840704724fb442680d10f563aac3de843704ea085401340f183723c7c014907501e242442e083ef081a357c8438eab0bca1a6c56840f183723c7c01490750bd61a4c0eb8d5f1d5600cc5689087081a03c20ebc02920ea016c1f783ff0f4a421a0dcc02920ea016c22383e9210d00a601481b907e241a20dcc1b90b9600a41f7803907a212541fb907f0f0607d49b9939f1f8a416c84a8f75005a037c09e8048837300a41fc908682a748d43fd93ed1e3d00a62f883bd1e3e00a484385b90a22046441d87fb1d5500a61de8f1f00523aac01987fb0f361fac37d9069082610dc01381f50b7e352410a905b005a06e47ba829510024252014c803212217c402981b5010e357c10990690826054c014879b246a075c11a8663045a30b43509098805300a42f98d490fa2009c84a869d2475054e2f88119210e17cc6af90690b96) (ReplayFast.packedGroup 6 0x2dac7bd8a9280c7018c12940bba2ea4a2405d94d701f5193676285ea8baf498441c85d703fa05a41c3886314c21acc118864d02c11ea6a6486628eff02740e68eac8e232ec42318b9e8c7f15045ca45bb9d8a142c8a64087976618fc04389f10d2e16ec3bf901d13e218fc2dd87108f3b1bac64847878706488a2ddc0870b760d6c7e986970c7e021c2dd89f1203a2ec41348b448e8b1bac65445bb93e21d145bd85bb0f0e1e6e0c78b168f0f2c5ca27856b018a2daa2ddc63f13e2036404386971ac63dec2dd474593e21d1431f47118e222ec216cc2d90d6e50d23bfcb7b04d62cba3a2cb7b04ca2d1231fc63f17651c062cb941e826f015c09b46ad8eee4cea322c50521cd18fe34b80870c7e27c43808bb10e9e4ae418688cd2966457a31fcb7b010e1a5c4f8864506de2e7c58b85670152063c31f81788c8b0d447bd836f16d62e7c17b87e71d7118fe90c94c08c6b1bac61045bba96600a21e0c35705a50e4e37585ba864b0d5c2ae82d2839b2e540448b2e810f2ecc0438a9281b715ac0c7836d0a6e15241a886451e320e4c31f86350fba485c90892f92202489c2f386ad0649021e34b87450a9a1dfc0e689f106a22cbc135879d0fba1f7c3f19211243a1e1c1b78b9f0f363cc45d3808709fe11845c4408786a23cc45d38b9f032a11845c483c301b6021c8ba843f0c660f0435d93228f3b09ac0ca8a5a8e8b1dfc3a281cc864b19d442383248e8b27c40ca87448f0b1e14909879b90662e7a3c5d45b173d1e2638f92da8f0b2c5c7038b9e8f030704903477f8efe07344f8819506a22e7c2b38301018a49a4a368b6a8eff1dfc0e64239847237ea3bfcb4513e206546fd87dd24221dbe7ad8b9e8ecf3d6c66c476588f2119c6654325864a1f5a2c8c3250b211d165ca87b5165d1c663758ca28e17028c08693be839b2a4c0e68b7a8ad3501c09741cd8d2e1c2c3a789f1039a0e8c58b8189173e15a41bd92f90f221e5c90e88790e8a19ac35386330cb22cbc1ab87271a121b145b5861f16b107364f881cd17291c461378b2e8e172ec44f8870188ce2e7a37dcbb1172a11645cf41cd88b62e7a04ac38702d219641af81fd039a1e24727913f012a08c498387788deb1d4c2c246d981ae3a3a364c4170c02389a110c08904411af6983924b026506ee0dd8ca68d2f199c5d7469185fe233a333c9f108ca2e7a297c52f0e51198e762850b2081196e2a494f28c4f0e1c20492f3023e09d2312c0a30c411856798927b21e51836a3992fe8bd7142c84043a38a9a253a031c0e300c50e5e180887c85a73cc495182be80c7018c09942018fba20a4430839104021c3c1d141df85020c1c0ef40c586a23acc1cb82f480f30c942b5837b069a0e4c3ee92110e8a1d0c2f392171b5e031403c82d30d7a1b242f545ef8e9a427a0ddc3c5037517ae2278834871b0df4182838c8bcb185435545e384060aaa2efc30528890ea63808728864b0c941d445bf80de25542b2c06900450c9647e84e50649121631d88c887773cd42bc43af87761f3c1d74325864a23f21d6c29902fd0eae1c3827502fd0c961d4856511c20eac1928485253e21d41d645b98a861b6494a45358d764982234c6e908d10eb62a0854311d2243ca6589090dd249e447843a98752240a192c3ad064a14d21d4c3a911ca220c23088f088d30bfc38b43af90ea34621d6c3af07560eb42b184688b6b1d3419045ad883a05822d4c54f0e9a160a2d1c6d524c1166e01f92388b331534895451d8a9e1d242c14453857200520dec03903790ea622983a90a3a243c2cc8887123a119c85589228b330ea428e87f3121d15961b78534802b0f1400a451d8a3a0dbc26d88fd0a6b0ebc1d5853489b31ba4a0290a4875314741d783ab09b2136c27f836f075226bc29ac6e9214a158ca0243a98a3a136c1d444d98a6a152c89584d88a7b099499445358a3a23f447b84df075114c61b783510602426c1c8451d8a3a220a297c6bb0e5618cc77f451d91c223c423384d91212253c22d854d11d1136646584538a3a14d43a688e111e215ac1d583ad0aca19b4872887510ee4a7c3b784530a5e05c447e83af07561ba426c452f875a159433683ab0ad6439443b876f08a602b443d87710a7a14742a7871d0a6223142c0852f1122223445293a727ce225c925889a8acb147429a8749121114f628e85350e921d341bd88f10152119c4c2818f0766381c69a8959242e1b9437587dd12fa4e9c1c186f912dd14e61a8936e8a6f09c42a486390c891476298851d0a6e161c3a788e08a6f2424441846711e114d629885868a3b15ac48785350a62147429e85490a8e160429485370a7218cc99188612422430c47e45398a5623dc94488e88a6f1aec474942711ed14760b383af075a14743b3886110e64b9c3808d188a6b14d447e40fb883e03ea1d4c3a9075e1b0c2a393310ff111a63b384688a63136c2828531118214d62b283af07561ba429a84ce8a6323f426d85650a6214d694f8875218514c61d783ab02261342234c81708d113c627880ab014e300a278cc6301522f6a25ac6bb29c112a613a8186892f231c58444858a2a144c234c6e9099d06962788fab04f221ac28c87db0349114617b82f905e62b1a081c54f0e7900ee01d940d0205111e2b682ab25e51036128807b25e10fae1a794ce87d3150c7a390f281bb)) (q (ReplayFast.packedGroup 6 0x12ea4c2c6530d55260e5438453152526065438567018925fe84d93fa92e325c41f2497d847e1f724bdcdf3220122f6152866f117925964b28eac92f32a6c4898aa492ef2a3c22d89be9197232c4e549758052497c83e8705210925ce349908292e316bc4b847e383fa0e0c3f149718bfa4de412b496f95a60bdc570496d8c1636924b4c96912d72ae440a89c492d3099c13489ca92cf3d6c5474965937e022454048e18cde23824b1c0c315fd254e9f38ada919f1bb4467495189ce15741ba86f1127214544a6463f8c7e20da25ad21d09690dce1b986ed146124e6677811512a1248643a929f24991a462738690923f13e41dd463f9252247c0cc89210c7e1ae4a5a836f12a6532449c83011be622da4a9c1991c8a2d4a490c91f033224a44a98b94923f258c48f892912ce25945ba8b9b07020c0c5b28cef10e64874490496592ca259e4c68b7492cb139c5cd869116a5247e4b18929123e3114588496392522e524b0c1150de249321cfc32f073d22f63cb887927051a562ac86948f771eec45e495f860e4b8a4aec30721b1256e182858c8c9b15bc3264959a3ca2e02495c2031255178e19e832f056116462f18de084ff09fc2c849578e3a492c16685271b65254e27386e90bb917ae3ac88270bd5254637890fc92931bc44a6494785aa06e2348c6e90d2124ee677893a928b33bc9ed8b38928306343748303078a04c4585811505f20c447f6493f8d521a9432b8754927b0f140dc46e186f61b8249dd3db17990ea637494e487330ddc370420186a20dbc2ae94f7073208043ef9211243a0ea4a6947cd8f9a0bd249cc34f165124de372866b184924d6124882a92630d5c30a43bd86160ef2497c679285919065e48641181524b61b794f892570e0c9a6492988ae11c44f6460f8cf2183a493c351163924961808b0c92470d3c582491f923e2a32490cc9b24162d4a48fc18d16211e2e3c58191032e2a7248ec9eb08ca2e4248cc089160918f631c863d1569245e31c863d179523ee335861b0d5123de3368bd28fa313bc55f47658fa21d920ebc18b03ad1eee47b88fa8f631ec43dd483d8ca620f241bc7f5106d24561af90f88cff137433f4447870a111a489c34f27f1138627089b48483063412047ff83321ffa468c34d11a124460c7910a8fd70d8c3f541bd880e06f237cc3830df1243e18886688453506c0fe837f29c60d6c11444498ace11223b4c36d0ed11de689f8dfe858b0be416246e1831a1b82024c3870ef100b601680488def063c37b42cd86be0b32486d4c916a5242e1b186570e79241e2a189069213150c1a8887c9207240c1cb490786a20e5e27c8396920b13e49744903869e3042480c541167d23fe1b5825f27f51afe1a786be91fb29cc3378a2c91f723ec629826f181923ee1348261184d1d963b28a5091ef09c4558826b182504d6a4f88d1026923d60fb803700ed227e023889f29c523ce53a89d1034a28fa478c9e1076627b2477c673147d23ae92c86a326c523a669391d291cf19bc70e48e5946a118c51647fb8cb2377236cc7fb0db23d0a471c6592639227e319889e853f1b1c6034229853e08a2470c66d1579237e28f9388847b0cf4073823c91bb4c3c62044b9807200d425c48db847a08ba46cc46508f62e8a46bc59314f523563bb93f691a71aa402786848157029c0558aa491a30d545c04847908e4222465cae101862a82464c46508f632ea422c8c9108a2fb2464c0a901562f3a307c60f0d51231e55194b0918b14846e748c18e6e27b2458c0f7230122ae2b78754911b119444648a5a1e6328244dc4ef1759225e17b8b70912309945a442b78aaa0ada446c4711721221e2778b9c910b0dbc43e488389de21f2435c9e908ba27b2434c46516ed218e3398bce909b150c5c048498a7e2de2423c3f520ed21160538c4a908311dc5c247b188ca1ec423d8cce907b185c352483b807243da3f9c7f30126008a41ccd7313dd20de41b846308ae29aa41bca7308de299a41ac36d130520cea4989ca905b0c04a484817815a28ba40ac26504e22b0a228c81708a2205240fc27104ca2f6a40bc451102d207618c905c902f0c0417e8ac4902b2b3c17f8c6a830b061463c86c318e9202e1b78829268220c2401ca6908ae29b208dc11b139d18c631881608fe71fcc01147ff86de268a3fdc0d11c1d128e36184a28feb11ec232847119ad12a61c384a8834b03ac0d247f3847a51623f5c65724cd1f9e27c84ef15ed1f8e14388628faf11c457947d3866e40c411e47d188ca11c465a47bd8c8627923d7cfd513dd1eae1f489e48f37118c503478b93f606344e24785a1e61bac1798f2a8ecb115c529473788ae27aa37dd4a508ba294a123c673048e3d6a359c6b3010e03ec32f835d13e230d4918837f162e2d14a5993608d6703ec32f923e8d4f0d74321465f810e03ec3a689f1175e1d2c23d8bb08b8b16942ce86f2887b08c412a40fb93e203ec21e879b16f510f604386970a9e15b4434869713e203ec21e856d0df619143b28bb0887b2dec0ca8a9285d708c435340fb810e1a5c07d82eb0a9e19543a487370b0e1614295937308790bae34b89f1010e03ec7e881cd013a1d24756408f8502079417540318062171404740fb97622dec4f880fb06de2e7c336878481f72dec4f8869704e22e7c32f888f01f5197e32f878a81f7) (q (ReplayFast.packedGroup 6 0x22f654b88bd150d2b569f38ad495bb15bc3ac8adc8e23088407d871115e62bd44e6808695eb2c5c0c68a9295e7088425a8b1707662e7a3bfc77f13e12b76413864c95b711c44ee4ad988ae1ef65b38887261d093612687bc878327dc1e089ee95a70ecc5d143c18782277a568c3b317492b361818bea95372a6c5568325154d2ad62328b1294f719cc3378c0294bf08045d94a3187662e42126c1671eb621cc43b88790f6e1e5c1264a27815a2caa512c84d06ee4e1c0568b769423150c58e4a0d92464bda4fcc53f162924c62a18bb28ff7150c29f8c068fa31f445fd845d18051f46231847517ed1e6e3cc879b14191c961a786f6896b2cdc042c08504421f443fd83590a862c1c25a864316724344439921d0e4912d6583831306b2150c49880fd163e280c9048b39066a434415884b510e524c65018b43163e24c459c496b8d66220644094ea9203139404347fb84421fec3e8854304022cea3e8c0850fa22d2c4e688ee91bb2c1c0c889e0915734b468347d184421f443fdcb0703262cea3e8c2210fa22d2c2b787fb120228ec3c547fb8ff60db45158b448ff715bc62790ed105253ac33f8541189a28ec62447d1979e2f745eb836f145615bc2a0853f17a228ec5ea478b8a7e2d0a24dc11706e50e36a65863e810b2cdc1108085156a2a0c4778b070f16126c1208829071a1e2c24d84f90a8604b4512846511b9126ea65849a8cc7150451541bf963e09b45a44085956a08840df939b010a198c3fd84f68cc706fc11088ab273602142b78a7b2992142c331939b01821f4478b80d111e11c5e1b083a6810b29ec042896b0fa227e438b89e093f3126c4d0c54313411f464fd846517a5126e5188a36810b2ad42b78a3b010a13e43e84085893625ac38b8a11069e021238bc26b0e2d25ae51384651895126e2b78a3b27360304787849b0aba25ac1a7836f010a4bdc232853f18b925ae4228a268bd7133401441bf8ade08849cd8a5f041217ac3ad84f7209619344b584950c7e108c1e1906b037e07044fc45eb8ade4e6c53d85ea94bf15bc110939b0f764f22477ca5f11c90886477822127a62cda150c59f05412afe1ae927284432afc1108b4e91df2b344778abf044224cc5a74acd959a2afc4f14acd957e2b32567c59325752b365908d4b16a923be55f8a4f076e271c551837911de2412563c54314552abea08950093174f8c4c54a4f950a065c4f1488983ee00aca42479d86220ac20e4c1c9294d133e5748ae311122aba244c6e90f391126272855d14a61d9422e8a4f089212242458ecd14a9112622484ce958b116c5bb4ac39a962dda55fc221157d2b0617c90f0957f4f4c55cc86913cd2ade9ed86b2875313941d44ab58c7e2a0a1c9c3c5072600a253dc4f909ca2b02537cbab08c62e72535c4f914d313945494a6389ca13bc5d3479f8c7e1e7a3a2c6e90e8928be0948282843b0d3c12f821c8edf25143b749c583fe5162271c54309b613742718a910a5e2a2a042c55d06de0d841c4856f138a066431f83970a7e02145174221844227841108a5694bf11ec2328c6294af11945a04a3188ca3192110c22113c608841db4a15a60a4e8c0dc43b788ca2d52110c22114620eda4d9c9b329d50ede1c4949d17be0e2407d855915460eda4d9c829242222da3d4c4e501f50886110847708ca01d45c242218442099450a83890ade1ea441b85558aaa19744d947a9833615bc3d44221911a28541108a5f14ae09940cd836b14c6157497b834f14cb11945954a6388ca221a52fc3610daa380c60087b0947b00cc79d4221942a297c31f819b147a50243198a8104422a3252fc3890ade28ec51ec2650336295c51e88310ee223fc1ca83011501295e29f8a4988ca2e7251ec19b08ca1f9c60a4a3b86c2021636a8085104d28aea758f451051285650a8a2b07125274518c07510d528ae4fb8aa30401286e3aa8caa942f133483b4a15871215bc3aa819b26cd13de2b784f70a1e42024ffc6f119de201640d894a8e2f119460844d38d8a1c5c4298855100a4874269429b84fa0d4c3ef89ff0f8e0a6a4ffc7dd0fbe1f5490e8cc493f312bc81645ad88824b641e385ac93b3321c8c2496192c2206c9c14101800e04023e2c337067a0c3c17042c3869a1bac14d87c5220109361bd81fb0ce602b419482c30499273e60086cf0da6195411882050d4a184415b49cd8e9647c24b0c56312c1174e1bd86e90ba526f637f90bc8fe30cb43f849bb850e03d485b497d86a625f435f49b998a22fc41d98cb8827f04fc3a149b789d23c8a4dac263208d1dce18e877293670d84952497f86de09b44bf49b18882110c1e4841f004510d60fd88ff086a51524d7c5530d76242a1a3c6e91e564f6a142c33d050a0d1a4d5c36f245526a613e82ef272d06ee5b68453037503e63b882fd07d503ce07980f9004502ae0558abd01522a724bbc977151915162b186e923864a847984419883219cc2a247c386f600723a3c6c506aa03822a2c5450dd2122c3e18746934f153c3a68584933f0d5454244a38916128a4cdc1cb0045265e0c78aa4932b07ec12f92e092cf218490889668e1719b4547431f85ee396443d877110ee1edc43a87cf0dd6286c18f831d1e161c2c1644993a5de27624c8d20b066e1e02161c2c311591c960e08311241628ac39294d0931f0c2c95c49878a96) (ReplayFast.packedGroup 6 0x2dc21ccd4a3001e226c793820119790c9658e832516290e5e2778b2c86cf150c59a42a39e4e003a13fc6c316d1075e3618b78838f24641518bc0834f51143aa416d8e96069a096c281024e03cc04dc16d1255013600793a9009a023e49e80fa809b0e1c904800f851e075c007856f009a071c2ef9131113e492a026c00f051e075c2b785bb2262071c9258da1009a255c3aa404d801e15bc3ad804d0b463b146c8404d8eb6168c285400f809a003c31f8a68801f013400785c2809b023c0268a68811f04b42b7809b011e043c026855f048615e441492110b5506a69878a86825b003c0268a7e821f532c51d408f809a023c096800f051e075c54d855f0af220ac90e810f099e04b42af857910520deca4f887d10160bb41258a86825b150c29f8b00821f023c0268243001e29fc2af85791052484490b943d1b5e3464913810d0dca22bc22784e6811f026c14780dd03ad013627c810f011e06a4a7b8d09051e075c5b08383164a0a3c02681d6811f043c684808f021e31140d4809b051e075c2b7812d04fe28ec1cc427f8a7e3424102c1df16d104b6684837b0abe4e1c9748397014619aca4f834f040a1954591825703ca0ada047c1a90ade023c51d8b80811f043c1bd81a901360a3c0eb8b81109219543c792e9129a043433586e5040a2d8404782b6821f043c0d4812c83f31be4585412d801e53dc586410f8352003c096856f14762fd4508810e825b27e4586810f86de15744918396809b150c2af85791052484468c86e710564874096835729c201343608637021d06a627c8303051e075c1bf863d06ce157c2a185791052484468c92271056487409686e716ce2c8c3388357043e1b04087d211242e059c1bd829d287a489c68c81f9021e179c0d4827f0fa90d9e181863d0a86003c1b38b0a8c9b06e4043463d860618f404d94cb1a122dc231ec09b2996003c50884f9261e2b322f2caa112f22aaa072d3e716d1026e072864d0c7e19942b78a97151a18f42f2809a8c9b2b742f2c30301ca18fc4c145c38c7e13442ae85790c7e20a49088a7f0b57430c54944f7891e22c225fc69b0b551076014942320f50bae98190d8855f47fc33d40e581ca0abc413800f051e075c17581db0706257c2e18345a672521a175c93d010d039607282af8ade16ec3ac864c85074b149f5425982fe4bcc79d935481ff4d5401f88de807b47ac8df84cd2011003e007866302d20a3c0eb803d09ee19346d180ff0c7e24f4925809d12ca2a3207fc93d145e0f0c2a8838704b21b4424684ab097e03fc1d5827505560b7c9ea42598c1e06bc2f282ea807b00f408dc63f0235071e49e86628237046c0e387d6839307ac15741c788ca046a01ec03d01cb15bc2dd80e482fb11945d240e594761d52031c33d03920d1201ec28f03ae00f405b800f070e018c0ed830712be0aac2f492dd0055018e2b7828f03ae003c031875501bb0d844e740638cc60a3c0eb8ec5001e02542ac874b294615e42738465078100f614781d7001e0e1c2b785bb0eaa0d8460086d30d9e08c412c892f0689003e41b869500c6003c14781d709ee19341f783c3092a0a0c835827501ba071c816400f851e075c34a8aed00c602e405b838702d205f456e84f70c9a368c1f783c3092a154435e906b01ba40b401e81c704ea003c0729251097e1074a1b844080c70a3c0eb869515da2b7427b864d00c6170e37c81db2846095a031c3ef051e075c1c3921f0a56368c825817f001638bc03185c30f3e025c21183c325b23ab48358d6b285e270c81646dd860e29da34ac56f0b761d622f4c1c7006a17a233ecc5b16d1018e19e80628cc703ec2ddc28f09e6075a2b8d37911e9139e4149211114a14fc3de43999262297c5bd41ad86c2195460086d30d9e08c410282570d4a17e40d643739ebe11348db423b84760dc646c89f48477118c23d89ec84371c4425a822103ae08ec9cd837106062a1c10d8a8e86e329fc11dc9412735075e0eb8303047502ae0558af88487150c54c423b8486075c38884b5044208ec1b8837712a6150c1b94371953e2ab41b88ac684770e641e281310ade397c3a5850b1d8a139c2dd900523c619fc2668829236e4844956911904762092273cad5154d0e6645e8a7e86e72a1c08b867c86d70a9408b9217105253ac28a857106e5090e38881d7044231141818951161508de41492111275075e25a871103ae090c1108a7f046e2a641cc856f06d628ec268c54115190e661b5853f15210dae1b58a2a846f0d442a1816706d6156427286dd29d624244d088a10d7620ac176825f046e0ca413d8d311501090e25a81d704422a84388837704862ba42a184e5270e02b457042438ade090c5718a3b0cc62b7a121c53f1455075e34a8711096a0884273863f0ab22bdc579836b120e044c1cc8a290a2a150c3ca8793242e1edc94f87dd09a223fc59a86590f0207e44fb826508ee029c23281d72716090a483caf715e60dac2ac890716392bde273863f06c2300436a8af706d62c0c08983990a2a3952581caf706d627e45154af795ee0ddc514879710f24f6a57bcbef15eb14fc1d446958e2212d41108add0d2a2bd453f8a9704ce139457b44e389c62a3257bc9a115312bd6573846315c11a5657986950732150c5dc846317491a56508869510621dc458d8d9f16392bce42683991619)))) (q (q (ReplayFast.packedGroup 6 0x15cc29f85150a262a440cc884906062e9c49c8b688093007c2a0853f0a86005c147856f15460644024822116222c7458a810f0f31012600b804909e65262024c017003e2a8c0cd8541070e01249048b748093047c7938017003e2a8c0cd8048823f005c1c3801f1546066c9048848809315bc51d884c803f007c024949d002d03fe1b792811625012600b828f003e526411093a9003e15bc0248755002e03ec37483c51d0a0c548c3915f01ba0e2c6778875253e036422440e1a5e603fc12c40dd96c2066c4f24049802e007c147949904420e1c07d8049062a1ba406e809d01c2360c36a94091a0e430432782750509038614782210ade05b4086811f01c201bc13a40e1851e088406e80fb1d1a1d944018805116d012600f8017051e012411094988093007c00b949901c248f414092fb01de0c2409381250a5202dca1188a301e6079412780e727464eac02440e1803e0f1407d856f0eb20c540ba86e9230e038444b8b8082eb005c00f9499078a03ec2b78759104e1ea40b686e902b2478a0b6c315070e05fc05b80b901e607e40b2401f851e05b41ac828f062605e400f40e181c20dc439180871aca218490888d908c633bc52540e191b2288423d8463143902163a88e8a803f007c0708723051e15bc0ba808513ba2c146a58b1282f34d5c11040e18c26007c58e80e129962b6c58840e18f36007e070856f02de005c2168193003e2e041ab84af02f221cc90e89591e62087ca508b790d763b243f4845d16ed05e68618b7a81c3005c0b783df06b2007c00b8191051e15bc1898175010a1c441bb816713ee277c852835703f621cc19480e104f61aec36187ae82eb0c4c0d383a4803f005c00f816f2931007e00f828f02db13cc10d401f8ade0c4c4e688ab139a29bc1478f27010a27340ba801702da0d849ed887510ee4a7c3db801f118643ec5b7401f83f60ddc2af82630cde007c0b882451296074437286f10b4e19f20bac313051e5114388416d802e06345408361002e05bc147831326ae2734042871116664f6c43a929f08ea11bc3f48b291c062cb44618117a1f62c8a031c2051659005e14780170442045c0318a1102d9045e08b854102f2018c14780170442003c2b78b111c06043c3e84117851e005c38884e5051e005c1108063001e05e445987110ab208dc2bc4063851e005c38884e502ea150c08b8063051e005c042884d06ce23fc3ee921725fa2e920bac28f002e1c442ac857910621dc40428377270e02b408b8063165623fc5124117851e005c38884e5001e018c08b8543140605d208bc28f002e1c442ac8579105648740428377270e02b4a4a800f06b205e4031811729ea1aec4ef94e114e9018e147800f02f20804a04863311661b541b08017010a0ddc0b380fd0e22018c12581fb11fe097c1a784350fba1f540da82b484970dac5914201801e05e42b78e5f062622aa0bcc28f002e088438885590402092c3fd8c0502f215e2125c201294624041478017010a08043888559292a0f02100c28f002e1c441108201010a2bd458a4201851e005c0428201049614fc4248b2d11fe1f7490b92fd1739092e14780170e22298c100808506ee15649c38579015a20c43b8824b11fe2dda125c28f002e298c0428377144e4e1a107c0a70bd9081629f88490e4a27ba100c28f002e02141bb83610e2243ec5318a2b0a2a14fc24d8b68822f0ddc3c79495022e27920bcc82924224f6c042416d851e005c38883a9010901361bb8a2a802f005c0b6804d02f22c141a782051422080458e4205801e22cc3e68b0a82f3005c007804d1e4e2c320bacb7106d62eca031cb6106d62dea00bc20f040a018c1b68175242e1f74043817906ce005c5514179905253aa0bac00f00ea0db41c4855f0ade48040ba8179014624bc03492c7010e1d541e285eb20ed018e102808700c6150c0ef93e716e1018e102808729d608142af800f1052485c04382a502ea2d84007831502da03f40314175862a05d2031c37f06b2484490b829d05820774031417585020e0c0ed8955024e0b840378023021a080c3988174841f003c03a87b080c7018c36885e2840b003c0b688b3040a397c047420582da003c41b8e030f6107e603a8506835b0a04682416d8aba01340b681ad1786003c15f882924222f1445b8f27177906b60b68b2d0a7e0dec5158b2e82db083c02681ad13f20814602804d001e05b4586834f0bba1f3437281f8840b01340d689f916360a8c586826d180a013413f41ad85760bd41a781ad09de08120d6c2bb05ea0d3c0d682058f9a08120d6c2bb05ea0db41a7855f041e14fc25988a110fa20a405182ed035a202c1258ad916c90bd6107800f02da212417a416d86c20c4c0b642bb864a0db415d8bab29f21f7490888b7174d0c9619282a316f10c9629f800f1e4e0bd60078cbd06f62534987878f0dca2d8408683b0857714fc277836d069e157c2bc9051114221f43c7883104da028c176810d0ee229dc17a8b6e841f083ca51800f05763c9c1008b2485772cd4107c04d041e0c9213fc55d06de2832107c3992946003c2678f2706ae157c10782d316f1083e2af8579105648741ab872b29c220a490b816706da414445089092402083c051810d0faa1b7415d827e899f157c2bc88310ee220a490b800f1e4e2e041a788a12402028c08686dd05ea) (ReplayFast.packedGroup 6 0x20a43f382c10966018a250c37b0d66083c3c58a2a893728ac3594475801a0dec2af8465157a240c6254463823652d422ec96b00190926124879a886b2a8c515424988ba10d45a440a586f6157c0b3853f09ba122c232894d270e4ba42c586ef014a092221ac435018611745a04243896a2d2c1218b4288bb117421a89430f2e21e49da876688bb10d44a1879710f20ddc8524457956e0032224c3550a5d10d6472812d076629cc35983b30cde1a044da8a1c825b2a8c026412786be0c2404d812d05021634093899a885b09ac1388bc8848324d4120441b8b7228da191c9bf08ca2a3a056c9ed015a278203cc07906450f062fc82e6877b1ba4a5943b7a9ae4fda1dac057025d06c636681b082ff0f9ca24806102fd0ec60758b7887570bec12743a985fe0d1a0c9c19316750e6608b8a84872f086c44042bf94f60afc5ed40f3803203ca1c6c5410d722434a5a40f3862a03cc48a42cd86120b321b8c6bb0d8e1cf42a98b7886d7137c1da412d861204b21b3c55113610d4e2b089b686530bf44be43258a8e128a17ac56312710b66343896880f3206403c42bb853a2ed215ac139071909362b18c5a8477063c43f421b810a1342100c16b0fc5063625a8c3a822f0a3c10d40bb81262712042c1390c7d01e619e82d8801b02ec0c68117057600341ab85030a8614bc43092110e4608ec8618086801b021408f800d00f208ec00b824d056a51742388200856b1d2c1ae89e311e20d4c1bf8ceb17f22792126c1911181021600680792996047a006c0790ade02141b8807906ba08ec0068017049a52dc06193b505e909360c8827f13da0d4c12682b485eb3f4c5a042bb857627a42328b8484bf4a544f1411784be045c59642c18322525208bc1170582097c00b8b21166a3eac430921106f60b4e8528b2e822f097c169807906ba01e412f83970d8e1e1408b42d3802e2c82160c00d160a097e12f8a4913de097e03a825e857f29ec47b425f89de003412f82bb0fd24894587855f05a62e3a15dc47710d5097e03c825f13d20aeca6594cc857727a423d8b8c84bf097c23b80792996531212fc47700f20d74006853f13ba0aec4fa930f04be27945e389e0857714fc14e825f056b3f4c4f042a590c23ed2151cb1d032227da14ecb1b032227d2142c2851d86086475b4285a1de36348a3427f961206444f1425f91ce11d43f442598b9e1b6a127c55d1109092e37484e50bb5092631186750836212a122d0ed0fb9090e70b867e83cb0cac66e4121824226ea03cc18d157201e405dca6513bd01e62ae81e5001a526400b834f0476090c135887f0dee1f943cb87db12222d544768079174a195412280bb108109165ce88870965090e0069499002e07ec07d423b801a08de55a89dc843f030c5bb41e5801a526446c81e4840b0ecc5c2420194622cfa0c9c1930969079e7228b50832739145a240f986de4a0407c887a826b079ca5484bc801b04d41c0800d0cbe4aac0434135801a03ea07ac27d05de1a22006c00d111a2304006c23b026a532c07a800d0aa2005c23b846501ba047c0878125247a0c34294852b04022e12087c10f16cd04d607a801708ca2d54232819316ed03d64ef800d0aa208ec00b813529962a8c4f189f702ea4a54092923d061a218429489ed10d648447ad850301ea2782100c503260203d44c54135802e080409a8205026a2a8c4d94205947216e452e41358402005c006823b0ade15dc09a8a3914ba294c22e8755294a1ba436285030176478c8f0865103cd080600b823b03f6003432a80bb026a1bea05dc503017504d6551801706de278c85286e90c9621cc43a825f243a1f3c4f08135021a049441089e481eb12e407a41fb93c639144f341f99c8a2d520f2c9f513be27b448989e6834f18049f540f5875603d40b24199a7b609244394193833639120bcc8fd0ce619b451a416d8d8e05b2024c93d13e100360248199034e088429f800d0aba07940c98a6303f215e4415921d1f561a9c0bc8b3483f300340d3855d0a7e298c2bc882924221dbc4a28b4483cb14fc4f689e10ce6298c70e4199834e0dbc0cc41bf861e42fa0d3c667001a24f40d38ab90a7e15745318579024a20a490883bc834f003400b8e4501b90666110800d069a157429f82fd1105064e5928ac316750036006818d923a115c44689ec82f327dc5a58d4b1749043e272810e801b15d40068049949227ba006c0170ade012411d94cb02f248f497d830d024a147c295800d2822518479d810902ca141c208843e801b48f42948125061a4bec043848b14c615bc05b9357065a037408f827901d20594073800d0a0d05e6a65801701ba05d42328b6707d22e920bac7ab13ed03761db89e2809303ec00b817909ba122c11d8049247a4bec28f852b01ba05d47d586cb10ce204c25083b9147a10fa0bec033012d05e64f1819b169d05d65c0819b13ed03760248385024a1954070404981ba33bc378887310ea487494f876d1296043409a82211f5605d45a58049170105d632a80e10656300435d816d85e6518a09ac017070e03843198655026a1cac08fc17d13ed043e17988ce809321cc43d921d0ee23eac59a8b7105de1afa00fcab1037d005e00f85410092005c31f8a8c802f0a3c024821b09e6005c024801f0a86043c12181991701043e087856f1475043e0248017003e)) (q (ReplayFast.packedGroup 6 0x8ac03a81f3264e1fa213cc2bb049209a495b80cf1e81092e49994f1135a0c5c8fa824a84cf26b4499825f8182032a125c00d010e09245b68b19193a2d6a124c00d168d090e3c0931b24a909060068b7c847f35441688028846f00345ad422187864a2439784b68123195404888df0b364d5210dc36b165d0296052823a841f061453c818f041e2f843618be4841f1b1414f41a9835223a469391790e12479a0d4c6bb105e349c8ea870f22f50696006866913b1066e006851a833300345198a0b26fe29c20cbc00d1371064e52289fd0f8629020c8c56d0c4d05d635b86790de504b61b48355071e38b428b829a8257076c572411f84ce0c7a08dc2f3047d045e0068ca508b6327a087c00d197d03962b1836a814b1f7490b8910810b15243a34017801a5052007c48b09be09e2006c00d001e34f400b400d801e005c0cd800d071215bc2d88085014a278c4f694ef012a1cda052c00f002e066c05289f71546092c4f840a5801e005c0cd8085071227b42b785b1001a53bc2eb8736810b003c00b819b13e2021411080e5014a0214110800f002e066c00689f10ab227dc4f0836b09ca0bf44f789af068d03960cc89e0814b0214110800f002e066c4f889e113ea099c3254085801e005c1c49498802f021405280171571037633583e0802f03941bf800f0ade0f7c0b480dd149e005c0fe941b213e1de4471811a81bb037419140e5801e039408b8a4f01bb1c8c06e40e59506090c1cc40dd8d22021a052c0850e46003455c80a51e4e262407280dd0e46021c232810e81cb05d44f140a59572003404280a507020d6c3918087001e0394321839d078a1ba42bb80d902c6452a072c08515720294110828f0a86278411b8873243a097a052c00d0e46003c0528f27131209fc0ba819107d22c2a052c00d06b6003c49480a503222c4408f8b1501ca19643218b0b07d211dc13f812b0fd1039600780e50149047e00788dd014a06441bc800d06b61c8c04384dd0c861b0c9ed8b0b068e21dc4ff8615057a1edc06c80cf277102960078929001a1c8c043854313d62774a5b89f50cb21d1c4c8827e810b003c0428197014a2a6408f8b80814b0214052800f0ade04b439d898d25d904b6052947110d2021208fc2a312660032052c00f010a065c0528193001a24cc00780e588f60a72052c8c9010b27dca7789e729961d2c0428e8b137d0136234885310aa48443e391d90e85003e08f8017001e01340fe80a5070e0dc41af8de1024a0c24077881925c50296052811f001e03940d2845316150296052811f001e150c22e40e5823e005c007804d1e4e15bc89882cc814b047c00b800f034a0134793812d014a2c74586812729920dbc4fc820e814b047c00b804d0d0e003c0d2823527ce06a42118659227e0b345b889e50b46029407241a9823e003c0d2837b002e0a3c1c68a2a825b047c0078017009a3c9c2b7812d163a27742aa8240825b047c00b800f009a3c9c2b781a527ce04b42aa875726be2dc2096c11f001e06949f3812d16ca11bc5b7412d823e003c00b804d024e2ee42378b9a824f1c741008126823f03740968a6b023d04b608f84e50349047e08f85430aba0eea08fc11f025a09241b888c703520ad446c41a98352086ca65819286e30f140dc81a4849303ec0968371049239144344249954626fc12489e686e300341b181a5072e195c72283710f0a2d821cbc397001a53b43fa4397834a157455185791052484467788b7148d0b0632f8c34825b04b41ae8c39009904b60968e4501f504b64348aa3025a279a127d21125022e720c9c47b152d04b61b7834d009a177412792e90dca0bb433590a6813f3114500406392c62ab2026c12d0326027c026822100c62d2a096c12d03260ad404f88ee84930d341d54193813e064c54181a58d6600320c9c09f150604b4006835b049104b60c9809f834a027c16082b5009a04b4232839704410b0646c812c834b04b4232804d04422ddc7228b9e825b027c0268221034a0b0415a80850aba2a8c096841b0af2136c4f68f5b10e64874435844913ed106e4149211046d0e5e0318ba48583027c0268221046e21ec3b887ff13cd08de7ad89ec834b027c1bc8aa3046e2412096c9f7034a27ba04fc12d08ca2a3c04f800d06b61acc124c643127904b609689be8487150c1aa86c512ce1ca204fc09f08ca2a3c1248868813f01341108243049215741a68a8f0ce6027a124c04d0442003472286b284872a24096c379025a003211bc67311f901360268236848311c4588420f980a2524585412d886a1aca031c5430aba247a026c12d14ae01340438063025a250c3c8921d08e2045c107854305821b844cf84e2841f0134568412d93c2018c08b804d0259018e026800d0d66018c25a8b4b0a861d1a031c063001a1acc026820f083612d2107caa308c504b61d98a75147e09044e8404d809a0924096820f0d66090a107c1931fca532c0068396825b0924096820f048703ec3a594cb0efd083e1bb820f086904b6359820f025a1aca031c9430f2e21e422b404d80c6013423a8465149212d412186b3001a31940d28a8288eb013403194a3058211943f394a308c70ddc24d800c809b27841d98a6d00c60ecc0268017001a23ca026d4a3009a1aca031c24908c623c425094cb00c61e2c23a4063801a157c4a18465242e) (q (ReplayFast.packedGroup 6 0x3dc3ce44a38dd60dd43618ac11cee1dcc429441984162c141b582ff05e62a047bd8b2284172cbc1bd90a510f21e5c4ef8419164a082c5998467165510664ef891116550ea608990c306a7206c12641ad860e06b2105c16f04160d4c540420b86d60bd43a7820a86a70dac3a78b05165e0bd4089858709fe2cac59386e92186206c1a943a188c22c9a1bbcb3509c22c8217ac36b0e9e2cb417a8419160a0ddc1bf945d07420ea459a441986d61d3c597950507021dac08683a1166a2c841aa854485eb2cbc59682f515010dde1b5874f06ee2a0442e8b2708322cd4a658b2908aa2caa20cc36b07520c4c95c43a9965a151c5908747165d0dde1b5874f02720ddc59a856b07510dde58f8b2d29962ca42b5837702ce2cac20c8b2e87532cb454087230d863f34591861f164204143348aea85eb122c1b5874f09ea0bd4591861f16421b1c27083a9166a517458f414b9d223b540a58ee88943164ca12449b9f52402409e917c890f44547ee84cd22450abe95f82ae888b245c5e0863b17fd0d0e3208bfc866311142d083430662011c3198d3886830d040e982ac84632aa422e818b0461118e28990a887d313b43bd43b3822e11921c6c35b26d10a26243839681df090407782f7052103be120848701de08c417e83ad048f216402140ef848203bc17e823681df090424d82ed048e03bc1f481df08c60ecc14440ef850203bc91e92fb11464ea42ab80a303c2118c1448995274634c41c6424785020bb41c585b125f6228c9d480a303a2118c123828889370a0412082ed021e010c4458125247a4bec6828557014609fc12482ab132a0daa24bc12514ee02dc2df41978b62065a243c301048111f61a890cc8827104c01c83d088f71c74a6a94090d610b9638e83611bc20e142b681690a9e0a042d2859d0c5218bc37994d528121ac418382e488ef4a7c43a8cee801b00349ac41bb801a06ea23ac00d0b7911c600687a288df00346434043801a010a236c00d1ce10516006814488d300345594465801a2932231c00d146511760068a5888af00342434453801a31ba224c00d1925111e0068cac886b003461b441b801a2c621f4c00d14150f7e0068cb687a7003460c43bb801a290a1d6c00d15950eae0068c88873300346454397801a2a521c6c00d143d0de60068c2286e30034617436b801a2cc21a3c00d17150c8e0068b96863f00345d442d1801a27ca161c00d08f90aee0068cde855700345d042a3801a3292144c00d14e108c600689d6844b003453e420d801a32120fdce43251907a692c923a832703f436a84ba80230044a2693fd289a0a8c00881e9045a0cb40ed838303e2508c171403194f200c2042c0b7088d00c641c8fb080230a8ca7181fd289a22ec0ed8383056a08c43c4835b00221a7c112869d03ee0c3c01880b7010a21642c384470ada01cc4ce4085810a064a0e1c46d08b62e120c9c5c1211241dc1fc81c2810b0fbc0e1403187060a8ca7181fd289a0ad411887890022089434e869f06b6495445d81db03ee0c3c02a803128fa01da018c1f7061e25dc1f7820d0b0e102c20884ff010e00c479c80851072064a018c1fb0512035c7528ea11d363a8c0188e98851340fc817903d203200c4821420d8b62070e81690891d5a412c106903880230a8c11681f1002104d627f83d28023070c00c8011117602dc1c1944d05460ad411881db05123d24097807503fa495457e945f02b204d408680870dca19ac05185630e7e21cc43c921d0f2e22b424b41c3854608b40e1944d056a08c414488bb03b60aec1558f4885770a8c0f8822c85570aac92e42b58ca651a2042c08503160bec5028a0f09da1b14374865a810b280452e808514a10a8e13a88ba853f11cc5dc429d88ce2e4213ac07b252d07fe0ff825d970a2e0c22d89e883ff07fc5c8846113d507fe236845513d907a60fe946724cd05768ee942323c5046e38f872102c1022e195808a81cf0034125829b046e0a7c14880e702ba18cc32b865904f223447b086c50e5a21849088eb9023631820aec00d04960a6c0ff806f01ce518414f829118661bac0ae801100f6236c11683630eaa0f140f8918682bb01bc0ff80e728c21592073c06f03fe07f41c380b704ea298414c92f30a520a74073943904ba019a073c32d02ba039a033c1fd287236e4033823103d2095214ec00d070e01bc0ff80b705324bcc295824b053e005c1e280fb14c209d40fe829b186644bc069829d1dae4c4466a832d0516196494582310c610a7e03781ff053e255413a429f824a0c3c125829f11460b9c14486f3093a184449f429f849603ec14d823703a2036400686e90c9621b46284291801a2db20ffc06f001a4bec0dd81ff04964bec14d800d01f6158c61983c5002e0a4432b8363045606d414e855312161aec1208b6d05862d6a14ec00d16fa00342b18ba906d62d6a14dc00d0496010c4458cbf00de09fc97d83c5282a07fc3c0865705231d548af80cd1ed507fe19b81ff075909fe037824303fa07fca308055004509e60068bb684cf00345da424b86b60c5c93a94f11d1626b419a8337049607049d994d1055a481c07e88eb0ea1092e00689ad29e20c5c499824b04ce0a440068bd9001a09a481d93b517d20bcc5f1426786b624cca789275135a0cdc1258e8b0ea2099c15d824904d2005c1e282790cba) (ReplayFast.packedGroup 6 0x59417480fd16a21394362907d04bb1314839423997121ba401484e70e46125400e82a51e624aa40748b5106961d7a102c2051679079e4f4872324922e2413f85630732079c58786f727ce2cf4a278b6283cf09741d98b8d07322e2413f89e9170a08e459e809503cd0ece5c4827f13d21c8c924920517090e665c4827f13d2003c13586e918ad09fe1c4802f068e1fa42b6923d16c61c8c92482f701eb0e2401783470fd215b491e8b6319de21ec3b889e90a7a26ac59e827104d60e1c2048b8d164e541c13f810d01ea2d421b8c5630dd20c041bc432983be2d4217dc18b13b90a8e334897484bf0f147be8028849745bc1f8916682570e0c095423186d61624112c24b05a1066e1ac895a822f1d3c42e40f789c62d72044c117072e09e416882670112532c07b80ef044a175c0cd831505221bac1e28231225d066e00b94cb044a175c0cd800f01de0a8c1b7826b04bd0a8ea6582408337066c120425f871e1f7490890e10e850896a65822504820a6c12f834d046d097e07782ab05220ca4a1d4225849206661558d4b001d03de168826704f203dc0dd419783de095a044c2d104ce09e404480f728e206640cb87eb044a08c6120826b001d066613382d104f20224a3880f70332065e11881968333099c168809d04f2195c1b18089033207c46dc4199a8e203dc0cc8777267603bc9a28f10833306643f5825e833303dca3880ef01cd03dea38888a81cf02740cc8e9e811309e41688267157e022415180e705f603dc13584ce85f72afc12042a3848203bc148834d28760aaa118c2ab0766223c1328248811302240218236811351c407380ef046e0c540448291013a0f7c24586eb078a3b5a044c0ef01ce0c5407b809d04d6022475e411785a2045c09c873b0375089604e8e9d0333122c25e8370822f045c13c418d80860b4208bc267022e263420d41178272099c0b78231044a16240cc856b022e11941dd84710c19045ea2e81992996045c67e86eb031a4dfc1064199a8ba05bc02184710331089622382250312010c67e8398846314741518449027205bc11884650086114c17d881c854705bc09c851b04621474224846508da010c22989a30fba485c48882a28a3b04e40b782311a11146e133874b04f1145e19e9428805700ac19690fa8057076c185838305c6506c18183a521f60cbc1ae802b04a914561858d048a070e146f092f302521f4a27ac3c50fd213d227ec6e90c69073e0e781f689f3149400744f5877a00a2277c6c50d8e2eb2059c10501663a4a273c5972a3d139615093a289c71b143638ce289bb453c3479156805717ec26e81f700564eec0e744dd8d421d4226cc723275d134e34690e489a34d5c19681db05c5133e32580fa897b0b44044c089064512e6214885f09fa115a1d8c3b1169d12d685989f689670c4415644af8dd62da2251d07d01aa3baa245c089001d047e59e811f17190ca6168823704920a4408780e7065203da0d2c75503491176087845c88ff1a1c087414d860e37320a1c143029a05048004143a2e6050c7f541078a42041a234c4c3098a401a09ac135259d040e2ea810288c743541e6923900bd10d629187ee8833148c23f404b89ea012a1a9c35321490f4e26f848b09b10e865ae80eb17550e4640d88b886f30dbc4bd416d85fe05b21bbc6c506a214e43b484630fbd0bd62a785e085a70f4c234843505e20de2126c7511f91086e2c3862d0b01082e3748718818b1ba4126881b24f1012e17c84a2801f03141b5800f04162c142b680f7164a16a459a9505021a012c5408419165e05b62b186e909da134a07bc0f7166603140258a81069a277c0ca9205165503de1b7800f018a0dac1058b050ada14748738b351652152494a886124220b4a025cb2f018a082c582836b1ef62c8c13e856d08321a24086950525e62c941c3864b297a277a007c0c504162c141b5804b165a003c5408f7b16462cbc0b68f2919dd003e062804b001e2cb2025c36b01ee136c062820b160a15b414a84ff165e2a04593856305e210643748b23070a4bcc08684d3166a1d343a48b2516660dbc305804a81ef136c062836b04162c1417a8b330436347427f8a81165e2c9c20c860b01ee012c1b78b2484372cb417a8b33018a2cbc2b183771502003e0758b2f0ac603141058b0506d6086c0078b250ed62cd21bbc0c504162c141b58f7b0a0a2c8c59382f30d8e25b217ac4db018a082c582836b06ee2a047bd8d1d16462cb459782f50de2158c8468b2486ef0dac1058b050ada33042c2854b165a03141478377165d03de1058b0506d6541408680c5165e1dac20c85630dd2134c59a40c593be2cbc1058b0506d615b407b80c5166a2cac5928153165a1b8c1d040c5965603141b587491666119c4ef40c5818a277a162c54f0b09031607b8b2516420dac1058b050ada2cac2b380c5032a2a047bd8d1d16462cb417b86eb220221cc43a921d0eda1fe459a854f06c21ce42c186bb202d0316595856701ee2c941b7820b160a0dac1628b35293e03145918f7b15020c041c887dd2422447459742c59656119c5998b210e2e116c594427b8ac6248488040f7964203dc1818b2281ef0dac1058b0516422cbc37485631a56541402e810d07020dd467788750f9e4a7c3b691c3165a03dc9048a8081ef0ae41ac8139112a0b14099827b0d76))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c1ab80a1088218cc1448726801b1a1c0448723010e0b4400580b9005e0e1c00682250376482474683c5002e01c405b829925e6038428f852b0ca210fc9808407265a11bc33484a323961314808400d80161a1c044872305a20f143aa80171dee03540dd400b801a195432c8025010e002c2b682d10eaa005c1e2806100860492030c0cf147a3daa005c00d08760184895800d0cb20e1c00580250d0e0e1ca3f806680c300940068433087619643288655017200bc343838702d201840d7811b0a761234091806702b6142a091c387024501861c380610247141400540618eaa183a012c00d0872196432a80b908460e8c0178687070e005c1e28061006628f404b82032666094c45a807503da07ac125917b22ca0014012916c80c3535c9fa8155147a095a006c0b9005e00349fa8123030e018431094d68247048c00680b9005e18140c341238246069634382d1048e019a091c00d017200bc091840711bd048e00680b9005e061c0098007024612a20c3c15521460fb204ac48904d613f2033c0890e4603bc224400d817200340338409017200bc00680670a9a253c2b686870c361aac35280750cbe0f1411a8251012a1144374802722f644342d9950d22d9025604a818680cf1a1c017861b0d4a01d41e2823505a2092c00b912f22da45ec01380d10b663d2ca8682512219003605c802f00ce01d405c802f0c361a9433c86770d56003418c8095056e52e42b68187870e002e0058a3d030d002e717800b012d00361e283a329960c444878017020a11bc0068fae80cf02e4017861b0d561a1c1c39289078614ac20f841709fe01b4039808900461c8c3aa8dd30736019c51e40b9870e0fbc22380b9034a07742a6894f05160c6416283e7078a14342558215035e4fdc2d642158cf218443034213913a084c75a82151dc5084e109821921c50b162cc81dc851715b40ad912a85131b1411b41dd87de25c41e281dc848f091c18c41dd8d0e02240d281dd0e46021c00b83de83bb1c8c0b18017010e1c6c15541a5888e1a1c0d281dd05120a2c168808901de1c8c11281bb010e0f1400b82ab07ae45040698a3d1dc90a2e2a6856d051244ac1c3815925e50a260d2824b0a9a253c22883a705120a2c4b78a9913022a22145c30105150a261d98289032a0a2e17c8b6085132a1c17b8a8884970a24a22829105e60be41d641dd87de25c20d2c3ef12e211fc23282d1088e0fbc0d2824b03ba114c06c82c483bb02e405b8023067a09440ee86a521aa06bc1459310867b0e1c0fb88a90bb20cf4988424b807200cc2388452834b07bc23f868708ca02243918447016e02e41f7838700de07cc30b8023067a4c441e8824b147a02540fe838d03490cf619e828b0879092e125844088ff1194168844701720fbc03b93f700721104236845308e2092e351824a88e3035c76983f91da111b63d2857088cb15342b683ef070e44ac08c92f288a7449c1f89124888f0e1c3dc84468893005c50d4447888e03ec1f789710d0e02243918017078a1d548e783d70555111e1f789711a560b44a6581bb010e005c1e282ab07ae3d4c066914087bf0aac1f7850f0e350eee0059318876720b441943a786c21d241d34309861e125a118c26b291d049611b8e450481020639182d1010211fc044408181020b44021830310b102061b0871d04620ecc18483851bc24bec09280812936145c05f43b38e460b1e044847f05a108c616880430b6208c41898347058d0e6611883479a960aaa194c4d70a321352193c5630dd213b455d42c7a88a0922162d04f07f2414a111c2490556088c00742a589f600ba13fc68f208d04fe1ba813e809b0bfc27686e90ac6013212fc44d20e108e6a0b8c76840b2264362885683f71ba407d41e7a422430c07d411f9bb22bec6f740f593c6122c5a9400d872e003411b402f868e079c5c7802f0fd22c3c07a874d0e922dcc5c6856b023e2d441a682fd1efe49a208fc11f005e2c3c1a381e7171e03d41bd856b0e921d345b987e9040a2d8c17b86eb005244041bc81fb10ea0c741a787cf058e2c9c0e88326840b00bc587834703ce2e3c07a8749171a1fa40ef8b3d276a27a208fc02f161e0d1c0f38b8f01ea1d245c68a8b023e49ac3ee411f805e2c3c1a381e7171e03d43a48b8d0fd21d345b983010d062cf46848b6306f6268c19440f5805e2c3c3f4834703ce2e3c07a8b73023e495c5458c451711047e01784f481eb00bc3f4811f01ea097a08fc02f0fd22d447228b8881eb00bc3f480f520ba2c3c0f38b8f104e0c245c38a8b0ba62e2207ac02f161e1fa417b82fd16c62d440ef8204805f0d1c0178f7b16c6079c5c7854f023e2e24376856d0b06136c3b58b7305ee0da412f856301ea2aec1a5948a823f0d1c0f38b8f0ed62dcc0178f7b16c60bdc1b489e90ada1d2408f8b8d070e09c45c492f31356043418e8688805f0d1c0f38b8f0ed62dcc4f48a8b005e08e43a48b8d04e2296c3ee921128b62e1211cc3470ada079c1628b8e83cf079c5b98239161e0e0413f920b16a109fe0f38b73068e08e45879505021a2e2413f8a8b1ef6201c5b1427f83ce2dcc1a38239161e5414086816d171108e65c4816f0fd208e49f38b62847305bc3f48b8903ce2dcc391834706f6430c62286e910e621e49088a8b243a1e5c186943d0052043411c8b870a02) (ReplayFast.packedGroup 6 0x450a0dfc1b705a104fe00b82ab052208dc362856706aa04fa0cfc0d91ee5043e0b68b4e81cf039c08784c7099a3d3a087c7351e05039e7a98f5d098a3c1a05ec07b017e002c05e40e181c209441a48f5081c33d3c1a98f56817748241ac833529a20ab407e81e880bf0364046805f062e0e943a683fa811b0f14014405f81b206ec02f80d9011a00b45e38248811b034c20d407d802e0b2479f90d080bf00b41128432805b01f420b810f0376023407780d3031a0484034830f03b64abc01680e70caa02ec197941304b6017a05dc91b2676511a016c1fd005a22ea046c0ef01a6090418f841b04e209ac1b68267001e42cc0fe808904f2246c0348201005b0d8c32b822e803701d426d802d011a02ec11280d306d60a4413782610112092427982370d8a0bcc00d841a817700b40468225061a190c1b5832d04c209240ac8d04811b00b428080d9033e4ae41d2874d011a139c1e292a9251a43ec181832d29fe05649968d05017621c407080f6811b0364014802d0dd202320cfc0d9005a023446681b882572dfc0c78b1a81e701ec95340bba0ce41cc1a1908480fb034c445402d81a601f42d880ef02c6057c7b881591f72037c03e818d027203ec05d8507092a0ba4827806701e6414c0f9901b005a08cc82c40f3868641349b99059005a406c9678d2324c2083436282ba817700a4266862b00fa058c077904e812b0ffc5ba408f9626063c5bb407d81b20564095850100de01a40b1815f07ce023c03e8273012a034419f8f12812b034478a407d819601f407d87f3012a29dc49e40958cb20e4c0cf88c5265a164c2ca8685107901f604b807d012a246ca5e408f80d20cc409580cb01f614040b1815902be000c10787bb01e6006403e807f017606fc1b1808f029a28542a790c70af614ec35a81b8837f06fc121820307c6481a0dfc1c10cd206fa079c7bb019601bc0348023252e03cc11e88a9044e23140cf8392847b090c1b1865d08c608ac462823c848719a4101420f82c6056453b808e84070acc0dfc41301a23c72095c15901a6030410180d9011e04aca1181be8407034c0ac816300d201bc28080c1017a4cec101820f02eb04ac0df81751a09083e07d83c506823f4412186691d52083c0dc434181b2025214bd3ff0805034e1ee84091ef6034c28281192a0a03641c940d3852e102480e80750c5610e406980cd00ea10242b690e71ef60f3436f82d3078a0ef421d83ab04ea3d341a08f5c879b10e406980cd00ea10242b690e71ef60f341e283bd087610f621e83770682468a21ed1d50686467221dcee504ea3d4a1e6c07500de10242b690e71a820f3221cc4091ef60f741c9c3c5072600a4132848884d32dfc1348b3a88670984007440987ba1024112841784920994120440987ba003c130824887bb102414bc29704ce09bc13883dd08b9104e07b827103090a5e7bd80d9078a00a4374829688130364204841325725174466864c882710247bd80d9011d02561e280950051102606c830903750eae77683411db90a5e07d808d8cbe3a2a02ec0c1017e0174a824051852e42d41d58411215e16dc20590b1215a07dc383870d217a42ec04688431f96014485c4403a6f20b9a1d5c297216a0eb41a990af21624dcc9ff89bd21750a5e5f390b1082a0eac19f90af273e0b4c9b98f790a0242ec80c81f5215a0acc0a3829715090eae0fa841517ce42c419f90af26e642ec9cf8f79215a0acc14b83ab00ce0832200d0790c560d4c83643f7a0d60eb419f83f721110ffe588818f13d50ff60f387dc87f71ba404343f98ab6535c2b443f7a7ba41da1fac357001d0f6657783d8823b101c08e43f38c560f1411f425da0fa09747e143f187e241bc83c834120c50fc61f88377005e417a1f8d06d068641821f7cb91174614dc5d2428596f22c540c789ee83af0a140c781d717010a164f786c313ed084e142834904250f7e1c683de86f3158c374837887bf019c8da43dd844a003a1edc3ef08ad0f661f791de805f100401743d788c200ba1e9c45f005d0ec622a802e875f11e401743ad87fe00ba1d3c4eb005d0e36274802e86ef0fec017435387f200ba1a4c3f7005d0d0e1fa802e86830fcc017433f87e200ba19ec3db005d0cee1ec802e84a3100c0174079867e01e210cc2510431007626f801c80030fe40004231869e08c2199c2fd06ed0b961728080864b0dbc1e9432387622a2218cc3ff09710bee1ac84b285f30dbc1a94085810a10220c9c553032503ce00980f285eb0ccc1a042d38b96104a162c2f50101036e2fb80da85870564248411b8236126215bc11b07b90406009810085330ff4017428b8cbe03ec7eb80868513043c168427f8522106c11b8017075d094e6b684c509863f9a128c4691ffe13348ea423f847e375a125cfe31ada131c8a0424783fa0d6c1bf834884333fe48d784c7237908564488b7e803b007419286c30a8e0c6c409902083bb11141a141b78646116c15541a59e720bec4f340b9807202e20c3c05727b21efc097415b8c1600ba070c0e10d3609fa091cb4915a62c6a081c46b005d03864b99042817343dc08183ce816f00bc423906a81431744996406787ae00ba000c2c308ea202400081b680c3061c1f340258dd227c2006c00d034a06ec005833b001a1a1c04480b9005e13cc1688723010e0a446778873243a)) (q (ReplayFast.packedGroup 6 0x2a0cec19d001510064c3800a816702cc00543ff8ed6002a09ac13500150ff621a800a820f041c00543fb8832002a10dc21b00150216042800a8323064400543eb931e002a1f0c9a700150f762f7800a87b3219400543cd8c8a002a1e1d0e7001507160e2800a87831b7c00543ab90de002a1d1c53300150e6641f800a872f23e400543959a82002a1c7cd6300150daea82800a86d333dc00543639a56002a1a5cd1d00150d1e7e8800a86831ee400541838306002a198cf7b00150c869df800a863f4ae4005431da256002a186ccc100150c26371800a85ef4a9c00542f38af6002a177c50100150ba627f800a85b3152c00542d18a0a002a165c74900150b262b6800a858f1d3c00542bb8e9a002a157c58700150aae2c2800a8537160400542958afe002a148c57d00150a262a7800a84ff1534005427d86920a6482f427988020d24128906e84231ba41084267801615342f982ae828b3fec7f381451e0d068e7f991a3099a462a081c1a3020627aa130c37d241a190a12dc6171309094e43a929f065105f6213842b1db903ce19f913880f3508c03c40e789da3ef2066c23f037e03340734083810603ca081c10302f9093609589f484970c3c0b3824307821872124d17106a645a2121c1672519090601c8462847b3ff426391ce846f10542c34233a2de25dc83b8229828e05047d287a11ff90896116800e844751e40b381f6843b0ff49d341e189162e42029c05307b106be0d781e1111108462b1836f24064402104c505152614144bb84ff04121d2432a8435033a103c35542099522083454c8153151103b60b380ec83a31b0c50741bf84a6092a097c777282e04ba0ddc19516e906de0db8299069246320dbd199067e46c20dac1670c39068e1d781c3173106660ac855b0f0506361bf839d0346498a0becb99038627d20b3c61702ce18644fa83d71745059e30c83d302060ebc5338619075e0b440b387230b96171c30b88df0a9a1bd430c83af07a6171c2e582d10a9a237c0b385cd0b92185c941817d03324f741d7844107a606349fb81ef067e015412b88fd235106663628a3f06225344905418da3821a2c8e3417d85a2160439185930b2e0a549108a6d010e1bcc36186e902f7472c19f91aa82cf18641d782d10c320f4c08183af0b96171c2e489eb033a110420f8a7524c205f209fd041069240fa096c44f08963c52092c547090903be57894d8818f0ba420140898dd24294794871281030c1c159407d85ee433a021c34f001d00b61c185e904a900ae835833f20ed005e83583ad211100360069063067e41ba006c3ad06a6417a005c00b05a2003402181250d2d0036168800b10b2003411b800b005a005c120400d80160b4442c800d0536003a006c00b048208240068291005608dc0c688590b624bec0518309044500ae005824105a209ac00bc64b0d2d003615c82c705a2002c120826b001a010c015400d802e099c006807c805708dc177802a801b002c2d882b9001a06da03ec00b10b209041358369069e082412480ef071e1f743ef92110f6648749c7831f005608dc18a807d1c5a1aec9e281b5043a031c111407d8a263aca015c6c50259005e005824105ee002c120826d0c760da41f587dd08fa144c779400b85a2005c20d8381001609249058237033200ac1488225072e0bc434b401782de002c12481bb07320b42005c017001604fc430921100560a4475c82aa8017005c1bf802b05220c6c18e834b07ea0e7411282ed072e002c20d823300f9002e00b8355046e0fd4114837f0e4600ac005824c802f0dfc0158291011209e4040835d046e0e7400b827d05e60dd4155928110ea1f3c18b82c9072e045434b413f82ce003ca0d82ed044a0e5c01582910422005c1ba813f0452002c20d823321a215ac43a88790f9e1e5c165817b03a21892005c00b037d04fe015813e8423059c26c800e82cf1c8c1bf816704ce2264126823682cf059c20d82d1036e00ac006416786fe00ac1488167047a0e5c904823704fa0bcc36292952626144c86887d910e60844210423d82de13cc015827e837706ec015c2d106160df411e802b049108f61a39277001d08ce1488111083508be1d789d0844f1b1417e885b072908364bb822729962a644bb82272996021c374822f151e0e5c3a783a3218621e43cb823d0c3e0f14098915f0466083211ec977044e532c043822f0dd22a3c1cb874f150a1b1411e915d09ca457a11ed0c310f21e5c4df823381b24be2117c977044e0e5c1d18a7e844f2a3c54b8467137d08361e293152029078e5498a8f152e083411981e3021a08f408680ab09a6119c4e0420f826238bc1c0856d1c65078e54b8233041a043411e81e3041e08cc106810d02620d141fc89770e9a2a5c12184410786089c746822e84871c0425092bf0de60f820f1c24302620d1416b92b50c4217fc0f18331048d090e1198a97041a043411ec56d0dc6119c1134233952e119c168420f92ee083c45f8130845f03140618b14844f03144e9420f893e0a22106c3d3152d018e4bb8321041a427c6868a970e16232c107806313b5083e1a8820f13824814552420f86a215ac9138f651d1249a443d80a3021a0bb43b894c104e229dc1d9420d8d0203040558f21132623847b4420385b227d440a8ae6840301cc2c841fd86564ef20f4cfe9098a) (q (ReplayFast.packedGroup 6 0xbbc01c80a101220adc004807f05e60a4418f815901e60cc46bb832128c2015405e87ed004503ce07d82d105de03cc0dc409581220adc004807f02c60c7c0ac82d105de0254351844103de0b9c05e832102da03ce0e280fa817b015405e409581f61ba40be407f85a2058c18f82ef27fe0f142738331265a4aa410582ef09ce4cb41e2833102b2058c35185f502ea0304220806f00d20b0c3f9807e80130bbc0b382b70122058c18f82d1076202549ff83c509ce0cc4954825b078a0cc4168800902c60c7c0ac81ef03e61fc43e2808f04560274222409585de0b4415b80090122058c18f80fb02b202540bd86bb0dd2059c26d80f3004d05f60be8353067e068a0bed193075a46f2079c02901e6464c8a0916d084e03641c58a5081e700a41a9833f01e61c4c71e91651fea118406c885310aa132c2648a5513d62044212417b85de0b440b18159012a059c0be81fb02f505f617782d102c6056404a816702fa00a4381847e82fb0bbc0b3815905a211f4198832102fa09d400d80d5090902560b380fb07ca0a5c5f3925908de05f40e181b9012a035419082751ddd05f64f5802500920744013832104ea05f215bc0b502c60c7c07d815905a20bbc34382b708d20b2419082ab04fe059c1d8827500561ba477b91cf235a035419e848088d3056407d82d105de07141c3c0fb064b126401442b782c60c7c07d82d105de0f142738331265a0fdc0e2c08f07ae0712105c469001a082c0e8425b88d211e4006409185a20bbc14482cb055602441d880da82db05b4014420b87ae023a0e2c08f050a158c033832513cd05b602483d70415045e1638b7681b7036c14e8b1313da07fc1648117061a2e9208bc1c506d60e0408b810d1f9225dc5aa816d173d07165bb81c5032a082415741c596ee0dbc16481c5173a398c5bb8b910f6a003c16481c5173a05a4069826512ee2d0412d8ddd109e0e1c3078649056e2d5206dc29d02de27b4239808f03fe23b45c88b77094e2e9406d80d111f63d92253c347001e010c5cf826b042111ce4f6837b053a07fc08b8977031230245cf445b85760aba14ec45b13d60a745cc445b88b62e8c23989ec88b7116422d89f4845f10d41178a96891b12343578400894b27444cb8ae088eb46fc1d691948193118c09d847481130224064402180423eda114c22922dd128e1d69008892b0b244d24463892a118a24fc475028e003224cca171f8d125e7dd83531f7d02060408ffc88db016c2364495875a0cfc7fc449189de2d5c3618b5e8917044c503448983122c5a232c465067e0eb489e44859d7e0cfc760441f883e0cfc1d6916a88ff413419f904e88c344e41c58028883f458c1a9916087ab48dc19c4167882209ca023c05b0072011a028c3d51f1e0d24230816703ea07cc7c69373007201447c382b31f225404a3b8efb0e0611347c98f951592107c1808c7288eb11d41a983ad1f3111d67d0833f1f3511867c4833f1f15117622e8461075a0d4c8c94471887a46d2230c45d054a11841a991b488c304e4286802908ba12c4230803902760d4c3c18ffa88c30d4c7d1445da37a1174803833f23460a948ea84611f4e00a40a0882322f5118622e9007027600a222ec2a523aa0cfc8d180390f05101637491b4856329dca8e8a7718da0b9a064ca9301922daa0ddc2c7055d06ae16c827f1431044676d833f1dbd042e144810a819304540888b16811304540898b0a81030cfc7fb406b82b60222023c0c9080900260d586a308c21174004800d056214344bb8633008e0b2c163810d05e6000c32f87a107761e0c01b81bb0e6601ac0e1847080d712ac040814d094e36f4035447193c605b44fb400988ba0ac42868633008e0bcc1488003001243da230d44903550ac60d5815908b906ae22e82f302060b1c35182cb107611844bb82ef0cbe058c0af81ab08ea003423486e908fa4bcc198833506560f14158847101b229e223ec2ef08f302540e181d088eb0bbc0b1815f03564de41f293ff03ee36f417381c108de29e400d86e908e344e41d6915088df0ef48d583ad23cd06ae2e7936b0cd206ac9be446b8eee0f9a234c469075a0cfc8dd4469a3220d4c8d04465a26e0d4c89944639fe20d4c7f944619076040c35184610c560032230c10308ba0bcc163813908bf1084219c32125e60e1c5574009894a0024219445d820620ec22e41bb837627aa22ec6a30c56020a22bc38d23a911560ad824c831f063c59d44499dbe0d4c773442b8d464a321d8c3d7076227aa20fc2c7251906de0db80d504f906de081808313d610ac0db84178d460aba041c4490105100e20f8416876f021c07d8403076d114e13f8441087e1a8c295829488430694686427d84fa1082047c08f13d9114627889f4833b003c13189e080ff025c04e807f0339112612883490532462a223c0ad13b9111611684f888772fb42338bf28873010c3e5443587a60f5c4fa4433a4a614ea0ebc4d313d907460eb81d105091086830833f20d9107e1a482992265106e164886317d9106620c825106a646ca20cd1d1069246e220bd13b067e44d2041c08323120d4c8cb4083867e0eb48d7400b8106002a209c8a7001508de11b800a84130824005411d823a002a207d01d0015045e08b800a88131d84005420f841e002a02ec05d0015100e2da800a830f061c00540b98172) (ReplayFast.packedGroup 6 0x203c00d84351459024e168862b005e058c177808b00120b4c9969373008a125c31582d3001200bc07d80450126139c0144093899a0682045c32100aa0b24979832b1aee00f40178009012e0f340458a3d01260bbc3a98241077e0bda049c2c91aee00bc004808b0f76025c07d83cd066218ac1e281be8117002404b82c9064201549798d77005e00f405f8093011619743a94097812e00240814097859200bc00482d1043500f601e8097018f0b246bb40b783d2453205ac23d236d025e00482af05a2040c15782d105de00bc07d803d001202d404b932d008a139c192409784fe0abc05a82d107fa002421f943100e2099c0cb4071805e00240068045886a023a01ec2af016a0abc0b1815f05de01c40348075005e03ec022816f05920cc497983c50dd20cd41958fb3230e40548e780df012e00f41a18d93235a121c567932c812f461c7d981f303de457c156910522460e2c14982bd18d501160388075005e03ec022802f0012115407d86e9239e090c8df407180ea025c18780c7012e002403a824b00e20c3c0b283f11002214204bc071005e03ec03a83f280e301d4315807500e20bbc04b84e7265a02da04bc02f070d01c601780fb0012090c125802107260122017c009005e0b4421a89ed075e2e8a02fc62b04f100be18b8009074a197c02f89f5005e01c4321835b001e05e43408075012e098c1e98a2c80e3017c18b83a5005e002432f817902c20c5c1e2805f004a002401781790d0245644fa8381073a0d6c0ce402f80be0c5c1d2800906fe0e74197810706c60e3c0c88025050601c401c80cd005d041e18b837f073a0cbca0d94450012041c0fe825528fa4a0c03a818d039d041e02f8317074a197c00489f500ea07bc0ed83c5004a056c22b405f82ce09fc02f829a819b06d407685f9203d025e1c6914880bf0c5c004816d0d02025c1ad864300be041c0884097862e0b240b680c10196002434094d7012e0f1495880cd02124eda066c16702da046c04b83c505920304065803304fe14aca4180cd0bea1cca066c317012e0f1416f816702da046c16480c1019600cc13f852b290600241114097862e0b240b680c1019600cc04b801900121a04066813704c24fd4084c07503de041c20c40cd862e0e94164816d0182032c01980970032535c08d865f05760594066810919c20fb415083a282db0dfc18b839d283651141d282c9057600240b98a3d03ca07f4a119283250a1b6c0b6417386fe059c18b839d065e506ca2283a50a560aec00482f70756174494985090e02128480f86f302db07bc0d4416780120a720b0c9e513ba111c64b411b862600243408303020e046c088805f13d9046e189861301820c0c1d280090d0203f432f83c5020e044402f802523b63d9c26f8817162904461e29149225a1c248ac41079e5e19b43378b4081fb01d403540bb91ae046c332406b81fa0bbc0b081110012197c31580bb05b2060c18e810704f213cc25d868101821aec20c80e102f20afc0b984f1071a01aa0b0c2ef020e064a088c31505de209c043834b0176002431583a502224204844837720ed02ee18a80fd05de00240f982b30daa02ec0c1411188aa023c033838d235d036e0b082c902220aac13f80da82c300245478157162631145cf4157962606244f6413fa36e045e1a991d682230b1c088811702432ddc0ca89ec822f002454741118596002408b812115fe044466d4121822e0d440048b9f06e22a3a088c37106a22e92079c31f0539034e19b839e80270b24a8080770302004c0c340cf84122a5a050c00912ee08241e1409b8c122c7204aca0102a62822004c07500110116033808e805f10f42389193005e46f2004c045001206ec31580fb061e055c0fa83c50135011618f862b001203ec02280cf04fe0c7404a82790dd20f7c047409b84320d4c1288404812b03cc01c84e707a2033c004804500d202541e2812106ce196432380f3085e00e401183c704fe0c7407d800301a6520c07e848d02c217ec04d810727bd026e154809b01820282069c04501a64f149d1860303ed034e0678009008a01a404a83c502420d9c32c839906ca000c13f831d01e6085c07d81f70e6606bc0ba92df18d202860508278819f03cc00480450072034c07d8095259e09cc1e785d5056a4f141c68249076207843ba404581e6044402280ce8223002404a81110012105a088c2130449034e0048095022207cc0f780d2822311241a482511dc1034e07980d303ed03ce00480950c5603cc088834905323b62079c009012a020c22981b681a700e4067c00907f60abc04a82d30eba1a8c96c4021804200a205ec2c70d5102560048095017a020c0d58437063a0a2ca1880e1055e0b1c13c86e9011e0e3403391b5078a033c18789e704920e2c89d40bd806602f4a5d80d304fe105c46f829a81a700cc05e94bb012a103c20180f30762034c4f640bd812a0f0405e877d081e03ce13e83b1011d02f61e082d9006607bc04a9431082e0a2c0b383c50bea03cc2098121061e1bcc07e87a100d229dc2d282b10fe602f4050813e817b52f405080bc82cf0f0404a82af058e197c0769431014206e2079c48d0df902f640789e713f6087451140a1811e0e340ec4095812a535c1f3409588d6500c9ee87f6812312d44f7407f878a17ec379838318d1002605a809502c6)))) (q (q (ReplayFast.packedGroup 6 0xa7202fcce100a70b24157803d0842001407d80530596017c03783c509ce4aa4183849104b9017e15782cb0c360b2409882d5060e0a8a029c2c9084203ec02989470261014e164803d084203ec03783c503da508c16782b900a6486c03b405381f613b483690330be200cc029403d800a1434164842101f60abc315827d04f2531c1e594bb0b960eac2ad842b00dd00461798000800b020c02f861b007a1aac165800500da0184352852b251207c429480fb05921084044806f078a210c24e8307080231a411c801109f10226164812f088900f602f808301b60014164852901120d1457e8409080e1084157869f00790226041805f00da036c00281ed01f60b2421082af05961a7c044823f007a0f14167921b0181022628f852919c204741f684b70b3e0a9c12c408380be147c29480050a560abc0c1822105390206164842080bf00140fa82c90842017a002c2c905e60ba40cc800480ef2a5c16480c10d02238405582031e79019e374802680b70aec4134059898e03ea028c0030a19013e4f7819516f1009e0138047005e0222013c3c5005e04c47f3802701ae034474a94311e0d009e1e2802f02623f9c0278423004e014406f8ffb27ba500c05e40519fce009c163868707120f6c30d880d017a1f0402c823504ed009e4fa869b0d261a64803900d0b1e009a027c02f02620f140278fe7200e1a6c4fa80bd058e27ac4f8804700b208d40288e95085212fc7fa8fd909da04d48014059a00e234c06085fd02890146356877702aa0512027c1f501e500f6096825f1e3500d617c89ee804701cc03680228067112c7e084c520f500ae3648974802f49644ba401381b62e8a002c00507fa006c00b897705ee00cc009808b07ed005e00d82af000a000400b813b028200ac0fa800700b64f2c01a402b9f2e459c260833f00b608a200bc2af0056005c02d81f52796417409e8f76806b3e7c1d68fa8800b00f40278039037a01dca808059000a07d403380351046014402781bd0072540403b8059000a07d4033803501be02040814067800a07d401c950100ee06f49c885d5079e014406f808313e20edc36c4051a37e09448db4035806a43ac7d291151eaa47348df8051228500d61a9803480a30f549f64035a3d23d8c88d90ff1f52454c19c85f11425001601a803900ee0164a8081bd009e000400282af26e60acc07680af022a044c05a8efd1f4a3e14033833b06a602c402840b5827a45bc8c280cd221d02be11780db01be0f5c7d2916f0526271a01ac03900ee06f405789770eba1d8c1198035074e045a057c0b50103020401c8077037a00d40578083845e0e9c09f4081807254040de827f00ee00049cf8295006a0b2405b8083010102d601c9501037a013c06d80b5273e0b4c3088373071a041a05ac07700b207da027c03911520b640f8803d017e06f403b9501096200d40f980b901be1aa402782b1078a02d205fc1eb0072000401e81bd2a0207cc05f80df0d52036c0278fa522de44541eb813d057a0ac44e440bf807a07cc0de8001045e126c1a98fa5027a45ba05cd50100020a5407080b70592020e0688435091608ba040cf5f098a3d5203dc00327ad01561eb80da808f00bc106400180023fdc02a807b00023fdc040900906a609447fe80472009020603d80010efa3fda03dc0011fee01ec04080831ffa0d248029373202603240fa82431fde1c0c80a4083810201ec9ee408180f600047fb900906a609447fe900526e64ffc80986ff202901ee0008ff700ab10441574001800208dc00083b90101000603d8055000101ee8048e9701063fa202ad0090d363fa2000c4a320120ee400090050d921c1480a40018172108c80485b70946102c7fe8001089611348078f09081a015403d80bf1fba3fa411a8511267e2b5a05cc4a3055e102c14e80db1ffa113413a8f0881071a6c06b831881032f9c04040758e1619b40ab4037805e279a01ac65f010e04044139452801b123c204400788ca00d40418037001a000c21a80d913a2001c2608075093e048408c841f073643ea003c035086a020c0018037001a03644e8865f000e015c009848b08c5022e1068420806f00dc06f8474806f040c01b80830006143416c847500560aac1fe82c905ee0edc0338156806f020c001850d05b2083407d847500560aac03382c9094900d600480350066004c05c8110806b02e408880df02120024045800d002600d401b811b01aa26fa08dc08300ea046439986e908b904460048421001902e606f82c708e9022e06f800901f6021c4f8808b11aa0d1c1ae81cd0172042677083ad1db1041e16c8087051606c4076c0fb06d2021a06fc0c90762036a064c0c9011503361ea93a08193019c06d409b8602024c58b809706de0c9c072809b0d760b1458440978dd2151400e813d1ced024e0218347124d022e07d94cb010d01e683c868f20f501d6064800c80e30b9c7a487f100f101be210823e804300bc004802080d30a940a84045a84600a2010c24d050a0314047400382b2000a00dc0750c56000c045801b005e0024121804500bd006e017800301f6022c0048045047d000e045803d00120bbc16882f30522000c315809300e206d403780690b3e4d4c00d92c92672124a00dc00905a218ac01e808b005e024c03881ef048603b40228257005e03ec16880090042) (q (ReplayFast.packedGroup 6 0x21c0108009055e0e541e182c712ee013c5c0801d0d86025c0a3831b064d008600080090042010c0ca89770786136c05080330022021c06f8389084200ac022c10d092900c60008030808700040218031861200c2021c0010086028401840438022021c021837106a22eb2021c3010022021c019802106de054c072823107520c9c17c86bb021a12545f28bcb060e372201ec00105560abc16c8050806700040108015002200c40508309032a2dc45b483010f5900c602a8021802a2794018800907d610840108011010e00cc29889be8067027c4e5403187d6279c0008011070a4bcc0868087006a00040088087070a4bcc08683950612136c06f802b87224472010c01113ed00560008015058e0c7c00882ab05b2243c00483970a4e0c441fe80b3006200040048015058e0aac13f8977063e004416c890f072e149c18883fd01661244010915d1d5200cc04e80eb07b200ac58a40338002005416382ab05b20c7c188800904fe25dc008890f09223aa404e83d9161200ae06c8d088043067c7c8401585720044010802b0066065400a80868067008415c86eb0002002400889770786136c05080871306032488e8875253e0ca408680010012117a015c00100420ae40088009005625dc05083c309b61bac04389830192108488e8875253e0ca40868432805700840088087022a1bb40008011010e00ac14d84ed006a0ba488e80df04a500ae16c80348043002454480010dd6008401580330612013a019c011010e045427686eb01be11dc194402b85720232010d3c101f5005e1b78090802300041864005800a0a7c5cd4005800a0a3c3348b9309222eac17f8639002200145d58b930c720a3c24880170cd2422c46b8d21095e0a3200bcb93051e12441aa8bab272a219c3b686390a920bfc334801116d21f240a48ac080230c2c4cc866522fd001627080868003008401e8017006627d40158001000a011c01782c902ae01d4021861f00220f4c1748839020a3eb2021c2c9006600f44fa8001000a00bc03a80470042005c015852b0a3e0aec17983e9053a139c2e2830b1332050c33083f9088500f600082c9000a011c019802f02ae119c9774033804200141f5801680570084002868106fe508c00b830b09a100860008005008e0b2424489f080030014000808706ba0b0400282c900370ef40134001800a0b24033800107d60012008c005008e1ba4276815c80030004086801100560084744801a80430bcc010402b802227d40028047059219b46228a068043001401782c9068a3c8408690931d120194503844d20ed000600889f5000a011c164802105e600040898a070cda1ba40229092804300140238c45003700444fa8005008e0b24503866d0dd213b420e4011802e00441798005074a0c2c0024011800a004400b80470226043416486e90052508c27385c50036300c276907b00f20afc0d985148037001437480292846011c008810d09da41ec019844f20da069c78b4017800a0b240334011800a0b240338011000a00bc16483451332014a008c011000a039c0234005800a0024164801713ba2c6c2338b12802f001400480170d020b24060800301f614ac28f8529003627d40bc8021011e02b41e984591ed23d644f5875309be08844f74021802e23c400dc0050012005c34082c90182008401580a70cde3c6c01080050592006c047402b802e063c010801701862d02010c017000a002407d82c9049a11446d7879710f2008488e8c528043001400482c9049a005c2288daf0f2e21e49ed80fa802f001400480fb002e00844f389f527ce079c3ee892d001e513c4f24021804200ac1388017018603ec9f3800516ce091429694ab08720d341668b548057005c10f8021800a00245d18017199a03ea00bc00500120b24126808f002e006e054801b09a5005e00282c90012093400b81d70037043400d401782e2028c00282c9011e002412689e701f6008407e89e3135203e44f288bb001d001607d82c9000a005c03180db008602a44f380610056447443c879708420dec9f3811f139100ae030801700c6036c02180a900be0dec00280fb0592044c01e8a290f2e21e40158131078a0ecc3748fec80c3005c03080428057155c95e93c30055018e03183c501f61ba4040802880c7010c040806303f6017c00b837b000a155c68c88790f2e05dc08681db00e1018e00b806181f60b24055803d1889017e0518043802e03ec04085ec807b062c0c489e68057076c1c182c9217e0b8c1a282d6802f001407d82c90dd2108401483c50056005c02f803d0086024c1b8821104ca2a7202fc3c50592127403f8c690d6e076c17083451176014e1fc80ca808700ac07d86e90592108401483c5000a00f4060884508363c6a00bc02b01f61ba4164842100520f14a11843b0842005c6738a7e807b0b2495e8787068a145a00bc42d289a207a002c005002e0bcc029804300be010c00b82f3007a0b24210820900c6179202fc2c9162a2c4c586809b08ce2c6a021c0fb05da0b24210803d002e010c62288cb019d010e17982c906f23114021820900c5014e164842101f600ac62289be80570b244ee4017807a0b242108005055e014c01582cb0c36017c300801680bf00f4015861b00a63384713402b83ea0b24029803d0842017c670802a80bf0abc16e805f11be) (ReplayFast.packedGroup 6 0x1372005c00106d60d8c09480110086008c208800a802300041b181392a0200e400b803d000d003e000836b06c604e401683bb2a020f2400b8aaf000e00744494009801200b40ff400980020e04905800106c609d4004899916ae2d34000835b0f4e4f0432f400980020ffc334806f010a03d42488ef080030024016800080130084004830101f6018c0178069021a003c0638010801f018c6734009813e0182000c0010272069400f8001162a00240078b1d161a015400987f8801f007c49280018002003c013800900922e94000800f004e0124014830100c604945ce40298002003c013804916ed009e004806100ce017c031830100ea525c9c74001800209fc0048033007d004e92280ae800303ec0048027002619a403c8001029a04e401d822c8027125409c801306be0c1c014400186be074c0e5800080530a0402082ea8027004c0048063009e2d3c2708b80802700242488033212d0026009802900122dd2014c30100c600a4033836f015e093c3ee4029805203ec01386e9008a09ea014c01f0602018c02a80af0fba484400f80ff00a9004e0108013008603ec01384db092a04340148063060200bc673814f00a2025a014c13916f22d3c19185630dd20bfc363804d06362aea010c01f02722c3402a842100a2339c07d40138042027c01b801280430084013c0fb077a0f140148063009e4f045b0402182d20d8438e8289070a125401380210682436c04682e50cba081a017c0f10f19008610081ac803f0084024801f004201c40b780ab005e018404d8095001e0274256944f00d9007e018801f006a018200fc02100ee00c404192170fba01c4256806d1eca19ac0b7809d289a007a01ac077004205bc018809d00e212b40368d350dca03747b2403180ee01fc010401f94b6007c41a81df00c90086052807b00620084009800f16ee014c1b68e63173a00b404f4031806a2a3c017807b16ee004c028802106a252ac3f0876d06da398c5ce8723015a00c4035815b16aa089c19982fd0d8a016438a4035802601f45bb803501f501f603b8013010e0dfc03b8d09262e076c5b34021974a0084047802f151e004c007807700fa0f745a0408f8026023c03d8086806b0c040288034811f003c5cf807b188a4f9c5b38b77151e049c0fc408780fa2d02010c0a5004201ee0b7808e80432ddc04387dd2422485c03a834f0ad60084a1e8daf00f644049138b67021a028c49b8b40814b029404f8012814b00bc0168b9d151e01dc2e98b9e8143070417d4011814a01440504009958a0042002c009000a0042058c009017502be3a08010815b004400483ee8157002454b40a980121d12053cea90021029600482690021028600482150021027e1d78010813b0024091409b802200240954099801203da000c0010a05025e00483a0812b0294008409380120772048c00909410236000847a81170024000821a8113071c00840878476004200fc009003d021600481d481074be40084081800240c203fc0c3002101f69da801080f7391c008407980120f8a03bc189002101d6135801080e302a4008406f80121992036c00916dd019e0048baa80cb00245ae4063832a0042030c00916fd017e0048bb880ab002458d405384de0042028c271002101262338010807f000415540178002005a01ec009036a17e40178aaf03ea063201ac18b01dd009600492be8023002400889f513d611644f6401d8012090a00bc5af28920602008c001078600740088017006a0e2407d89ef004a00241c489f5024219b44b082f9008a279201ac009002e00741c482e9007a10d4090401793e2005c008801d009212540868034802f002400882e913e2005c03d8049070a05fc00382430371005e00489f5003a005c930800f04da00f467389f0807b00241748003045d005e0048003002e0ba4117801d13ee0d441b889f0802f000c4df801d0602005a008c03d003a000c4f8803f00a2003c17483890022014c4e080950602283c29a832680a7007400189f1007e39149f385ed188a271c4e481df01550146004897f13e900fe001801d07121082012c003137d007600489f5003a00944f8803f0086000c17489cb14aa0ea45008495021a0314529404380020f0a01fc009003a009421a8a52804b00041e18001007a0f84174804713e2266400789f7001213b437489f506ae081404b8303148100760248025007e2794000800906d600bc0218309041e27c400e82f1278213cc520404380120dac017820f13e20074178803709e628fa01fca47007e00dc529403f80020f3418489cb13e24f0452a4037801210d2012c037004a108201ec009086a27b2019c0090ea500c600083cc805b000418440278e3a1ff2012c025004d00ae000803f08620262010c37500f9007601781e2802b0ba427b401186f60dbc5004009804200b40048a89004200b40158015002200245b08b8100622de4019803d07ea0534074801d01f500f604b80fa806704141918669030a3dca016c011010e0fac49e802b80020054008808700560c7c16383eb008e0c44155803d1bba0b643198b71169a35745b4402b801200845448001001200540108b6108421254086802b09b600440438b81021e0c1c0198b790612037c45c929f10ea20949ed866b1676076c0168084806700742a280e9029a0fd2015c0010022))) (q (ReplayFast.packedGroup 4 0x36005800102720c440824009850207247154007801e0034272800700120ba422d8000801b007c003800905d2000400783c506fa1abc002813900b60a0436b830527c238ac1da8afd003205ac247800d002a028417a80b100560224049814a8013000400783c50d5e002400893e11c550046000800f00120d641e2837d0d5e001409c83b50ab6015c16d8afd05aa00640b582f509064b2c15d80d280134c14004400f800a000409c801b06fa002c00783b515fa0a1c18582e303d6066c62f8668801f002c0008005003622bc3348289057600fa005c02d000d002633489d506ba0aec0854007800a007c04f8054800b04e4002800106d60eec18583632a0200e41c090fb08da0cb4003801d03de0b8a002c00900020e04040836b07fe05a409c8017001e002c09980e3000a0044123820e80230a3c0094005802e0014004828f00210016000800907fe0014000836b00120a3c09c807322520ffc007800b0cd2025c04c83c501523eba00bc00107fe0024002c02d00090026004800f00020dac086836307fe04e40058017155e13cc5af8b5700962d3200bc00106d60024005813927b2038c71783ff001e0d8c0b4805d09e601940088247002719a41e28491077a3a02008c00f00020ffc3348043082210541b18a3d088202440128491014e) (q (ReplayFast.packedGroup 1 0x160238001803e00140058b150002001c1b480ed0012003458484e1163900361ac895d0035002600080050016001c09c8afd001a04141ac80090035) (ReplayFast.packedGroup 0 0x50116000c0038001009202aa003c001151d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34838 : (runProg 6 (evenMask 217) (s34838,get4 s34838 0) p34838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h40 h60 h63 h64 h68 h72 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7379,(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R Z4773 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R Z5287 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R Z6476 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z3978 u14 14) u72 72) u78 78),(R (R Z7473 u64 64) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R (R Z4906 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2053 40),Z5621,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6704,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4170 u14 14) u78 78),Z7559,(R Z506 u78 78)⟩,⟨(R u60 Z1432 60),Z5040,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2281,Z6066,Z2281,Z2281⟩,⟨(R u60 Z3055 60),(R Z7056 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4534,Z7725,(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6300 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3385,Z7209,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7404 u80 80),(R u65 Z32 65)⟩,⟨Z1119,(R Z4809 u72 72),Z1119,Z1119⟩,⟨(R Z1920 u103 103),(R Z5448 u107 107),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6528,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4018 u72 72) u103 103),Z7492,(R (R Z299 u72 72) u78 78)⟩,⟨Z1337,Z4926,Z1337,Z1337⟩,⟨Z2157,(R Z5680 u103 103),Z2157,Z2157⟩,⟨Z2871,(R Z6936 u80 80),Z2871,Z2871⟩⟩,⟨⟨Z541,Z4238,(R Z7631 u64 64),Z541⟩,⟨(R u29 Z1473 29),(R (R Z5089 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6113,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7081 u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z802,Z4616,Z7756,Z802⟩,⟨(R Z1655 u80 80),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),(R (R Z6346 u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3493,Z7259,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R (R Z7427 u80 80) u88 88),(R u65 Z69 65)⟩,⟨Z1167,(R Z4831 u72 72),Z1167,Z1167⟩,⟨(R Z1973 u104 104),(R Z5524 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2754,(R Z6568 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4099 u107 107),Z7512,(R (R Z350 u72 72) u103 103)⟩,⟨Z1370,(R Z4973 u107 107),Z1370,Z1370⟩,⟨Z2188,Z5736,Z2188,Z2188⟩,⟨(R u60 Z2957 60),(R Z6973 u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z571,Z4362,(R Z7658 u88 88),Z571⟩,⟨(R u93 Z1495 93),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6164,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7116 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4734 u72 72),Z7788,(R u84 Z920 84)⟩,⟨Z1737,Z5213,Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6388,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3551,(R Z7303 u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R Z7446 u80 80),(R u65 Z127 65)⟩,⟨Z1204,(R (R Z4862 u72 72) u107 107),Z1204,Z1204⟩,⟨(R u40 Z2037 40),(R Z5561 u103 103),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2782,(R Z6652 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4147 u14 14) u78 78),Z7533,(R u65 Z434 65)⟩,⟨Z1407,(R Z5004 u103 103),Z1407,Z1407⟩,⟨Z2246,Z5845,Z2246,Z2246⟩,⟨Z2997,Z7003,Z2997,Z2997⟩⟩,⟨⟨Z607,Z4430,Z7688,Z607⟩,⟨(R u93 Z1533 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),(R Z6246 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3319,Z7160,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z971 84),(R (R (R Z4754 u14 14) u72 72) u78 78),(R Z7831 u64 64),(R u84 Z971 84)⟩,⟨Z1789,Z5240,Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z6434,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3616,(R Z7333 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R Z7387 u64 64),(R u65 Z20 65)⟩,⟨Z1095,(R Z4777 u72 72),Z1095,Z1095⟩,⟨Z1852,Z5303,Z1852,Z1852⟩,⟨Z2628,(R Z6484 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z263,(R Z3984 u72 72),(R (R Z7478 u64 64) u80 80),Z263⟩,⟨(R u93 Z1293 93),(R (R Z4910 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R Z5638 u107 107),Z2083,Z2083⟩,⟨Z2841,(R Z6886 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4175 u14 14) u78 78),(R Z7576 u88 88),(R Z510 u78 78)⟩,⟨Z1442,(R (R Z5060 u14 14) u78 78),Z1442,Z1442⟩,⟨(R Z2290 u107 107),Z6078,(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨(R u60 Z3062 60),(R Z7067 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z782,Z4556,Z7734,Z782⟩,⟨Z1606,(R (R (R Z5151 u14 14) u78 78) u107 107),Z1606,Z1606⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6310 u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3417,(R Z7228 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R Z7408 u80 80),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),(R Z4816 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1937 40),Z5464,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2714 113),Z6536,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z309,(R Z4030 u72 72),Z7498,Z309⟩,⟨Z1351,Z4932,Z1351,Z1351⟩,⟨Z2166,(R Z5694 u107 107),Z2166,Z2166⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6943 u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z550,Z4314,(R Z7636 u88 88),Z550⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5093 u14 14) u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2318 109),Z6120,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7085,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4636 u103 103),Z7763,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5173 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6354 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,(R Z7282 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R (R Z7432 u80 80) u88 88),(R u1 Z99 1)⟩,⟨Z1172,(R Z4839 u72 72),Z1172,Z1172⟩,⟨(R u40 Z1978 40),Z5533,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2764,Z6580,Z2764,Z2764⟩⟩,⟨⟨Z356,(R (R Z4122 u14 14) u78 78),Z7517,Z356⟩,⟨Z1383,(R Z4983 u103 103),Z1383,Z1383⟩,⟨Z2204,Z5757,Z2204,Z2204⟩,⟨Z2964,(R Z6978 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z578,Z4378,(R Z7669 u88 88),Z578⟩,⟨(R u93 Z1499 93),(R (R Z5111 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z6184,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3304,Z7125,Z3304,Z3304⟩⟩,⟨⟨(R u84 Z924 84),(R Z4739 u72 72),Z7792,(R u84 Z924 84)⟩,⟨Z1756,Z5218,Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z6402 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3566,Z7307,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3877,(R Z7451 u80 80),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1211,(R Z4869 u72 72),Z1211,Z1211⟩,⟨(R u40 Z2041 40),Z5577,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2786,Z6662,Z2786,Z2786⟩⟩,⟨⟨Z459,(R (R Z4155 u14 14) u78 78),Z7537,Z459⟩,⟨Z1411,Z5010,Z1411,Z1411⟩,⟨(R u60 Z2250 60),Z6036,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7017,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4446 u107 107),Z7698,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5131 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z6260,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3328,(R Z7169 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z4758 u14 14) u72 72) u78 78),(R Z7841 u64 64),(R u84 Z1017 84)⟩,⟨(R Z1814 u103 103),Z5253,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6448 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3620,(R (R Z7342 u64 64) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7395,(R u65 Z24 65)⟩,⟨Z1102,(R Z4799 u72 72),Z1102,Z1102⟩,⟨(R u68 Z1859 68),(R Z5423 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u84 Z2661 84),(R (R Z6492 u64 64) u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z273 u14 14),(R Z3995 u72 72),(R Z7484 u80 80),(R Z273 u14 14)⟩,⟨Z1316,(R (R Z4914 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u109 Z2128 109),(R Z5657 u107 107),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,Z6912,Z2847,Z2847⟩⟩,⟨⟨Z518,(R (R Z4184 u14 14) u78 78),Z7590,Z518⟩,⟨(R u84 Z1450 84),(R (R Z5064 u14 14) u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2294 u124 124),Z6088,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u60 Z3072 60),(R Z7071 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z786,(R Z4568 u107 107),Z7738,Z786⟩,⟨(R Z1629 u64 64),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2505 49),(R Z6322 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,(R Z7235 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R Z7412 u80 80),(R u1 Z45 1)⟩,⟨Z1146,(R (R Z4820 u72 72) u107 107),Z1146,Z1146⟩,⟨Z1957,Z5477,Z1957,Z1957⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩,⟨⟨Z322,(R (R Z4050 u14 14) u78 78),(R Z7503 u88 88),Z322⟩,⟨Z1356,Z4957,Z1356,Z1356⟩,⟨Z2177,(R Z5711 u107 107),Z2177,Z2177⟩,⟨(R u113 Z2927 113),Z6948,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z561 u107 107),Z4334,(R (R Z7642 u64 64) u88 88),(R Z561 u107 107)⟩,⟨(R u93 Z1487 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6134,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3196,Z7091,Z3196,Z3196⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4652 u107 107),Z7777,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5179 u14 14) u78 78) u107 107),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6364,Z2522,Z2522⟩,⟨Z3506,(R Z7291 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R Z7437 u80 80),(R u1 Z103 1)⟩,⟨Z1193,(R Z4850 u72 72),Z1193,Z1193⟩,⟨Z1996,Z5537,Z1996,Z1996⟩,⟨Z2772,Z6588,Z2772,Z2772⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4132 u14 14) u78 78),Z7524,(R u40 Z363 40)⟩,⟨Z1394,Z4992,Z1394,Z1394⟩,⟨Z2211,(R Z5766 u103 103),Z2211,Z2211⟩,⟨Z2982,Z6983,Z2982,Z2982⟩⟩,⟨⟨(R Z590 u4 4),(R Z4392 u103 103),(R Z7676 u88 88),(R Z590 u4 4)⟩,⟨(R u29 Z1504 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6200,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7139,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z936,(R (R Z4743 u72 72) u103 103),Z7819,Z936⟩,⟨Z1762,Z5226,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z6412,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3581,Z7311,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3881,(R Z7457 u80 80),(R u68 Z182 68)⟩,⟨Z1221,(R (R Z4878 u72 72) u103 103),Z1221,Z1221⟩,⟨(R u40 Z2045 40),Z5598,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u63 Z2801 63),Z6674,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z485 u14 14),(R (R (R Z4159 u14 14) u78 78) u103 103),Z7548,(R Z485 u14 14)⟩,⟨Z1416,Z5017,Z1416,Z1416⟩,⟨Z2255,Z6048,Z2255,Z2255⟩,⟨(R u63 Z3018 63),Z7028,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z729,Z4462,Z7712,Z729⟩,⟨(R u29 Z1564 29),(R (R Z5136 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u40 Z2446 40),Z6276,(R u40 Z2446 40),(R u40 Z2446 40)⟩,⟨Z3339,(R Z7191 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R (R (R Z4762 u14 14) u72 72) u78 78) u107 107),Z7846,(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u40 Z1819 40),Z5263,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2591 49),(R Z6456 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3637,Z7353,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R (R Z7399 u80 80) u88 88),(R u65 Z28 65)⟩,⟨Z1111,(R Z4803 u72 72),Z1111,Z1111⟩,⟨(R u45 Z1873 45),Z5438,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2670 84),Z6512,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4002 u72 72),(R (R Z7488 u64 64) u80 80),(R (R Z295 u72 72) u78 78)⟩,⟨Z1327,(R (R Z4919 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2150,(R Z5666 u107 107),Z2150,Z2150⟩,⟨(R u40 Z2856 40),(R Z6932 u80 80),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z533,Z4216,(R Z7617 u64 64),Z533⟩,⟨(R Z1462 u124 124),(R (R Z5068 u14 14) u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2302 45),Z6106,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7076 u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z796,Z4596,Z7749,Z796⟩,⟨Z1639,(R (R Z5161 u14 14) u78 78),Z1639,Z1639⟩,⟨(R u113 Z2509 113),(R Z6336 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3472,Z7248,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3771,(R (R Z7422 u64 64) u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1154,(R Z4827 u72 72),Z1154,Z1154⟩,⟨Z1969,Z5499,Z1969,Z1969⟩,⟨Z2748,Z6556,Z2748,Z2748⟩⟩,⟨⟨Z343,Z4074,(R Z7508 u88 88),Z343⟩,⟨Z1360,Z4968,Z1360,Z1360⟩,⟨Z2184,(R Z5727 u103 103),Z2184,Z2184⟩,⟨Z2942,Z6953,Z2942,Z2942⟩⟩,⟨⟨Z565,(R Z4346 u107 107),(R Z7650 u88 88),Z565⟩,⟨(R u93 Z1491 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6150,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,(R Z7109 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z905 u20 20),Z4702,Z7783,(R Z905 u20 20)⟩,⟨Z1712,(R (R Z5188 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3545,(R Z7296 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R Z7441 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1198 u88 88),(R Z4854 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2033 40),Z5547,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2776,Z6630,Z2776,Z2776⟩⟩,⟨⟨(R u40 Z373 40),(R (R Z4140 u14 14) u78 78),Z7528,(R u40 Z373 40)⟩,⟨Z1401,Z4997,Z1401,Z1401⟩,⟨Z2215,(R (R Z5824 u103 103) u107 107),Z2215,Z2215⟩,⟨(R Z2993 u124 124),Z6992,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u68 Z600 68),Z4407,(R Z7683 u88 88),(R u68 Z600 68)⟩,⟨(R u93 Z1527 93),(R (R (R Z5121 u14 14) u78 78) u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R Z6232 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7154,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4747 u72 72),Z7825,(R Z960 u20 20)⟩,⟨Z1773,Z5230,Z1773,Z1773⟩,⟨(R u113 Z2558 113),Z6426,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3596,Z7318,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3885,(R Z7468 u80 80),(R u1 Z195 1)⟩,⟨(R Z1227 u20 20),(R Z4887 u72 72),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2049 40),Z5606,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2820,(R Z6688 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z499,(R (R Z4164 u14 14) u78 78),Z7553,Z499⟩,⟨(R u60 Z1423 60),(R (R Z5030 u103 103) u107 107),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2261 60),Z6058,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3049 u107 107) u124 124),Z7039,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z748,Z4494,Z7720,Z748⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5141 u14 14) u78 78),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2458 u64 64),Z6286,(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3375,(R Z7203 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z1042,(R Z4769 u72 72),(R Z7851 u64 64),Z1042⟩,⟨(R u40 Z1824 40),(R Z5271 u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2605 113),(R Z6468 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3644,Z7364,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3668,Z7381,(R u1 Z8 1)⟩,⟨(R u93 Z1082 93),(R Z4774 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1835 40),(R Z5288 u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2616 113),(R Z6478 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z3979 u14 14) u72 72) u78 78),(R Z7475 u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R (R Z4907 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2054 40),Z5623,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6708 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4171 u14 14) u78 78),(R Z7565 u64 64),(R Z507 u78 78)⟩,⟨(R Z1434 u20 20),Z5047,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2283,Z6068,Z2283,Z2283⟩,⟨(R u60 Z3056 60),Z7059,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4536,Z7730,(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2484 u80 80),(R (R Z6302 u80 80) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3386,Z7212,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R Z7405 u80 80),(R u65 Z34 65)⟩,⟨Z1131,(R Z4813 u72 72),Z1131,Z1131⟩,⟨Z1924,Z5449,Z1924,Z1924⟩,⟨(R u49 Z2693 49),(R Z6530 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z300,(R (R Z4020 u72 72) u103 103),Z7494,Z300⟩,⟨Z1344,Z4927,Z1344,Z1344⟩,⟨Z2159,(R (R Z5681 u103 103) u107 107),Z2159,Z2159⟩,⟨Z2877,(R Z6937 u80 80),Z2877,Z2877⟩⟩,⟨⟨Z543,Z4239,(R Z7632 u64 64),Z543⟩,⟨(R u29 Z1474 29),(R (R Z5090 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6114,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,Z7082,Z3158,Z3158⟩⟩,⟨⟨(R Z803 u14 14),(R Z4624 u103 103),Z7757,(R Z803 u14 14)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5168 u14 14) u78 78) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,Z7263,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R (R Z7428 u80 80) u88 88),(R u65 Z70 65)⟩,⟨Z1169,(R Z4833 u72 72),Z1169,Z1169⟩,⟨(R Z1974 u104 104),(R Z5526 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2757,Z6574,Z2757,Z2757⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4104,Z7513,(R (R Z351 u72 72) u103 103)⟩,⟨Z1374,Z4975,Z1374,Z1374⟩,⟨Z2197,(R Z5738 u107 107),Z2197,Z2197⟩,⟨(R u60 Z2958 60),(R Z6975 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z572,Z4364,(R (R Z7659 u64 64) u88 88),Z572⟩,⟨(R u93 Z1496 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),(R Z6168 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7117 u64 64) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4736 u72 72),Z7789,(R u84 Z921 84)⟩,⟨Z1749,Z5215,Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z6392,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3559,(R Z7304 u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R Z7447 u80 80),(R u65 Z128 65)⟩,⟨Z1205,(R Z4863 u72 72),Z1205,Z1205⟩,⟨(R u40 Z2038 40),(R Z5562 u103 103),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2783,Z6654,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4148 u14 14) u78 78),Z7534,(R u65 Z446 65)⟩,⟨Z1408,Z5005,Z1408,Z1408⟩,⟨Z2247,Z5848,Z2247,Z2247⟩,⟨(R Z2998 u124 124),Z7004,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u68 Z611 68),Z4434,Z7691,(R u68 Z611 68)⟩,⟨(R u93 Z1535 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6252,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3320,(R Z7162 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z979,(R (R (R Z4755 u14 14) u72 72) u78 78),(R Z7832 u64 64),Z979⟩,⟨Z1791,Z5242,Z1791,Z1791⟩,⟨(R u49 Z2578 49),Z6436,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3617,(R Z7334 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7390,(R u65 Z21 65)⟩,⟨Z1096,(R Z4779 u72 72),Z1096,Z1096⟩,⟨(R u68 Z1853 68),Z5308,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u60 Z2645 60),(R Z6486 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z268 u14 14),(R Z3990 u72 72),(R Z7480 u80 80),(R Z268 u14 14)⟩,⟨(R u93 Z1299 93),(R (R Z4911 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z5645,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2843 40),Z6887,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4176 u14 14) u78 78),Z7581,(R Z511 u78 78)⟩,⟨(R u84 Z1444 84),(R (R Z5061 u14 14) u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2291 u107 107) u124 124),Z6080,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨(R u60 Z3066 60),(R Z7068 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z783,(R Z4557 u103 103),Z7735,Z783⟩,⟨Z1623,(R (R Z5152 u14 14) u78 78),Z1623,Z1623⟩,⟨(R u49 Z2490 49),(R Z6312 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3427,(R Z7229 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R Z7409 u80 80),(R u1 Z42 1)⟩,⟨(R Z1143 u88 88),(R Z4817 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z1940 40),(R Z5465 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2719 113),Z6542,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z310,(R Z4032 u72 72),Z7499,Z310⟩,⟨Z1353,Z4933,Z1353,Z1353⟩,⟨Z2174,Z5698,Z2174,Z2174⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6944 u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z555,Z4318,(R Z7637 u88 88),Z555⟩,⟨(R u93 Z1484 93),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R Z6122 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7086,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4642 u103 103),Z7766,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5174 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6356 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,Z7285,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,(R (R (R Z7433 u64 64) u80 80) u88 88),(R u1 Z100 1)⟩,⟨Z1173,(R (R Z4841 u72 72) u103 103),Z1173,Z1173⟩,⟨(R u40 Z1983 40),(R Z5534 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2768,Z6582,Z2768,Z2768⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4123 u14 14) u78 78),Z7520,(R u40 Z357 40)⟩,⟨Z1384,Z4986,Z1384,Z1384⟩,⟨Z2207,(R (R Z5762 u103 103) u107 107),Z2207,Z2207⟩,⟨Z2965,(R Z6979 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z581,Z4380,(R Z7671 u88 88),Z581⟩,⟨Z1500,(R (R Z5113 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R Z6186 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3305,Z7126,Z3305,Z3305⟩⟩,⟨⟨Z926,(R Z4740 u72 72),Z7794,Z926⟩,⟨Z1759,Z5220,Z1759,Z1759⟩,⟨(R u113 Z2551 113),(R Z6404 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3572,(R Z7308 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3878,(R (R Z7452 u64 64) u80 80),(R u68 Z176 68)⟩,⟨Z1215,(R Z4872 u72 72),Z1215,Z1215⟩,⟨(R u40 Z2042 40),Z5587,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2787,Z6664,Z2787,Z2787⟩⟩,⟨⟨Z475,(R (R Z4156 u14 14) u78 78),(R Z7538 u64 64),Z475⟩,⟨Z1412,(R Z5013 u103 103),Z1412,Z1412⟩,⟨Z2251,(R Z6042 u80 80),Z2251,Z2251⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7019,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4450,Z7699,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R (R (R Z5132 u14 14) u78 78) u107 107),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6266,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3331,(R Z7172 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R (R (R Z4759 u14 14) u72 72) u78 78),(R Z7842 u64 64),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R Z1815 u107 107),Z5256,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u49 Z2588 49),(R Z6450 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3632,Z7349,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7396 u64 64),(R u65 Z25 65)⟩,⟨Z1107,(R Z4800 u72 72),Z1107,Z1107⟩,⟨(R u68 Z1860 68),Z5427,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u84 Z2664 84),Z6496,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z283,(R Z3996 u72 72),(R (R Z7485 u64 64) u80 80),Z283⟩,⟨Z1321,(R (R (R Z4915 u14 14) u78 78) u107 107),Z1321,Z1321⟩,⟨(R Z2133 u107 107),Z5658,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u40 Z2850 40),Z6918,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z519,Z4194,Z7598,Z519⟩,⟨Z1451,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1451,Z1451⟩,⟨(R u45 Z2297 45),Z6092,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7072 u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z787,Z4574,Z7739,Z787⟩,⟨(R Z1630 u64 64),(R (R Z5158 u14 14) u78 78),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2506 113),(R Z6326 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,(R Z7236 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3765,(R Z7416 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1147 u88 88),(R Z4821 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,(R Z5483 u103 103),Z1960,Z1960⟩,⟨Z2734,Z6550,Z2734,Z2734⟩⟩,⟨⟨Z323,(R (R Z4052 u14 14) u78 78),(R Z7505 u88 88),Z323⟩,⟨Z1357,Z4961,Z1357,Z1357⟩,⟨Z2178,Z5712,Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z6949,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z562 u107 107),Z4336,(R Z7643 u88 88),(R Z562 u107 107)⟩,⟨(R u93 Z1488 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6136,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3198,Z7092,Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4666,Z7778,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5181 u14 14) u78 78) u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6366,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3528,(R Z7292 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R Z7438 u80 80),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),(R (R Z4851 u72 72) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2003,Z5538,Z2003,Z2003⟩,⟨Z2773,Z6592,Z2773,Z2773⟩⟩,⟨⟨Z367,(R (R Z4134 u14 14) u78 78),Z7525,Z367⟩,⟨Z1395,(R Z4994 u103 103),Z1395,Z1395⟩,⟨Z2212,Z5772,Z2212,Z2212⟩,⟨Z2990,Z6986,Z2990,Z2990⟩⟩,⟨⟨(R u68 Z593 68),Z4402,(R (R Z7677 u64 64) u88 88),(R u68 Z593 68)⟩,⟨(R u29 Z1505 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6210,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7143,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4744 u72 72),Z7820,(R Z957 u20 20)⟩,⟨Z1763,(R Z5227 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z6414,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3585,Z7313,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3882,(R Z7458 u80 80),(R u84 (R u68 Z183 68) 84)⟩,⟨(R Z1223 u20 20),(R (R Z4879 u72 72) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u40 Z2046 40),(R Z5600 u103 103),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z2807 63),Z6676,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z488,(R (R (R Z4160 u14 14) u78 78) u103 103),Z7549,Z488⟩,⟨(R u60 Z1417 60),(R Z5021 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2256 60),Z6050,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7029,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z732,(R Z4482 u103 103),Z7714,Z732⟩,⟨(R u29 Z1565 29),(R (R Z5138 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2448,Z6278,Z2448,Z2448⟩,⟨Z3341,(R Z7199 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R (R (R Z4763 u14 14) u72 72) u78 78),(R Z7847 u64 64),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1820,Z5264,Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R Z6458 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3639,Z7356,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7400 u80 80),(R u65 Z29 65)⟩,⟨Z1114,(R Z4804 u72 72),Z1114,Z1114⟩,⟨Z1894,Z5439,Z1894,Z1894⟩,⟨(R u84 Z2673 84),Z6520,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4003 u72 72),(R Z7489 u88 88),(R Z296 u72 72)⟩,⟨Z1329,Z4922,Z1329,Z1329⟩,⟨Z2151,Z5668,Z2151,Z2151⟩,⟨(R u40 Z2859 40),(R Z6933 u80 80),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z534,(R Z4222 u103 103),(R Z7622 u64 64),Z534⟩,⟨(R u29 Z1468 29),(R (R Z5069 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2305 45),Z6108,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7078 u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z797,Z4606,Z7750,Z797⟩,⟨Z1645,(R (R Z5163 u14 14) u78 78),Z1645,Z1645⟩,⟨(R u113 Z2510 113),(R Z6338 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,Z7251,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R (R Z7423 u80 80) u88 88),(R u65 Z66 65)⟩,⟨Z1155,(R Z4828 u72 72),Z1155,Z1155⟩,⟨Z1970,Z5516,Z1970,Z1970⟩,⟨Z2749,Z6560,Z2749,Z2749⟩⟩,⟨⟨(R Z347 u72 72),(R Z4090 u103 103),(R Z7509 u88 88),(R Z347 u72 72)⟩,⟨Z1363,Z4969,Z1363,Z1363⟩,⟨Z2185,(R Z5728 u103 103),Z2185,Z2185⟩,⟨Z2946,Z6956,Z2946,Z2946⟩⟩,⟨⟨Z566,Z4350,(R Z7653 u88 88),Z566⟩,⟨(R u93 Z1492 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6152,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,(R Z7112 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z906 u20 20),Z4714,Z7784,(R Z906 u20 20)⟩,⟨Z1733,Z5208,Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z6380,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3546,(R Z7298 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3864,(R Z7442 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1199 u88 88),(R Z4855 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2034 40),Z5549,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2779,Z6632,Z2779,Z2779⟩⟩,⟨⟨(R Z374 u4 4),(R (R Z4142 u14 14) u78 78),Z7529,(R Z374 u4 4)⟩,⟨Z1402,Z5000,Z1402,Z1402⟩,⟨Z2242,(R (R Z5826 u103 103) u107 107),Z2242,Z2242⟩,⟨(R Z2994 u124 124),Z6994,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z601,Z4414,(R Z7685 u88 88),Z601⟩,⟨(R u93 Z1528 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),(R Z6236 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3316 u124 124),Z7155,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4749 u72 72),Z7828,(R u84 Z967 84)⟩,⟨Z1774,Z5231,Z1774,Z1774⟩,⟨Z2574,Z6428,Z2574,Z2574⟩,⟨Z3613,(R Z7320 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3886,(R Z7470 u80 80),(R u65 Z221 65)⟩,⟨Z1254,(R (R Z4889 u72 72) u107 107),Z1254,Z1254⟩,⟨(R u40 Z2050 40),(R Z5609 u103 103),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6692,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z500,(R (R (R Z4166 u14 14) u78 78) u107 107),Z7554,Z500⟩,⟨Z1425,(R Z5031 u103 103),Z1425,Z1425⟩,⟨(R u60 Z2262 60),Z6060,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7041 u88 88),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z750,Z4498,Z7721,Z750⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5142 u14 14) u78 78) u107 107),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2467,Z6288,Z2467,Z2467⟩,⟨Z3376,Z7205,Z3376,Z3376⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4770 u72 72),(R Z7852 u64 64),(R u29 Z1044 29)⟩,⟨Z1826,Z5273,Z1826,Z1826⟩,⟨(R u113 Z2612 113),(R Z6470 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3645,Z7368,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7382 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),(R Z4775 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,(R Z5292 u107 107),Z1846,Z1846⟩,⟨(R u113 Z2617 113),(R Z6480 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,(R (R (R Z3980 u14 14) u72 72) u78 78),(R Z7476 u80 80),Z244⟩,⟨(R u93 Z1287 93),(R (R Z4908 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2055 40),(R Z5627 u103 103),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6709 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4172 u14 14) u78 78),(R Z7566 u64 64),(R Z508 u78 78)⟩,⟨Z1440,(R (R Z5058 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2286,Z6074,Z2286,Z2286⟩,⟨(R u60 Z3060 60),Z7061,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4539,(R Z7731 u64 64),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6304 u80 80) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3390,(R Z7226 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7406 u80 80),Z35⟩,⟨Z1139,(R Z4814 u72 72),Z1139,Z1139⟩,⟨(R u40 Z1925 40),Z5459,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2708 113),(R Z6532 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z302,(R (R Z4027 u72 72) u107 107),Z7495,Z302⟩,⟨Z1348,(R Z4929 u103 103),Z1348,Z1348⟩,⟨Z2164,(R Z5682 u103 103),Z2164,Z2164⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6940 u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z544,Z4240,(R Z7633 u88 88),Z544⟩,⟨(R u29 Z1475 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z6116,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7083 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4628 u103 103) u107 107),Z7761,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5170 u14 14) u78 78) u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,(R Z7264 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R (R Z7429 u80 80) u88 88),(R u65 Z71 65)⟩,⟨Z1170,(R Z4836 u72 72),Z1170,Z1170⟩,⟨Z1975,Z5527,Z1975,Z1975⟩,⟨Z2762,Z6576,Z2762,Z2762⟩⟩,⟨⟨(R Z352 u103 103),Z4108,Z7515,(R Z352 u103 103)⟩,⟨Z1380,Z4979,Z1380,Z1380⟩,⟨Z2198,Z5743,Z2198,Z2198⟩,⟨(R u60 Z2959 60),(R Z6976 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z575,Z4370,(R Z7667 u88 88),Z575⟩,⟨(R u93 Z1497 93),(R (R (R Z5109 u14 14) u78 78) u107 107),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z6176 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7121,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4737 u72 72),(R Z7790 u64 64),(R u84 Z922 84)⟩,⟨Z1750,(R Z5216 u107 107),Z1750,Z1750⟩,⟨(R u49 Z2532 49),Z6396,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3563,(R Z7305 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R Z7449 u80 80),(R u65 Z129 65)⟩,⟨Z1209,(R Z4864 u72 72),Z1209,Z1209⟩,⟨(R u40 Z2039 40),(R Z5564 u103 103),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2784,Z6656,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4151 u14 14) u78 78),Z7535,(R u65 Z447 65)⟩,⟨Z1409,Z5007,Z1409,Z1409⟩,⟨(R u60 Z2248 60),Z6030,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2999,Z7007,Z2999,Z2999⟩⟩,⟨⟨(R Z614 u80 80),(R Z4438 u103 103),Z7695,(R Z614 u80 80)⟩,⟨(R Z1552 u78 78),(R (R Z5129 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2395 45),Z6256,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3321,Z7165,Z3321,Z3321⟩⟩,⟨⟨Z980,(R (R (R Z4756 u14 14) u72 72) u78 78),Z7835,Z980⟩,⟨(R (R Z1812 u103 103) u107 107),Z5245,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u49 Z2579 49),Z6440,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3618,(R Z7336 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,Z7393,(R u65 Z22 65)⟩,⟨Z1098,(R Z4780 u72 72),Z1098,Z1098⟩,⟨(R u68 Z1854 68),Z5420,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2651 u20 20),(R Z6488 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z269 u14 14),(R Z3991 u72 72),(R Z7481 u80 80),(R Z269 u14 14)⟩,⟨Z1304,(R (R Z4912 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z5648,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,(R Z6889 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z512,(R (R Z4182 u14 14) u78 78),Z7586,Z512⟩,⟨Z1445,(R (R Z5062 u14 14) u78 78),Z1445,Z1445⟩,⟨(R (R Z2292 u107 107) u124 124),Z6082,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨(R u60 Z3067 60),(R Z7069 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z784,(R Z4558 u103 103),Z7736,Z784⟩,⟨Z1627,(R (R Z5153 u14 14) u78 78),Z1627,Z1627⟩,⟨(R u49 Z2491 49),(R Z6314 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3432,(R Z7231 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R (R Z7410 u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R Z1144 u88 88),(R (R Z4818 u72 72) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,Z5469,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6544,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z320,(R Z4034 u72 72),(R Z7501 u88 88),Z320⟩,⟨Z1354,Z4935,Z1354,Z1354⟩,⟨Z2175,Z5700,Z2175,Z2175⟩,⟨(R u49 Z2895 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z559,Z4322,(R Z7639 u88 88),Z559⟩,⟨(R u93 Z1485 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6130,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3183 u61 61),Z7088,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4644 u103 103),(R Z7768 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5176 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6360,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3503,(R Z7289 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,(R Z7434 u80 80),(R u1 Z101 1)⟩,⟨Z1174,(R Z4844 u72 72),Z1174,Z1174⟩,⟨(R u40 Z1984 40),Z5535,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2770,Z6584,Z2770,Z2770⟩⟩,⟨⟨Z361,(R (R Z4124 u14 14) u78 78),(R Z7521 u64 64),Z361⟩,⟨Z1385,Z4987,Z1385,Z1385⟩,⟨Z2209,(R Z5763 u103 103),Z2209,Z2209⟩,⟨Z2978,(R Z6980 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z584,Z4388,(R (R Z7672 u64 64) u88 88),Z584⟩,⟨(R u29 Z1501 29),(R (R Z5115 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),(R Z6188 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3306,Z7135,Z3306,Z3306⟩⟩,⟨⟨Z927,(R Z4741 u72 72),(R Z7795 u64 64),Z927⟩,⟨Z1760,Z5223,Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z6408,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3574,Z7309,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3879,(R Z7454 u80 80),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1216,(R (R Z4876 u72 72) u103 103),Z1216,Z1216⟩,⟨(R u40 Z2043 40),Z5588,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u63 Z2795 63),Z6668,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z481 u14 14),(R (R (R Z4157 u14 14) u78 78) u103 103),Z7546,(R Z481 u14 14)⟩,⟨Z1413,(R Z5015 u107 107),Z1413,Z1413⟩,⟨(R u60 Z2252 60),(R Z6044 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3009 60),Z7020,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4454,Z7703,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5133 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z6268,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3333,Z7174,Z3333,Z3333⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R (R (R (R Z4760 u14 14) u72 72) u78 78) u103 103),Z7844,(R u84 (R u68 Z1023 68) 84)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5260 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u49 Z2589 49),(R Z6452 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3633,Z7351,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7397 u64 64),(R u65 Z26 65)⟩,⟨Z1108,(R Z4801 u72 72),Z1108,Z1108⟩,⟨(R u68 Z1864 68),Z5432,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z6500,Z2666,Z2666⟩⟩,⟨⟨Z292,(R Z3998 u72 72),(R Z7486 u80 80),Z292⟩,⟨Z1322,(R (R Z4916 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨(R u40 Z2852 40),Z6930,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z522,Z4202,(R Z7604 u64 64),Z522⟩,⟨(R u84 Z1453 84),(R (R Z5066 u14 14) u78 78),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2298 45),Z6096,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7073 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z794,Z4584,(R Z7740 u64 64),Z794⟩,⟨(R Z1631 u64 64),(R (R (R Z5159 u14 14) u78 78) u107 107),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2507 113),(R Z6328 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R (R Z7237 u64 64) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3767,(R Z7419 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1148,(R Z4822 u72 72),Z1148,Z1148⟩,⟨Z1967,Z5489,Z1967,Z1967⟩,⟨Z2742,Z6552,Z2742,Z2742⟩⟩,⟨⟨Z325,Z4062,(R Z7506 u88 88),Z325⟩,⟨Z1358,Z4964,Z1358,Z1358⟩,⟨Z2182,(R Z5717 u103 103),Z2182,Z2182⟩,⟨(R u113 Z2933 113),Z6950,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z563 u107 107),(R Z4338 u103 103),(R Z7645 u88 88),(R Z563 u107 107)⟩,⟨(R u93 Z1489 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6146,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3199,Z7093,Z3199,Z3199⟩⟩,⟨⟨Z883,(R Z4680 u107 107),Z7780,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5183 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6368,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,(R Z7293 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3859,(R Z7439 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1196 u88 88),(R Z4852 u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2031 40),(R Z5543 u103 103),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2774,Z6596,Z2774,Z2774⟩⟩,⟨⟨(R u40 Z368 40),(R (R Z4136 u14 14) u78 78),Z7526,(R u40 Z368 40)⟩,⟨Z1396,Z4995,Z1396,Z1396⟩,⟨Z2213,(R (R Z5790 u103 103) u107 107),Z2213,Z2213⟩,⟨Z2991,Z6987,Z2991,Z2991⟩⟩,⟨⟨Z594,Z4404,(R Z7680 u88 88),Z594⟩,⟨(R u29 Z1507 29),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6212,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7144 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4745 u72 72) u107 107),Z7821,(R Z958 u20 20)⟩,⟨Z1765,Z5228,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6416,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3589,Z7314,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3883,(R Z7459 u80 80),(R u84 (R u68 Z187 68) 84)⟩,⟨(R Z1224 u20 20),(R (R Z4881 u72 72) u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2047 40),Z5601,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2810,Z6680,Z2810,Z2810⟩⟩,⟨⟨Z489,(R (R Z4162 u14 14) u78 78),Z7550,Z489⟩,⟨Z1419,Z5025,Z1419,Z1419⟩,⟨(R u60 Z2258 60),Z6052,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7030 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z746,(R Z4490 u107 107),Z7715,Z746⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5139 u14 14) u78 78),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u40 Z2450 40),Z6280,(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3372,(R Z7200 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R (R (R Z4764 u14 14) u72 72) u78 78),(R Z7848 u64 64),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1821,Z5266,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z6460 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3641,Z7360,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3729,(R Z7401 u80 80),(R u65 Z30 65)⟩,⟨Z1116,(R (R Z4805 u72 72) u103 103),Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z5441,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2675 u124 124),Z6524,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4008 u72 72),Z7490,(R (R Z297 u72 72) u78 78)⟩,⟨Z1330,Z4923,Z1330,Z1330⟩,⟨Z2154,Z5670,Z2154,Z2154⟩,⟨Z2867,(R (R Z6934 u80 80) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z536,(R Z4223 u103 103),Z7625,Z536⟩,⟨(R u29 Z1469 29),(R (R Z5071 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6110 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7079 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z798 u14 14),Z4608,Z7752,(R Z798 u14 14)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5165 u14 14) u78 78) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R Z6340 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,Z7254,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R (R Z7424 u80 80) u88 88),(R u65 Z67 65)⟩,⟨Z1158,(R Z4829 u72 72),Z1158,Z1158⟩,⟨(R Z1971 u104 104),Z5521,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2750,Z6561,Z2750,Z2750⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4094,(R Z7510 u88 88),(R (R Z348 u72 72) u103 103)⟩,⟨Z1368,(R Z4971 u103 103),Z1368,Z1368⟩,⟨Z2186,(R Z5732 u107 107),Z2186,Z2186⟩,⟨Z2953,(R Z6971 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z568,Z4354,(R Z7654 u88 88),Z568⟩,⟨(R u93 Z1493 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6154,Z2329,Z2329⟩,⟨Z3209,(R Z7114 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z907 u20 20),Z4716,Z7785,(R Z907 u20 20)⟩,⟨Z1735,Z5211,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6382,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,(R Z7300 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R (R Z7443 u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1200,(R Z4857 u72 72),Z1200,Z1200⟩,⟨(R u40 Z2035 40),(R Z5559 u103 103),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2780,Z6640,Z2780,Z2780⟩⟩,⟨⟨Z406,(R (R Z4144 u14 14) u78 78),(R Z7530 u64 64),Z406⟩,⟨Z1404,Z5002,Z1404,Z1404⟩,⟨Z2243,(R Z5828 u103 103),Z2243,Z2243⟩,⟨(R Z2995 u124 124),Z6999,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u68 Z605 68),Z4422,(R (R Z7686 u64 64) u88 88),(R u68 Z605 68)⟩,⟨(R u93 Z1530 93),(R (R Z5123 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6242,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3317,Z7156,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z969 84),(R (R (R Z4751 u14 14) u72 72) u78 78),(R Z7829 u64 64),(R u84 Z969 84)⟩,⟨Z1783,Z5233,Z1783,Z1783⟩,⟨Z2575,Z6430,Z2575,Z2575⟩,⟨Z3614,(R Z7331 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3974 u72 72),(R Z7471 u80 80),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R Z4896 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2051 40),Z5610,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R Z2835 u127 127),Z6696,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z501,(R (R (R Z4167 u14 14) u78 78) u107 107),Z7555,Z501⟩,⟨(R u60 Z1426 60),(R Z5032 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2264,Z6062,Z2264,Z2264⟩,⟨(R (R Z3051 u107 107) u127 127),(R Z7052 u64 64),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨Z768,Z4499,(R Z7722 u64 64),Z768⟩,⟨(R u93 Z1580 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2473,(R Z6292 u64 64),Z2473,Z2473⟩,⟨Z3382,Z7206,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4771 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1829 40),Z5281,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2613 113),(R Z6472 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3647,(R Z7369 u64 64),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z7386,(R u65 Z19 65)⟩,⟨Z1091,(R (R Z4776 u72 72) u103 103),Z1091,Z1091⟩,⟨(R u68 Z1848 68),Z5296,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2626,(R Z6482 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z247,(R Z3983 u72 72),(R Z7477 u80 80),Z247⟩,⟨(R u93 Z1292 93),(R (R Z4909 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2056 40),Z5633,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2840,(R Z6712 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z509,(R (R Z4174 u14 14) u78 78),(R Z7567 u88 88),Z509⟩,⟨(R u84 Z1441 84),(R (R Z5059 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2289 u107 107) u124 124),Z6076,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R u60 Z3061 60),Z7066,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z776,Z4554,(R Z7732 u64 64),Z776⟩,⟨(R u93 Z1593 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6308 u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3395,(R Z7227 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7407 u80 80),(R u1 Z40 1)⟩,⟨Z1140,(R Z4815 u72 72),Z1140,Z1140⟩,⟨(R u40 Z1936 40),Z5460,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2713 113),Z6534,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,(R (R Z4028 u72 72) u107 107),Z7497,Z308⟩,⟨Z1349,Z4930,Z1349,Z1349⟩,⟨Z2165,(R Z5693 u107 107),Z2165,Z2165⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6941 u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z546,Z4246,(R Z7634 u88 88),Z546⟩,⟨(R u29 Z1477 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6118,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7084,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4634 u103 103),(R Z7762 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5172 u14 14) u78 78) u107 107),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6352,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,Z7281,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3821,(R (R Z7430 u80 80) u88 88),Z88⟩,⟨Z1171,(R Z4838 u72 72),Z1171,Z1171⟩,⟨(R Z1976 u104 104),Z5532,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2763,Z6578,Z2763,Z2763⟩⟩,⟨⟨Z355,Z4114,Z7516,Z355⟩,⟨Z1382,Z4980,Z1382,Z1382⟩,⟨Z2199,(R Z5753 u103 103),Z2199,Z2199⟩,⟨(R u60 Z2962 60),(R Z6977 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z577,Z4374,(R Z7668 u88 88),Z577⟩,⟨(R u93 Z1498 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z6180,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7122,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4738 u72 72),Z7791,(R u84 Z923 84)⟩,⟨Z1755,Z5217,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z6400 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3564,(R (R Z7306 u64 64) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R Z7450 u80 80),(R u65 Z130 65)⟩,⟨Z1210,(R (R Z4868 u72 72) u103 103),Z1210,Z1210⟩,⟨(R u40 Z2040 40),Z5568,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2785,Z6660,Z2785,Z2785⟩⟩,⟨⟨Z455,(R (R Z4152 u14 14) u78 78),Z7536,Z455⟩,⟨Z1410,Z5008,Z1410,Z1410⟩,⟨Z2249,Z6034,Z2249,Z2249⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7016,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4442,(R Z7696 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1553,Z1553⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6258,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3323,Z7168,Z3323,Z3323⟩⟩,⟨⟨Z988,(R (R (R Z4757 u14 14) u72 72) u78 78),Z7840,Z988⟩,⟨(R (R Z1813 u103 103) u107 107),Z5248,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u49 Z2586 49),Z6444,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3619,(R Z7341 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7394 u64 64),(R u65 Z23 65)⟩,⟨Z1099,(R Z4782 u72 72),Z1099,Z1099⟩,⟨Z1858,Z5421,Z1858,Z1858⟩,⟨Z2660,(R (R Z6490 u64 64) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z270,(R Z3994 u72 72),(R (R Z7482 u64 64) u80 80),Z270⟩,⟨Z1307,(R (R (R Z4913 u14 14) u78 78) u103 103),Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z5653,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u40 Z2846 40),(R Z6900 u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z513,(R (R Z4183 u14 14) u78 78),(R Z7587 u64 64),Z513⟩,⟨(R u84 Z1447 84),(R (R Z5063 u14 14) u78 78),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R Z2293 u107 107) u124 124),Z6084,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R u60 Z3068 60),(R (R Z7070 u80 80) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z785,(R Z4560 u103 103),Z7737,Z785⟩,⟨(R Z1628 u64 64),(R (R Z5155 u14 14) u78 78),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2495 49),(R Z6316 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,(R Z7232 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R (R Z7411 u80 80) u88 88),(R u1 Z44 1)⟩,⟨(R Z1145 u88 88),(R Z4819 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,Z5476,Z1956,Z1956⟩,⟨(R u113 Z2726 113),Z6546,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z321,(R Z4036 u72 72),(R Z7502 u88 88),Z321⟩,⟨Z1355,Z4955,Z1355,Z1355⟩,⟨Z2176,(R Z5709 u103 103),Z2176,Z2176⟩,⟨(R u113 Z2921 113),(R Z6947 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z560 u107 107),Z4330,(R Z7641 u88 88),(R Z560 u107 107)⟩,⟨(R u93 Z1486 93),(R (R (R Z5096 u14 14) u78 78) u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6132,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3195,Z7089,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4651 u107 107),Z7776,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5178 u14 14) u78 78) u107 107),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6362,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,Z7290,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R Z7435 u80 80),(R u1 Z102 1)⟩,⟨Z1186,(R Z4849 u72 72),Z1186,Z1186⟩,⟨(R u40 Z1987 40),(R Z5536 u107 107),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2771,Z6586,Z2771,Z2771⟩⟩,⟨⟨(R u40 Z362 40),(R (R Z4130 u14 14) u78 78),Z7522,(R u40 Z362 40)⟩,⟨Z1393,Z4991,Z1393,Z1393⟩,⟨Z2210,(R Z5764 u103 103),Z2210,Z2210⟩,⟨Z2979,(R (R Z6981 u64 64) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z588,(R Z4390 u103 103),(R Z7675 u88 88),Z588⟩,⟨(R u29 Z1502 29),(R (R Z5116 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6192,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3310,Z7138,Z3310,Z3310⟩⟩,⟨⟨Z934,(R Z4742 u72 72),(R Z7796 u64 64),Z934⟩,⟨Z1761,Z5224,Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z6410,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3575,Z7310,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3880,(R Z7455 u80 80),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1217,(R (R (R Z4877 u72 72) u103 103) u107 107),Z1217,Z1217⟩,⟨(R u40 Z2044 40),Z5593,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u63 Z2796 63),(R Z6672 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z483,(R (R (R Z4158 u14 14) u78 78) u103 103),Z7547,Z483⟩,⟨Z1414,Z5016,Z1414,Z1414⟩,⟨(R u60 Z2254 60),Z6046,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u63 Z3016 63),Z7025,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z724,Z4455,(R Z7704 u64 64),Z724⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5134 u14 14) u78 78),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2435,Z6272,Z2435,Z2435⟩,⟨Z3335,(R Z7188 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R (R Z4761 u14 14) u72 72) u78 78),(R Z7845 u64 64),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1818,Z5261,Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z6454 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3635,(R Z7352 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R Z7398 u80 80),(R u65 Z27 65)⟩,⟨Z1109,(R Z4802 u72 72),Z1109,Z1109⟩,⟨(R Z1865 u104 104),Z5434,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2667 84),Z6508,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z3999 u72 72),(R (R Z7487 u64 64) u80 80),(R (R Z294 u72 72) u78 78)⟩,⟨Z1323,(R (R Z4917 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2145,(R Z5664 u103 103),Z2145,Z2145⟩,⟨Z2853,(R Z6931 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z531,Z4206,Z7616,Z531⟩,⟨(R u84 Z1456 84),(R (R (R Z5067 u14 14) u78 78) u107 107),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2301 45),(R Z6100 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7075 u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z795,(R Z4592 u103 103),Z7748,Z795⟩,⟨(R Z1632 u64 64),(R (R Z5160 u14 14) u78 78),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2508 113),(R Z6332 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R Z7247 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3769,(R Z7421 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1151,(R Z4824 u72 72),Z1151,Z1151⟩,⟨Z1968,(R Z5494 u107 107),Z1968,Z1968⟩,⟨Z2743,Z6554,Z2743,Z2743⟩⟩,⟨⟨Z340,Z4070,(R Z7507 u88 88),Z340⟩,⟨Z1359,Z4967,Z1359,Z1359⟩,⟨Z2183,Z5720,Z2183,Z2183⟩,⟨(R u113 Z2934 113),Z6952,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z564 u107 107),Z4342,(R Z7646 u88 88),(R Z564 u107 107)⟩,⟨(R u93 Z1490 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6148,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3205,(R Z7095 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R Z904 u20 20),(R Z4686 u107 107),(R Z7781 u64 64),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5185 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6376,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3540,(R (R Z7295 u80 80) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3860,(R Z7440 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1197 u88 88),(R (R Z4853 u72 72) u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2032 40),Z5546,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2775,(R Z6600 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u40 Z369 40),(R (R Z4138 u14 14) u78 78),Z7527,(R u40 Z369 40)⟩,⟨Z1400,(R Z4996 u107 107),Z1400,Z1400⟩,⟨Z2214,(R Z5792 u103 103),Z2214,Z2214⟩,⟨Z2992,Z6990,Z2992,Z2992⟩⟩,⟨⟨(R u68 Z599 68),Z4406,(R Z7682 u88 88),(R u68 Z599 68)⟩,⟨(R u29 Z1509 29),(R (R Z5120 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z6224,Z2382,Z2382⟩,⟨(R Z3314 u127 127),Z7152,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4746 u72 72),(R Z7822 u64 64),(R Z959 u20 20)⟩,⟨Z1770,(R Z5229 u107 107),Z1770,Z1770⟩,⟨(R u113 Z2557 113),Z6424,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3591,Z7317,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3884,(R (R Z7460 u64 64) u80 80),(R (R u68 Z189 68) u72 72)⟩,⟨(R Z1226 u20 20),(R (R Z4883 u72 72) u107 107),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2048 40),Z5603,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2817,Z6681,Z2817,Z2817⟩⟩,⟨⟨Z495,(R (R Z4163 u14 14) u78 78),Z7552,Z495⟩,⟨(R u60 Z1420 60),(R Z5029 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2259 60),(R Z6054 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z7036 u64 64),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z747,(R Z4492 u107 107),Z7716,Z747⟩,⟨(R u29 Z1567 29),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u40 Z2453 40),Z6284,(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3373,(R (R Z7201 u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z4766 u14 14) u72 72) u78 78),Z7849,(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 Z1823 40),(R Z5269 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2604 113),(R Z6466 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3642,(R Z7361 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7402 u80 80),(R u65 Z31 65)⟩,⟨Z1117,(R Z4808 u72 72),Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z5444,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z6525,Z2681,Z2681⟩⟩,⟨⟨(R Z298 u78 78),(R Z4014 u72 72),Z7491,(R Z298 u78 78)⟩,⟨Z1335,Z4925,Z1335,Z1335⟩,⟨Z2156,Z5675,Z2156,Z2156⟩,⟨Z2868,(R Z6935 u80 80),Z2868,Z2868⟩⟩,⟨⟨Z539,Z4234,Z7630,Z539⟩,⟨(R u29 Z1470 29),(R (R Z5088 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z6112 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7080 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z799 u14 14),Z4614,(R Z7753 u64 64),(R Z799 u14 14)⟩,⟨(R Z1654 u88 88),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),(R Z6344 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,(R Z7256 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R (R Z7425 u80 80) u88 88),(R u65 Z68 65)⟩,⟨Z1161,(R (R Z4830 u72 72) u103 103),Z1161,Z1161⟩,⟨(R Z1972 u104 104),Z5522,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2751,Z6564,Z2751,Z2751⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4096,(R (R Z7511 u64 64) u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨Z1369,Z4972,Z1369,Z1369⟩,⟨Z2187,Z5733,Z2187,Z2187⟩,⟨Z2956,(R Z6972 u88 88),Z2956,Z2956⟩⟩,⟨⟨Z569,Z4356,(R Z7655 u88 88),Z569⟩,⟨(R u93 Z1494 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6156,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7115 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z908,(R (R (R Z4733 u14 14) u72 72) u78 78),(R Z7786 u64 64),Z908⟩,⟨Z1736,Z5212,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6384,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3548,(R Z7301 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7444 u80 80),(R u65 Z126 65)⟩,⟨Z1203,(R (R Z4860 u72 72) u103 103),Z1203,Z1203⟩,⟨(R u40 Z2036 40),(R (R Z5560 u103 103) u107 107),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2781,Z6648,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4146 u14 14) u78 78),Z7532,(R u1 Z408 1)⟩,⟨Z1406,Z5003,Z1406,Z1406⟩,⟨(R u60 Z2245 60),(R Z5830 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2996 u124 124),Z7002,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u68 Z606 68),Z4426,(R (R Z7687 u64 64) u88 88),(R u68 Z606 68)⟩,⟨(R u93 Z1531 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z6244,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,(R Z7157 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z970 84),(R (R (R Z4753 u14 14) u72 72) u78 78),Z7830,(R u84 Z970 84)⟩,⟨Z1788,(R Z5239 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2576 49),Z6432,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3615,(R Z7332 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3976 u72 72),(R Z7472 u80 80),(R u65 Z227 65)⟩,⟨Z1278,(R (R Z4904 u14 14) u78 78),Z1278,Z1278⟩,⟨(R u40 Z2052 40),Z5615,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R Z2836 u103 103),(R Z6700 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z505,(R (R (R Z4168 u14 14) u78 78) u107 107),(R Z7556 u64 64),Z505⟩,⟨(R u60 Z1429 60),(R Z5034 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2279,Z6064,Z2279,Z2279⟩,⟨(R u60 Z3054 60),Z7054,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4506,Z7724,(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u104 104),(R Z6296 u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3384,Z7208,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4772 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1830 40),Z5283,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2614 113),(R Z6474 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3649,Z7377,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34838 ok34838)
