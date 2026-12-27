import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s38279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 9529917454) (lf 57349)) (node (lf 122608365592727) (lf 12080144436) (lf 114355115524152) (lf 122608365592727)) (node (lf 4362592287) (lf 7379517371482252951582) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 792718756500865044) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13355901063) (lf 3391821) (lf 134150485868566) (lf 13355901063)) (node (lf 3154485291) (lf 117653516156995) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 116559775957036) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 1130500274499485732) (lf 7986798663) (lf 7986798663))) (node (node (lf 5436219401) (lf 3383707) (lf 135251742343216) (lf 5436219401)) (node (lf 8781442908838841073806) (lf 783709903146827800) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223433) (lf 1144013269854945332) (lf 6510223433) (lf 6510223433)) (node (lf 7315529777) (lf 1130534361507938372) (lf 7315529777) (lf 7315529777))) (node (node (lf 118207768879251) (lf 774706001822973982) (lf 891802890870915108) (lf 118207768879251)) (node (lf 65424633159703) (lf 9371729701549977747484) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 1008923970718318668) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089211) (lf 891787497708126216) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335431) (lf 3326245) (lf 747675607227482126) (lf 1335431)) (node (lf 29140078338053) (lf 100066497495094) (lf 1153035866970128452) (lf 29140078338053)) (node (lf 17114325167) (lf 954849988058906654) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 1130494776001740822) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3473755) (lf 792716001547780118) (lf 1138699)) (node (lf 59926672416781) (lf 17046683715) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 819750794793762862) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 1130511269750145062) (lf 15638257865) (lf 15638257865))) (node (node (lf 29138736029715) (lf 810737553325326360) (lf 129755526299716) (lf 29138736029715)) (node (lf 106114751783085) (lf 9371765728147973521432) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 8265042165009354391606) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 1071971070926241872) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900690) (lf 13087522846) (lf 1062939679261392932) (lf 7896026205551489900690)) (node (lf 1405154423445291032) (lf 7822284264148849655836) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778315) (lf 16845438984) (lf 778315) (lf 778315)) (node (lf 141304358887647) (lf 1107960283043397640) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 96766955749396) (lf 2483200005)) (node (lf 1368103) (lf 105558217089088) (lf 8707908152260916215888) (lf 1368103)) (node (lf 140750441906352) (lf 7822203208151649861676) (lf 140750441906352) (lf 140750441906352)) (node (lf 1990819) (lf 16845684774) (lf 1990819) (lf 1990819))) (node (node (lf 5167751181) (lf 3178857) (lf 11006312484) (lf 5167751181)) (node (lf 130304812884133) (lf 6346382606463792283672) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 1008901980485681198) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930564993069) (lf 1130517867491098672) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117110136283283) (lf 963853888912908312) (lf 130855843250256) (lf 117110136283283)) (node (lf 31339638579237) (lf 123155503644696) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 7822320312737077985344) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975162423) (lf 1130537662727225452) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10330573011789929414664) (lf 94563100811308) (lf 8560226090190170095654) (lf 10330573011789929414664)) (node (lf 1564851) (lf 7896161312436369653788) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 1130494775330652172) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 96766418878476) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 936830091722686484) (lf 2617319431)) (node (lf 11208532105) (lf 109964249628744) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115943859833552900) (lf 7822239236948668891180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 15570526312) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 3162487) (lf 11140792358) (lf 96217938911367)) (node (lf 34637770711055) (lf 86871619387416) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 8264961099116549947444) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 138004547862584) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957885309060) (lf 900827138327379996) (lf 135255768875116) (lf 7822230220957885309060)) (node (lf 134702859460757) (lf 9371657643955939688476) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151174) (lf 9371909865326282195008) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 96766150443016) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 11678277678) (lf 8781695110963702595632) (lf 1286173)) (node (lf 4094074925) (lf 6715398556030482104350) (lf 4094074925) (lf 4094074925)) (node (lf 123160135106716) (lf 85221681070094) (lf 123160135106716) (lf 123160135106716)) (node (lf 3244301) (lf 936825694213242892) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286727) (lf 3522845) (lf 9530179598) (lf 286727)) (node (lf 999903581552459918) (lf 963869282075697204) (lf 135247849783352) (lf 999903581552459918)) (node (lf 8523341879) (lf 8264961087021922041886) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323098192) (lf 1130512368053829652) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 4899020807) (lf 3539277) (lf 738672806019235862) (lf 4899020807)) (node (lf 11745468587) (lf 139648916504652) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 891802896575283236) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023082331226120) (lf 3506559) (lf 13959299128) (lf 1225023082331226120)) (node (lf 1450033) (lf 9371729699350954491928) (lf 1450033) (lf 1450033)) (node (lf 15034097864) (lf 139650057355316) (lf 15034097864) (lf 15034097864)) (node (lf 1657385142991847472) (lf 1130517868967493702) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 100615582834823) (lf 878300893987373086) (lf 1098968476816965668) (lf 100615582834823)) (node (lf 135801968418967) (lf 98966515908636) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332377) (lf 139652204838996) (lf 53332287332377) (lf 53332287332377)) (node (lf 208914994790460) (lf 7674728314962298044424) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1597579) (lf 3309863) (lf 1153029266276384782) (lf 1597579)) (node (lf 10773348923200854310916) (lf 954863187500105782) (lf 140750642413636) (lf 10773348923200854310916)) (node (lf 11806208975238779568176) (lf 116558836432926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 1130511268676403222) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3375457) (lf 891795194289520662) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 1008922875703066708) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259970569) (lf 8264961095818015064110) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908937) (lf 137999850078246) (lf 1908937) (lf 1908937))) (node (node (lf 29139004497941) (lf 864780748853870616) (lf 17181474884) (lf 29139004497941)) (node (lf 1466419) (lf 7822284261949826400280) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 963870381587398710) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 127553751547992) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 963857187447791646) (lf 9076861023945032040484) (lf 1253401)) (node (lf 499755) (lf 109961632350236) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 137997836550152) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106302) (lf 5534662810227242549260) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 114359142055956) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 954868685058244672) (lf 1153051260938453072) (lf 10847144912193109418018)) (node (lf 680003) (lf 6715425585324827770924) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 2056248) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3342697) (lf 11006574628) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 7084252369413516525592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249747652) (lf 123156980039726) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315497005) (lf 1062946276330831899) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190661) (lf 1144003925751349272) (lf 15570108504) (lf 99516071190661)) (node (lf 64324987412517) (lf 9371954879332323426328) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 954868679756578880) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086116386390070) (lf 1130538762775740532) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 84122707067016) (lf 954857689941966892) (lf 1062946276330897456) (lf 84122707067016)) (node (lf 1466539) (lf 9371909845535072895004) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 1130533258238197772) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 114358605185036) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 1153052356423565332) (lf 4764852231)) (node (lf 15637733513) (lf 954873085252239432) (lf 15637733513) (lf 15637733513)) (node (lf 1026937276696404162) (lf 105564659515436) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 16846258284) (lf 16443547845) (lf 16443547845))) (node (node (lf 95668115988618) (lf 3342711) (lf 134151559610406) (lf 95668115988618)) (node (lf 91277957880799342247591950) (lf 9371657641756916432920) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344237589254090412032012) (lf 7822284277342989189172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877742) (lf 135250333057080) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836387863) (lf 10940022812) (lf 17181818990) (lf 47830836387863)) (node (lf 1098981675319574676) (lf 774704902915325980) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 118211661586583) (lf 1144024264971223112) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 114358336749576) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 846763051944411276) (lf 1008901980485435427) (lf 1153051258790969392) (lf 846763051944411276)) (node (lf 499757) (lf 7822203200455068467230) (lf 499757) (lf 499757)) (node (lf 6510338079) (lf 137998239465486) (lf 6510338079) (lf 6510338079)) (node (lf 3490065) (lf 1062926485121859596) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 134149948997646) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1008913530995081268) (lf 891820484265033796) (lf 319523)) (node (lf 12953575607) (lf 105563719991326) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 1130533258775068692) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10268778631) (lf 3408215) (lf 8560027923010472411158) (lf 10268778631)) (node (lf 15772016811) (lf 14227767363) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 9371954890327439704108) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1071946881670430756) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 734172511369134104) (lf 15972810808) (lf 10134659219)) (node (lf 4362477615) (lf 98966247473176) (lf 4362477615) (lf 4362477615)) (node (lf 15034097864) (lf 7379562420672666271798) (lf 15034097864) (lf 15034097864)) (node (lf 13651122103080490516530) (lf 1130533262130511942) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118208171532435) (lf 864777994370547742) (lf 9002893903664964468772) (lf 118208171532435)) (node (lf 1107989974220161174) (lf 7084369465202851627036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691792317210438565912) (lf 8265105231896812109908) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2089087) (lf 7674737322161552801800) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3375405) (lf 1071934784022446094) (lf 1089541)) (node (lf 11611185285) (lf 1008906383028650038) (lf 1153035867104346182) (lf 11611185285)) (node (lf 1441187618913452080) (lf 8265096195010743402526) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876131) (lf 1130531059885998102) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 882787996242837526) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 1144030866671910996) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745161) (lf 7822284274044454305838) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 1130537658029604902) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 89620398833688) (lf 129755660517446) (lf 46732801187861)) (node (lf 92487031301390908245950482) (lf 7822320290746845429784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 117659958689846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 138005084799064) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759301641) (lf 1144001175226966046) (lf 1153018272770555942) (lf 31337759301641)) (node (lf 516123) (lf 954848888547278876) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 1130531058946473992) (lf 1810587) (lf 1810587)) (node (lf 17249067233) (lf 639588118806249484) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 130851816718356) (lf 11074117765)) (node (lf 11745419399) (lf 1008911876090232867) (lf 140753863868504) (lf 11745419399)) (node (lf 1728707) (lf 98967589650476) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 13288128539) (lf 7315693637) (lf 7315693637))) (node (node (lf 94568470126730) (lf 3408241) (lf 134151425392676) (lf 94568470126730)) (node (lf 8707709976289488437388) (lf 8264843990133075312664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249747592) (lf 8265105211006091182126) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307833233580) (lf 1130537658700693552) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117108525670533) (lf 711654507528044572) (lf 16509747288) (lf 117108525670533)) (node (lf 64325255864357) (lf 6715326497336932417564) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 116561118134336) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783987) (lf 81372987424776) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268868744) (lf 1008913530458210348) (lf 936845485422542896) (lf 10268868744)) (node (lf 2056363) (lf 7084324430306089467934) (lf 2056363) (lf 2056363)) (node (lf 761941) (lf 1130484879860072462) (lf 761941) (lf 761941)) (node (lf 3482023) (lf 130851279847436) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 10066788374) (lf 9597689991)) (node (lf 15637815433) (lf 1144024267454660680) (lf 15637815433) (lf 15637815433)) (node (lf 1026937276495052932) (lf 9371810775139363586092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 16510050422) (lf 1892455) (lf 1892455))) (node (node (lf 3288457229) (lf 3375485) (lf 107763951239216) (lf 3288457229)) (node (lf 97318524477583) (lf 774702703892070424) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114897932) (lf 7822320306140008218676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976937) (lf 891820488761327684) (lf 7449976937) (lf 7449976937))) (node (node (lf 47830836371463) (lf 954848888547205148) (lf 7305658340891777351716) (lf 47830836371463)) (node (lf 1499191) (lf 9371720694350722990108) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 9371954905720602493000) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001705) (lf 130851011411976) (lf 17249001705) (lf 17249001705))) (node (node (lf 8117414155484147122316) (lf 1144021519413788718) (lf 891820483057057848) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 6715425577628246376478) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 698140415546802196) (lf 15101321431) (lf 15101321431)) (node (lf 3277077) (lf 81373390077966) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 738668407972724750) (lf 1335429)) (node (lf 1368227) (lf 864791194952532022) (lf 8707800059272789360708) (lf 1368227)) (node (lf 12819292335) (lf 9371810767442782191646) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 10403102742) (lf 843877) (lf 843877))) (node (node (lf 110511187370117) (lf 3211609) (lf 6494001593950499291158) (lf 110511187370117)) (node (lf 24741897609229) (lf 15033720928) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745223) (lf 7896017207143898185774) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 140754334023716) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 878288798956634136) (lf 108864805060676) (lf 14161207443)) (node (lf 4362477613) (lf 7379517368183718068248) (lf 4362477613) (lf 4362477613)) (node (lf 5839151123) (lf 7896071254737473241142) (lf 5839151123) (lf 5839151123)) (node (lf 16577880275) (lf 140754334302278) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 86866519416862) (lf 8560181053094384680996) (lf 118209782210711)) (node (lf 35737953558581) (lf 9371765730346996776988) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 1130481580922486792) (lf 778333) (lf 778333)) (node (lf 14093884494345342271550) (lf 936823495189987336) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630585349) (lf 3408175) (lf 82473304375316) (lf 4630585349)) (node (lf 99517413499013) (lf 1144021519950659638) (lf 1044949469739286608) (lf 99517413499013)) (node (lf 1153027620231151792) (lf 9371954882630858309662) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 1130538756467507222) (lf 1892515) (lf 1892515))) (node (node (lf 1946263557) (lf 3228003) (lf 1153035863883120662) (lf 1946263557)) (node (lf 130304007577765) (lf 1144031966183538774) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 109962840309806) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 1130511270421233712) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 13087473688) (lf 17181491270) (lf 99516071190675)) (node (lf 12282388627) (lf 1008889885857775640) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 8265105215404137693238) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 1130534363923857512) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 819749701120606252) (lf 7674728331454972461094) (lf 48929945329673)) (node (lf 1548467) (lf 116558702215196) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1130538755527983112) (lf 1826971) (lf 1826971)) (node (lf 141304291655872) (lf 82472767504396) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 738671706507608084) (lf 13221798021)) (node (lf 100617059360903) (lf 1144019869408149568) (lf 1153052362329145452) (lf 100617059360903)) (node (lf 97926681115943860034904130) (lf 9371756731943835041836) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 16846028880) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154239499) (lf 3178869) (lf 11140530214) (lf 3154239499)) (node (lf 61026184060967) (lf 6641539518842936737816) (lf 61026184060967) (lf 61026184060967)) (node (lf 128656485138570) (lf 7379517383576880857140) (lf 128656485138570) (lf 128656485138570)) (node (lf 1957999) (lf 114359611818040) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 810737553593761820) (lf 135255500439656) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 86871887822876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 7896161332227578953792) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 675614716802023432) (lf 17114783959) (lf 17114783959))) (node (node (lf 1286299) (lf 864786796906020910) (lf 9076734929752535203888) (lf 1286299)) (node (lf 4362575925) (lf 7895981169550786134046) (lf 4362575925) (lf 4362575925)) (node (lf 761885) (lf 16845488142) (lf 761885) (lf 761885)) (node (lf 3211529) (lf 7305649320498383061004) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3375433) (lf 10067050518) (lf 10134610055)) (node (lf 127554490237064) (lf 1597516) (lf 127554490237064) (lf 127554490237064)) (node (lf 98531217821732469624815622) (lf 954857684640301100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 2097403) (lf 7047274535) (lf 7047274535))) (node (node (lf 5436219407) (lf 3473789) (lf 127555160834096) (lf 5436219407)) (node (lf 131403384971407) (lf 9371720692151699734552) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 12080218164) (lf 5436448841) (lf 5436448841)) (node (lf 7449944113) (lf 138001863344196) (lf 7449944113) (lf 7449944113))) (node (node (lf 84023517546404981246148614) (lf 1008913529384468508) (lf 1153012775078117412) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 95667980976156) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 17046683724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17181884660) (lf 1153011673687425032) (lf 17181884660) (lf 17181884660))) (node (node (lf 10551960982613777399822) (lf 900818886352986164) (lf 936857579513495608) (lf 10551960982613777399822)) (node (lf 864795044384964764) (lf 7896017198347805163550) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14967038111) (lf 1130493676355878932) (lf 14967038111) (lf 14967038111)) (node (lf 3326231) (lf 1153003977508569102) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 107761669537806) (lf 155653)) (node (lf 855771350710796430) (lf 954862087988478004) (lf 1044949469739221048) (lf 855771350710796430)) (node (lf 8523358271) (lf 819741998700740638) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 1130500273425743892) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13356032135) (lf 3440973) (lf 135249997512726) (lf 13356032135)) (node (lf 3020251147) (lf 117660831105100) (lf 3020251147) (lf 3020251147)) (node (lf 1035937878814244998) (lf 117659287601196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 90170355810340) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225005487863463944) (lf 3408255) (lf 17181311024) (lf 1225005487863463944)) (node (lf 8781505959783715651726) (lf 95667712540696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223433) (lf 116560312827956) (lf 6510223433) (lf 6510223433)) (node (lf 7047094321) (lf 1130537660042870852) (lf 7047094321) (lf 7047094321))) (node (node (lf 87421443301511) (lf 783715955963707422) (lf 90165859516452) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 6715425576528734748700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348761) (lf 1144031961552699468) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056435) (lf 1107960283043135496) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597575) (lf 3162407) (lf 792711603501269006) (lf 1597575)) (node (lf 55528894341157) (lf 100060658950198) (lf 1044942872669519940) (lf 55528894341157)) (node (lf 17114325151) (lf 963857187447865374) (lf 17114325151) (lf 17114325151)) (node (lf 843843) (lf 1130500273559961622) (lf 843843) (lf 843843))) (node (node (lf 1006739467) (lf 3490139) (lf 7674638250666331865110) (lf 1006739467)) (node (lf 59926403915789) (lf 17047249022) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 100067235512366) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908967) (lf 891803996086911014) (lf 1908967) (lf 1908967))) (node (node (lf 29139004465171) (lf 810731500307120152) (lf 130855037943876) (lf 29139004465171)) (node (lf 12953460911) (lf 7379562404179991855128) (lf 12953460911) (lf 12953460911)) (node (lf 8929188018558074372242) (lf 9371846809433940754486) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679253) (lf 1130534362313244752) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026202252887867526) (lf 954852741804097566) (lf 1107975676206186532) (lf 7896026202252887867526)) (node (lf 1405158271937331224) (lf 7896071240443822080028) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778267) (lf 1130493675550572552) (lf 778267) (lf 778267)) (node (lf 141304358887615) (lf 140746615881736) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 9932570644) (lf 4630683653)) (node (lf 30239724199943) (lf 12886237248) (lf 8781695128555888640080) (lf 30239724199943)) (node (lf 565315) (lf 7895990184446622285868) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 11811553307) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217805837) (lf 3211625) (lf 107763145932836) (lf 42334217805837)) (node (lf 130303739076749) (lf 6420169582758764707864) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 1144009971320061998) (lf 114912455598217) (lf 114912455598217)) (node (lf 893029) (lf 96767425839152) (lf 893029) (lf 893029))) (node (node (lf 86321931657349) (lf 1008889885857439768) (lf 134154378182736) (lf 86321931657349)) (node (lf 31339638579221) (lf 139648178307096) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206549) (lf 8265042170506912530496) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826975031351) (lf 1130537662861443182) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028832560988180) (lf 107213927055404) (lf 140748629147686) (lf 10330573028832560988180)) (node (lf 1564843) (lf 8265096193911231774748) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 85221547114508) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 9395699724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 1107966880112902164) (lf 4764803079)) (node (lf 15637733541) (lf 13422362691) (lf 15637733541) (lf 15637733541)) (node (lf 125908377215173) (lf 8264961094718503436332) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 16846225512) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3211639) (lf 127554489745446) (lf 783713206178758790)) (node (lf 61026049777679) (lf 7822131139562495524888) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 7379562419573154644020) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 138004682096696) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 89620667269148) (lf 17181802604) (lf 1237015)) (node (lf 134702322458773) (lf 6420241642551826022428) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 9371954901322555981888) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421687) (lf 9127264264) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164998020038606868) (lf 13087653934) (lf 1153049059767681072) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 7084333437505344225310) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 882790748645785614) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 8560226075896518934540) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 548871) (lf 3359007) (lf 127552879132686) (lf 548871)) (node (lf 8191210140077751713934) (lf 1008905279020367907) (lf 140753058463800) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9371765731446508404766) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 936833944576983060) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1677795333) (lf 3375445) (lf 7231862349700968775702) (lf 1677795333)) (node (lf 11611234443) (lf 139646433067075) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 9371900847131911159852) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 1130512369127571492) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023082331209736) (lf 3539327) (lf 720952) (lf 1225023082331209736)) (node (lf 35737416622125) (lf 6715425574329711493144) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034097864) (lf 7896161325630509187124) (lf 15034097864) (lf 15034097864)) (node (lf 1657384043480219696) (lf 108862053744710) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 118207768879239) (lf 819744752982736926) (lf 1107975676205924388) (lf 118207768879239)) (node (lf 135801968320663) (lf 7896017197248293535772) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972287513) (lf 123159664394326) (lf 48933972287513) (lf 48933972287513)) (node (lf 208914994659388) (lf 882780299661443080) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 1335443) (lf 3326247) (lf 936826793724870670) (lf 1335443)) (node (lf 10773348927598900822020) (lf 954863182198366262) (lf 1153055658179723332) (lf 10773348927598900822020)) (node (lf 1441187619047702584) (lf 117658348077086) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1130512368188047382) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3408225) (lf 82469278122006) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 1008922877850550356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333810761) (lf 9371765740242601426990) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 1130531060959739942) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 864774695835664408) (lf 114362497499206) (lf 46731190542357)) (node (lf 3691421747) (lf 8265006119719660945432) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1008906378532192310) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 138004279394392) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13745439023113) (lf 963877533244899358) (lf 1153051257985663012) (lf 13745439023113)) (node (lf 499739) (lf 8265042150715703230492) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 1130511267736879112) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 78074720927756) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 9932832788) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 954868679756505152) (lf 1153052360450097232) (lf 10847144907794593103878)) (node (lf 1614019) (lf 7084360466799689891884) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 13153894427) (lf 7047258181) (lf 7047258181))) (node (node (lf 774704907278172292) (lf 3457387) (lf 127554355527716) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 702645109854011416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936859236700815496) (lf 139649654702126) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315497005) (lf 1130533260654116912) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235077) (lf 1143997876692082712) (lf 15838576728) (lf 117108257235077)) (node (lf 64324987412501) (lf 6346391615862070296604) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 963875879145537600) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386258998) (lf 140754334679156) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10268885140) (lf 963864889196724268) (lf 1107982273275691056) (lf 10268885140)) (node (lf 1466523) (lf 9371954881531346681884) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 1130537656284774412) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 9395961868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 90170020102166) (lf 2617434119)) (node (lf 11879620745) (lf 963880282359513160) (lf 11879620745) (lf 11879620745)) (node (lf 954873085387358340) (lf 7822284272944942678060) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 16375832692) (lf 16443547813) (lf 16443547813))) (node (node (lf 95668115988614) (lf 3449251) (lf 135251071254566) (lf 95668115988614)) (node (lf 91277957943850287122169870) (lf 6420241640352802766872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 7896071253637961613364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139654017663150) (lf 138005219033144) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 47832447000599) (lf 10469531676) (lf 135256305746036) (lf 47832447000599)) (node (lf 1098977826827436180) (lf 94568469331996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976533143) (lf 117661166649416) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372058511608756486326) (lf 9127526408) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 990878240020267148) (lf 1008901984982138926) (lf 1153052358302613552) (lf 990878240020267148)) (node (lf 499741) (lf 7895990176750040891422) (lf 499741) (lf 499741)) (node (lf 8523604055) (lf 1130531059349127182) (lf 8523604055) (lf 8523604055)) (node (lf 3358995) (lf 140746884317196) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 135249460641806) (lf 1106053)) (node (lf 352291) (lf 1144013272338382900) (lf 1153030369411907652) (lf 352291)) (node (lf 12953575599) (lf 7822284265248361283614) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 1130534358286712852) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110511187370119) (lf 3424599) (lf 9002749780780306956310) (lf 110511187370119)) (node (lf 15771984011) (lf 14362632278) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852103) (lf 810743595539005486) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 1130534359360454692) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 702645109250031640) (lf 16375513144) (lf 12013707411)) (node (lf 4362477615) (lf 8264952076524132401176) (lf 4362477615) (lf 4362477615)) (node (lf 15034097864) (lf 864791189114060854) (lf 15034097864) (lf 15034097864)) (node (lf 16577896691) (lf 1130534361642156102) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 878307491057238046) (lf 9076680879959936892964) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 819740899189112860) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691760790363645214744) (lf 9371909876321398472788) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1720444884563640382) (lf 891787498916200456) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 872488965) (lf 3391789) (lf 140747018534926) (lf 872488965)) (node (lf 15369347237) (lf 1008913531129298998) (lf 1044943972181147718) (lf 15369347237)) (node (lf 141300197744817) (lf 9371900839435329765406) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 1130533258909286422) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3539297) (lf 1153029266813255702) (lf 1155085)) (node (lf 130303739125901) (lf 1008923977362178134) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135164195684672269221896) (lf 7896071250339426730030) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 1130538757541249062) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980732527781374738436) (lf 83567984533528) (lf 130855172161606) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 10201169944) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 123157516910646) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 138005219033176) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945346057) (lf 1144021518340046878) (lf 1098969576328593446) (lf 48929945346057)) (node (lf 417835) (lf 963856087936237596) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1130533257969762312) (lf 1827027) (lf 1827027)) (node (lf 17249067201) (lf 8559928838321111941132) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 134150351650836) (lf 13221601413)) (node (lf 15503581351) (lf 1008911880586788928) (lf 8781713156148537688168) (lf 15503581351)) (node (lf 1613893) (lf 7822230229749414133804) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 13288824902) (lf 7315693605) (lf 7315693605))) (node (node (lf 94568470126724) (lf 3457393) (lf 135250937036836) (lf 94568470126724)) (node (lf 1433647) (lf 9371648634557661675544) (lf 1433647) (lf 1433647)) (node (lf 1044949476249731208) (lf 9371909855430677545006) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906717868) (lf 1130538758212337712) (lf 15906717868) (lf 15906717868))) (node (node (lf 117110136348821) (lf 878288799225069596) (lf 2097240) (lf 117110136348821)) (node (lf 64325255864341) (lf 7084261378811794538524) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 117660629778496) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 82472499068936) (lf 16577880279) (lf 16577880279))) (node (node (lf 237595) (lf 1144008874291871788) (lf 8560226095687728234544) (lf 237595)) (node (lf 2056347) (lf 774706002426953758) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 698140415144149006) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 134149814779916) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 107762206408726) (lf 10134560903)) (node (lf 96768164659336) (lf 1144024264971190339) (lf 96768164659336) (lf 96768164659336)) (node (lf 1630279) (lf 8265042159511796252716) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 16846340214) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435940877) (lf 3391869) (lf 108863462883376) (lf 5435940877)) (node (lf 131403519221927) (lf 94568200896536) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 7896107282434980642868) (lf 1712209) (lf 1712209)) (node (lf 7449976913) (lf 1130512371275055172) (lf 7449976913) (lf 7449976913))) (node (node (lf 47832447049751) (lf 963859940924637212) (lf 8707610890496253411364) (lf 47832447049751)) (node (lf 31339772796967) (lf 6715398554930970476572) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 14227767372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248985321) (lf 134149546344456) (lf 17248985321) (lf 17248985321))) (node (node (lf 1302559) (lf 819754099167117364) (lf 936856480001851448) (lf 1302559)) (node (lf 12685058221) (lf 7084360459103108497438) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 1130485979774369812) (lf 17114603743) (lf 17114603743)) (node (lf 3293461) (lf 8781316789903305113614) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 7231862345302922264590) (lf 1597573)) (node (lf 1400995) (lf 900819991971561526) (lf 8781587035567761784900) (lf 1400995)) (node (lf 12819292319) (lf 900806791993557022) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 16845553686) (lf 942181) (lf 942181))) (node (node (lf 13490004101) (lf 3277145) (lf 7231871356900223533078) (lf 13490004101)) (node (lf 59926403964965) (lf 15033172035) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964745) (lf 8264952088618760306734) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 1130500274633703462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161436819) (lf 774708756306296856) (lf 114362363281476) (lf 14161436819)) (node (lf 401453) (lf 819738700165857304) (lf 401453) (lf 401453)) (node (lf 14430150867) (lf 8265006136212335362102) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 114359611883600) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 107212987531294) (lf 8707755005684329529380) (lf 118209782145159)) (node (lf 31339772813337) (lf 7379562406379015110684) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 1130484879457419272) (lf 761931) (lf 761931)) (node (lf 141304358953199) (lf 8560226073697495678984) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 675621311724306452) (lf 1409392645)) (node (lf 125906229502117) (lf 900825489529700416) (lf 1062963868517204048) (lf 125906229502117)) (node (lf 140750441922748) (lf 6715398563727063498796) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 140754333909014) (lf 1990891) (lf 1990891))) (node (node (lf 3020005381) (lf 3260771) (lf 140747555405846) (lf 3020005381)) (node (lf 103915728511117) (lf 1144037461594194016) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035271) (lf 8265042160611307880494) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 891809493645049904) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235091) (lf 954852741401444376) (lf 13959364688) (lf 117108257235091)) (node (lf 16308953267) (lf 1143997876692156440) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 9371909859828724056118) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260759) (lf 1130537662458789992) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 48932092846101) (lf 864785697394393132) (lf 882796792335859750) (lf 48932092846101)) (node (lf 1548459) (lf 117658213859356) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 1130484879725854732) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 8707538819708075819020) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3375425) (lf 9076536755975767752724) (lf 1105927)) (node (lf 127005875364007) (lf 1144019866924638272) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 7084369473998944649260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 720923) (lf 15906709733) (lf 15906709733))) (node (node (lf 2080497671) (lf 3195253) (lf 107763280150566) (lf 2080497671)) (node (lf 61026184060943) (lf 6715326495137909162008) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162635) (lf 819754093328646196) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523735147) (lf 138002668585016) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822230220957885309074) (lf 819744752848519196) (lf 17181769832) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 7822131141761518780444) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 8265096213702441074752) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783927) (lf 1153003977105915912) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302683) (lf 900827139535339566) (lf 1153035865627951152) (lf 1302683)) (node (lf 4362575917) (lf 8264916051025648255006) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 738675560569667598) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 7674638245168773726220) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 127553416003606) (lf 11208351879)) (node (lf 127555161342088) (lf 116559171977292) (lf 127555161342088) (lf 127555161342088)) (node (lf 127008023060679) (lf 963864884029259820) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 747687708499165220) (lf 7986864231) (lf 7986864231))) (node (node (lf 3288440841) (lf 3506557) (lf 129754184122416) (lf 3288440841)) (node (lf 131403384938639) (lf 6641611576436974796824) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 954862082686812212) (lf 6510223437) (lf 6510223437)) (node (lf 7449747505) (lf 1044942876092203076) (lf 7449747505) (lf 7449747505))) (node (node (lf 84023517546408279848181766) (lf 1144003926019784732) (lf 8707655926492527198244) (lf 84023517546408279848181766)) (node (lf 30239992635415) (lf 7822203199355556839452) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 963886874261880908) (lf 53332287348821) (lf 53332287348821)) (node (lf 16510779624) (lf 747672308692598792) (lf 16510779624) (lf 16510779624))) (node (node (lf 86441664369572064459407374) (lf 98966985867316) (lf 108857557303352) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 8264952079822667284510) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 747682760227078164) (lf 17114587295) (lf 17114587295)) (node (lf 3408153) (lf 90169483231246) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 548869) (lf 3473693) (lf 108861181181966) (lf 548869)) (node (lf 999886538786652302) (lf 954862082686738484) (lf 1062963868517138488) (lf 999886538786652302)) (node (lf 4228309039) (lf 100066161770526) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 85222083723284) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1122313) (lf 3457357) (lf 17181098006) (lf 1122313)) (node (lf 7181033515) (lf 123151745384483) (lf 7181033515) (lf 7181033515)) (node (lf 8486466154191170060422) (lf 123156845821996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 137999715598372) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389090457404407816) (lf 3441023) (lf 13153894456) (lf 10035389090457404407816)) (node (lf 8781505959783715618958) (lf 7895990173451506008088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 663625) (lf 117659824472116) (lf 663625) (lf 663625)) (node (lf 1657385143260479536) (lf 1130538759554515012) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 100615985504407) (lf 810737553727979550) (lf 1044925280483213348) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 7084360458003596869660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106505241) (lf 1144037459110920268) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056427) (lf 140746615619592) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1204363) (lf 3211559) (lf 8781442890692871716878) (lf 1204363)) (node (lf 10773132750418740527108) (lf 12215148598) (lf 1062957271447437380) (lf 10773132750418740527108)) (node (lf 1581121) (lf 1008893184392658974) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 85222217941014) (lf 942147) (lf 942147))) (node (node (lf 5033287691) (lf 3539291) (lf 9076590800270807924758) (lf 5033287691)) (node (lf 90671650296583557193433100) (lf 963886879429279828) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745221) (lf 7822239238048180518958) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241481) (lf 1130512369261789222) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190509587) (lf 819744752580083736) (lf 134153572876356) (lf 46731190509587)) (node (lf 12953460909) (lf 864774696439644184) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 12214435894) (lf 1744981) (lf 1744981)) (node (lf 7852679221) (lf 1130538760359821392) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026205551489900678) (lf 954849988058832926) (lf 140748494929956) (lf 7896026205551489900678)) (node (lf 1405158271937314840) (lf 8265006121918684200988) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 680011) (lf 1130494775062216712) (lf 680011) (lf 680011)) (node (lf 140204310388959) (lf 1153055654153191432) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 107762072190996) (lf 4630814725)) (node (lf 56628540203047) (lf 12885450816) (lf 1153049061915164752) (lf 56628540203047)) (node (lf 581699) (lf 8264925065921484406828) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 11812429872) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136196747268) (lf 3260777) (lf 108862657576996) (lf 81000834017453136196747268)) (node (lf 130304812884109) (lf 6641530511643681980440) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595131529) (lf 116559910174766) (lf 128106595131529) (lf 128106595131529)) (node (lf 893005) (lf 138000521166896) (lf 893005) (lf 893005))) (node (node (lf 99516339658901) (lf 1008889885857701912) (lf 135253889826896) (lf 99516339658901)) (node (lf 64325255864371) (lf 9371900836136794882072) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 9371846814931498893376) (lf 134704470204565) (lf 134704470204565)) (node (lf 65427854778423) (lf 1130538762373087342) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10330573028832560988168) (lf 11544059948) (lf 891809487940681776) (lf 10330573028832560988168)) (node (lf 1564827) (lf 9371900838335818137628) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 137998105247756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 107761535320076) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 936830092259754004) (lf 1543626759)) (node (lf 11879637129) (lf 13423370312) (lf 11879637129) (lf 11879637129)) (node (lf 117111478853765) (lf 9371765739143089799212) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 15838576667) (lf 15906676933) (lf 15906676933))) (node (node (lf 86871016292486) (lf 3252619) (lf 129753513033766) (lf 86871016292486)) (node (lf 91276186993368266130636814) (lf 7895918115857467949080) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 864790089602433076) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663206) (lf 134150821412920) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 47830433718291) (lf 85767007789084) (lf 134156391448686) (lf 47830433718291)) (node (lf 846776247694688404) (lf 6641602571436743295004) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038939215151126) (lf 13422395464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 107761266884616) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164998020038606860) (lf 954858789453594670) (lf 8781713125362212110384) (lf 10478164998020038606860)) (node (lf 499765) (lf 783713201681711134) (lf 499765) (lf 499765)) (node (lf 6510338135) (lf 891797947900542990) (lf 6510338135) (lf 6510338135)) (node (lf 3408145) (lf 8707800028486463782924) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 286739) (lf 3408159) (lf 129751902421006) (lf 286739)) (node (lf 1335331) (lf 1008905283517022260) (lf 140753461166136) (lf 1335331)) (node (lf 8523341871) (lf 7379562407478526738462) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474257) (lf 137998642118676) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 4899151881) (lf 3424597) (lf 7305649325995941199894) (lf 4899151881)) (node (lf 15772000427) (lf 139651063988300) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964805) (lf 8265105209906579554348) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 137999715860516) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 95668450910254) (lf 15570108472) (lf 1543675923)) (node (lf 3288719405) (lf 7084360455804573614104) (lf 3288719405) (lf 3288719405)) (node (lf 1712328) (lf 9371909858729212428340) (lf 1712328) (lf 1712328)) (node (lf 7986913395) (lf 138001997561926) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782161559) (lf 819741998096760862) (lf 140748494667812) (lf 118209782161559)) (node (lf 855784546461073558) (lf 8264952078723155656732) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287234073) (lf 139652339056726) (lf 53332287234073) (lf 53332287234073)) (node (lf 208914457788476) (lf 8560172030501967134728) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1597587) (lf 3244331) (lf 8560226076996030562318) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 963870386754863158) (lf 936857580050448454) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 123155906297886) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 1130517865746268182) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3473761) (lf 1062931982679736342) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 1144030864524427348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933703852041) (lf 864786791067549742) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742763) (lf 1130533259983028262) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801155093) (lf 900803493190197272) (lf 13288276038) (lf 46732801155093)) (node (lf 3557187603) (lf 9371810764144247308312) (lf 3557187603) (lf 3557187603)) (node (lf 64327403610133) (lf 1144014369366573110) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662549) (lf 138004547862616) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301653) (lf 1008895937332641822) (lf 792724797640802342) (lf 31337759301653)) (node (lf 516147) (lf 9371846795140289593372) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1130512367248523272) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 7231763265011608305676) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221568645) (lf 3211577) (lf 127553281785876) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 963875884313002048) (lf 1153055658985029712) (lf 10847144912192639614982)) (node (lf 1630403) (lf 7379508371979579588652) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 13154607172) (lf 7047258149) (lf 7047258149))) (node (node (lf 85771370446980) (lf 3285391) (lf 129753378816036) (lf 85771370446980)) (node (lf 8707709976289488486540) (lf 85772107743256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 8265096203806836424750) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906717924) (lf 1130534360165761072) (lf 15906717924) (lf 15906717924))) (node (node (lf 117110136316053) (lf 1144021517937393688) (lf 15972810840) (lf 117110136316053)) (node (lf 33538930286629) (lf 6420178592157042720796) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098995421161226388) (lf 1008911876090331200) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798700558169410289718) (lf 76974940848136) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84122707067016) (lf 963864884029186092) (lf 140749299974192) (lf 84122707067016)) (node (lf 2056371) (lf 6420241643651337650206) (lf 2056371) (lf 2056371)) (node (lf 794717) (lf 1130538755796418572) (lf 794717) (lf 794717)) (node (lf 3416479) (lf 127552744914956) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 91269531746326) (lf 4764917767)) (node (lf 15637815461) (lf 963880284506996808) (lf 15637815461) (lf 15637815461)) (node (lf 1026930679425286276) (lf 7896071249239915102252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 16846323828) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 3187075) (lf 17181229094) (lf 783713206178758790)) (node (lf 91277957943850287122137102) (lf 6715389545532692463640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 8265006135112823734324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017630382) (lf 17181139000) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 30238650327059) (lf 13087506460) (lf 17181884534) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 7822194192156302082076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 123158724870216) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001717) (lf 127552476479496) (lf 17249001717) (lf 17249001717))) (node (node (lf 990895282651873428) (lf 1008913530592428078) (lf 1153055656837546032) (lf 990895282651873428)) (node (lf 12953559221) (lf 8264925058224903012382) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1071941932995690510) (lf 6376054815) (lf 6376054815)) (node (lf 3391763) (lf 1153051256375050252) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 17181032462) (lf 1138821)) (node (lf 417827) (lf 1144013269854871604) (lf 936856480538820676) (lf 417827)) (node (lf 12953575583) (lf 7896071241543333707806) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668560) (lf 1130537656821645332) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13490004103) (lf 3490135) (lf 9076536757075279380502) (lf 13490004103)) (node (lf 8633859947400709554314) (lf 14362001475) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 98967723868206) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1130537657895387172) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 734173610880778264) (lf 16509747256) (lf 14161191059)) (node (lf 401455) (lf 9371756720948718764056) (lf 401455) (lf 401455)) (node (lf 1728595) (lf 105565330604086) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1130537660177088582) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 900806791725080606) (lf 1153029267752779812) (lf 100615985488007)) (node (lf 1107989974220062870) (lf 100066027552796) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12691792317210438467608) (lf 9371954912317672259668) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884563509310) (lf 8560181037701221892104) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 1153051256509267982) (lf 1409359877)) (node (lf 12148056197) (lf 1144014371850010678) (lf 140750776631366) (lf 12148056197)) (node (lf 141300197728433) (lf 8265105202209998159902) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990887) (lf 1130534358420930582) (lf 1990887) (lf 1990887))) (node (node (lf 1946263563) (lf 3162467) (lf 891795195497594902) (lf 1946263563)) (node (lf 103915728511141) (lf 1144031964036055126) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614661) (lf 8265006131814288850990) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 138000520904752) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840614172431630340) (lf 10939990040) (lf 134153707094086) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 954846689524023320) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 139650191573046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443416757) (lf 17181925464) (lf 16443416757) (lf 16443416757))) (node (node (lf 48932092846103) (lf 783720904101576748) (lf 1107976775717552166) (lf 48932092846103)) (node (lf 11584834534455200006170) (lf 1008892084881031196) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827019) (lf 1130534357481406472) (lf 1827019) (lf 1827019)) (node (lf 141304358772929) (lf 81373255860236) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 135249863294996) (lf 11074183301)) (node (lf 12282290311) (lf 1008911876090257472) (lf 1153051262549065832) (lf 12282290311)) (node (lf 46734412161093) (lf 7896017206044386557996) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 16845946950) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3482023) (lf 17181212708) (lf 1171471)) (node (lf 26941189349415) (lf 6346391613663047041048) (lf 26941189349415) (lf 26941189349415)) (node (lf 12175328511995280900106) (lf 9371954891426951331886) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307833233580) (lf 138001863180344) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136283269) (lf 774708756574732316) (lf 129757942218856) (lf 117110136283269)) (node (lf 64324987297813) (lf 7379409283991684235292) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 123158187999296) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880247) (lf 6124994647185017716744) (lf 16577880247) (lf 16577880247))) (node (node (lf 253979) (lf 810743601377476654) (lf 8707800048277673082928) (lf 253979)) (node (lf 9224227824150015983770) (lf 94568603549726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761933) (lf 1130485979371716622) (lf 761933) (lf 761933)) (node (lf 3547567) (lf 135249326424076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 108861718052886) (lf 11208302727)) (node (lf 127555161342116) (lf 1144024269602144328) (lf 127555161342116) (lf 127555161342116)) (node (lf 12027736550504451858498) (lf 9371846803936382615596) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986815079) (lf 2097179) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288457225) (lf 3416479) (lf 114361021104176) (lf 3288457225)) (node (lf 131404458762415) (lf 7895981166252251250712) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750395977) (lf 8265042163909842763828) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449976881) (lf 936856485035114564) (lf 7449976881) (lf 7449976881))) (node (node (lf 47832446984199) (lf 963856087936163868) (lf 9002758795676143108132) (lf 47832446984199)) (node (lf 31339772698647) (lf 7084333436405832597532) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 14362001484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753999134952) (lf 135249057988616) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10551816850382935736334) (lf 864790095440904244) (lf 107758045659192) (lf 10551816850382935736334)) (node (lf 12685058205) (lf 810734799445983262) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 10403086356) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 82472901722126) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 7305649321597894688782) (lf 1138823)) (node (lf 1466531) (lf 900819985864613942) (lf 9002947964452679057476) (lf 1466531)) (node (lf 17114325175) (lf 8265042151815214858270) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 738675561106538518) (lf 827459) (lf 827459))) (node (node (lf 13490135177) (lf 3359067) (lf 7305658333195195957270) (lf 13490135177)) (node (lf 26941055082509) (lf 15033983072) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 7084369475098456277038) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 91269867438118) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 774702703288090648) (lf 13154058308) (lf 7748434236364146507923)) (node (lf 532529) (lf 7896026202248525037592) (lf 532529) (lf 532529)) (node (lf 14295916691) (lf 9371810780636921724982) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 138002668650576) (lf 16309182643) (lf 16309182643))) (node (node (lf 6715326495144419672198) (lf 10940039198) (lf 1153030367264423972) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 864776895462899740) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 1130485978969063432) (lf 761883) (lf 761883)) (node (lf 141304358953183) (lf 1153035862943596552) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 90169885884436) (lf 2483134469)) (node (lf 125906229436549) (lf 900825483422752832) (lf 1071971067906162768) (lf 125906229436549)) (node (lf 1153027620231151792) (lf 783720898263105580) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925315) (lf 11007123492) (lf 1925315) (lf 1925315))) (node (node (lf 3020136461) (lf 3309923) (lf 91270471270436) (lf 3020136461)) (node (lf 130304812916909) (lf 1144037463741677664) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614601) (lf 11677564974) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 1130512369932877872) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 954846689523949592) (lf 127557308317776) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 116558433779736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319253) (lf 9371954895824997842998) (lf 134704470319253) (lf 134704470319253)) (node (lf 65428660084791) (lf 1130538761970434152) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 48932092846089) (lf 864785690951942188) (lf 1153029267886997542) (lf 48932092846089)) (node (lf 1548443) (lf 123155772080156) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 10403020812) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 90169349013516) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 747678905762365460) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 1144021520621748288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 819749695282135084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1269848) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154370575) (lf 3277173) (lf 108862791794726) (lf 3154370575)) (node (lf 25841409253391) (lf 7084261376612771282968) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710733) (lf 100067638165556) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960495) (lf 16845045816) (lf 7449960495) (lf 7449960495))) (node (node (lf 7822230218758660702340) (lf 864780749122306076) (lf 130857722298476) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 7895918118056491204636) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003799) (lf 9371900858127027437632) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781975) (lf 90169080578056) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269907) (lf 95668450983982) (lf 140749300236336) (lf 1269907)) (node (lf 4362575901) (lf 9371720695450234617886) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 1130493675953225742) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 1062926485121597452) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 129752439291926) (lf 13355835527)) (node (lf 127555161325704) (lf 116553870311491) (lf 127555161325704) (lf 127555161325704)) (node (lf 118210990497927) (lf 1008900880974053420) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 1130494776941264932) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435924489) (lf 3539325) (lf 130853695766576) (lf 5435924489)) (node (lf 7010555477762724118670) (lf 6715398552731947221016) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223437) (lf 963869282075770932) (lf 6510223437) (lf 6510223437)) (node (lf 7315726417) (lf 1130531062973005892) (lf 7315726417) (lf 7315726417))) (node (node (lf 87421443301523) (lf 1144021518205829148) (lf 1153018272636338212) (lf 87421443301523)) (node (lf 65424633258023) (lf 7895990175650529263644) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106603593) (lf 1008922871206674508) (lf 48934106603593) (lf 48934106603593)) (node (lf 17181884648) (lf 7305658325498614562824) (lf 17181884648) (lf 17181884648))) (node (node (lf 105014031999119) (lf 98961147322420) (lf 1107994367903711288) (lf 105014031999119)) (node (lf 4362592311) (lf 9371756724247253647390) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 91268994875406) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155655) (lf 3490077) (lf 114358739402766) (lf 155655)) (node (lf 999903581552459926) (lf 963869287243235380) (lf 1107999865461932088) (lf 999903581552459926)) (node (lf 4228309023) (lf 7896026205547059920926) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 137998641856532) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1677795335) (lf 3490125) (lf 6125057705276382412822) (lf 1677795335)) (node (lf 90068884478223274941366282) (lf 123158389325900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035945575395639430) (lf 139649520484396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 1130511269615927332) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023082331226124) (lf 3473791) (lf 13288128568) (lf 1225023082331226124)) (node (lf 8781505959233624260750) (lf 8264925054926368129048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794705) (lf 123157382692916) (lf 794705) (lf 794705)) (node (lf 1657385143260282928) (lf 140754334285892) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 118208171548823) (lf 810734798842003486) (lf 1062939679261130788) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 810733699934355484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 123159530176596) (lf 53332287332425) (lf 53332287332425)) (node (lf 208914994790492) (lf 7305793433487435923464) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1335435) (lf 3260711) (lf 1071934784022183950) (lf 1335435)) (node (lf 10773348927599370608674) (lf 12214362166) (lf 1107993268392230980) (lf 10773348927599370608674)) (node (lf 11806208975238779568176) (lf 1144001175227039774) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 137998776074262) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3318163) (lf 1153018271696814102) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 963886874261880899) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166948361) (lf 7896026214343152943150) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908965) (lf 1130517866820010022) (lf 1908965) (lf 1908965))) (node (node (lf 46732801122323) (lf 819738699561877528) (lf 135253084520516) (lf 46732801122323)) (node (lf 105564995961004) (lf 105563317338136) (lf 105564995961004) (lf 105564995961004)) (node (lf 64327135158293) (lf 954863182198439990) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852564533) (lf 140754334384208) (lf 7852564533) (lf 7852564533))) (node (node (lf 7896026205551422750854) (lf 963859941058854942) (lf 9003074047650059616292) (lf 7896026205551422750854)) (node (lf 516157) (lf 9371810766343270563868) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 1130500272620437512) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445881521099734106334) (lf 5460875833932270125068) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 108861583835156) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 13087801408) (lf 8781713142954398154832) (lf 10846928735012479320070)) (node (lf 614467) (lf 9371729710346070769708) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 16845766704) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3309929) (lf 114360215797796) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 6715317487938654404632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035209) (lf 117659421818926) (lf 128107132035209) (lf 128107132035209)) (node (lf 892973) (lf 1130531061630828592) (lf 892973) (lf 892973))) (node (node (lf 117108525703317) (lf 1008913529116033048) (lf 17181573200) (lf 117108525703317)) (node (lf 29140480991253) (lf 9371909843336049639448) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 12885524544) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798732086116386390102) (lf 140753461166107) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 84122774184073) (lf 954857684640038947) (lf 96762929283120) (lf 84122774184073)) (node (lf 2056383) (lf 8265105201110486532124) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 1130531059214909452) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 108861046964236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 1153035863748902932) (lf 2617368583)) (node (lf 15637815463) (lf 954873083104755784) (lf 15637815463) (lf 15637815463)) (node (lf 125907571875973) (lf 864785691555921964) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 15838961772) (lf 15906676901) (lf 15906676901))) (node (node (lf 95667109314694) (lf 3277175) (lf 130853024677926) (lf 95667109314694)) (node (lf 91277957943850287122169894) (lf 8264852997332330070040) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 105565196386356) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144045712696983726) (lf 138005084799032) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30238650343447) (lf 107212853313564) (lf 135255903092846) (lf 30238650343447)) (node (lf 1098981675319574692) (lf 7084324429206577840156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038389123694614) (lf 1008916274136842312) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310192311) (lf 108860778528776) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 103914386137229) (lf 963865988708352046) (lf 9003074054247129382960) (lf 103914386137229)) (node (lf 4094009373) (lf 95668115193886) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 85221681332238) (lf 8523620447) (lf 8523620447)) (node (lf 3457297) (lf 1153035863212032012) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548883) (lf 3440927) (lf 130851414065166) (lf 548883)) (node (lf 303139) (lf 1008905279020490804) (lf 7674737355146901635140) (lf 303139)) (node (lf 8523341855) (lf 864777994974527518) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942032) (lf 1130531059751780372) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205143286557491204) (lf 3359063) (lf 738672808166719510) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 14228414548) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 9371909854331165917228) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 1130533259848810532) (lf 16577847527) (lf 16577847527))) (node (node (lf 82814444134824463330082835) (lf 98966985793588) (lf 15838576696) (lf 82814444134824463330082835)) (node (lf 3288719405) (lf 810731500911099928) (lf 3288719405) (lf 3288719405)) (node (lf 1835217) (lf 9371954894725486215220) (lf 1835217) (lf 1835217)) (node (lf 7718199347) (lf 1130531063107223622) (lf 7718199347) (lf 7718199347))) (node (node (lf 100615985488019) (lf 864780749256523806) (lf 882795692824231972) (lf 100615985488019)) (node (lf 1107989974220161190) (lf 9371756723147742019612) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691792317210438565960) (lf 139653010145376) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1711431637323710524) (lf 1153029265873731592) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 1153035863346249742) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 963870381587324982) (lf 8560226107782356140102) (lf 12148121765)) (node (lf 1441187619047669808) (lf 139648580960286) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 137998776336406) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3490145) (lf 1107967979624529942) (lf 13624270987)) (node (lf 97318390292645) (lf 1144030862041055299) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 105564793733166) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355938164705535279146) (lf 1130534359494672422) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 29139004465157) (lf 900827138058944536) (lf 127556637229126) (lf 29139004465157)) (node (lf 7717969971) (lf 109961363914776) (lf 7717969971) (lf 7717969971)) (node (lf 64327135043605) (lf 116560447045686) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662517) (lf 138004682096728) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945346069) (lf 1144003926154002462) (lf 9076590809066900946982) (lf 48929945346069)) (node (lf 516139) (lf 10469605404) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 137997836812296) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 7305550241306580729868) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 129752305074196) (lf 10000375941)) (node (lf 12282355879) (lf 963875879145463872) (lf 140753461166168) (lf 12282355879)) (node (lf 1663171) (lf 810742496027377708) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 16845930564) (lf 7852630117) (lf 7852630117))) (node (node (lf 94567463469188) (lf 3375473) (lf 130852890460196) (lf 94567463469188)) (node (lf 8707709974640019669132) (lf 7895909108658213191704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 9371900848231422787630) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307833233580) (lf 1098975073886666779) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626117) (lf 734173611149213724) (lf 16375513176) (lf 99516339626117)) (node (lf 31339638464533) (lf 6641539521041959993372) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1144019866924712000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086115580952630) (lf 78074452492296) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10268885128) (lf 1008900885470511148) (lf 1153029268558086192) (lf 10268885128)) (node (lf 1400987) (lf 6715389548831227346974) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 698139315632504846) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 129751768203276) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 96767089967126) (lf 4765048839)) (node (lf 15637717129) (lf 1008916280780783688) (lf 15637717129) (lf 15637717129)) (node (lf 8412670170696942895236) (lf 8265006130714777223212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 16509747227) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739465) (lf 3219847) (lf 11811618864) (lf 1006739465)) (node (lf 97318524510351) (lf 7084324427007554584600) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939107644646129676) (lf 9371810779537410097204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1144045712696983726) (lf 17181925432) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47830836371475) (lf 954852741669879836) (lf 747687701855387684) (lf 47830836371475)) (node (lf 1098981675319459988) (lf 7895981168451274506268) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108007568553951430) (lf 139651399532616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577896681) (lf 129751499767816) (lf 16577896681) (lf 16577896681))) (node (node (lf 990895282651873420) (lf 1144009973803499566) (lf 1153056756349190192) (lf 990895282651873420)) (node (lf 12953559213) (lf 9371729702649489375262) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 1130534357884059662) (lf 8523603999) (lf 8523603999)) (node (lf 3195157) (lf 1153052355886694412) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 6125057700878335901710) (lf 1204357)) (node (lf 1351843) (lf 1144021519816441908) (lf 8560226106682844512324) (lf 1351843)) (node (lf 17114341567) (lf 8265006123018195828766) (lf 17114341567) (lf 17114341567)) (node (lf 140752589652176) (lf 1130538756333289492) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 10268778629) (lf 3539287) (lf 1153011674626949142) (lf 10268778629)) (node (lf 1417261) (lf 14362894422) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 7822230230848925761582) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1130538757407031332) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 711652308504789016) (lf 2097208) (lf 12013723795)) (node (lf 4362477613) (lf 7084369463003828371480) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 7822284278442500816950) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 1130538759688732742) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 89620801486878) (lf 891802892078989348) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 8264961085922410414108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 9371954913417183887446) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1720444884026638398) (lf 1153030365385375752) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 1153052356020912142) (lf 2483101701)) (node (lf 15369412773) (lf 1144014369366499382) (lf 1153055658313941062) (lf 15369412773)) (node (lf 106115624304816) (lf 9371909846634584522782) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 1130537656955863062) (lf 1892547) (lf 1892547))) (node (node (lf 3020005387) (lf 3195235) (lf 1153030366324899862) (lf 3020005387)) (node (lf 97318390243469) (lf 1144031961552699459) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 9371810776238875213870) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 882802294390292528) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657363) (lf 10201096216) (lf 135253218738246) (lf 86321931657363)) (node (lf 16308936883) (lf 963853888912982040) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 8265096208204882935862) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1103514964915290292) (lf 1130533264412213352) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759285257) (lf 810742501865848876) (lf 140748628885542) (lf 31337759285257)) (node (lf 1564861) (lf 1144000075715411996) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1130537656016338952) (lf 2056415) (lf 2056415)) (node (lf 17248821441) (lf 8707529812508821061644) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 17181081620) (lf 13221666949)) (node (lf 15503646887) (lf 1008913531800387648) (lf 1153052362060709992) (lf 15503646887)) (node (lf 55531042086981) (lf 8264952087519248678956) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 13959913552) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080497675) (lf 3539315) (lf 96768163708966) (lf 2080497675)) (node (lf 26941189316623) (lf 6420178589958019465240) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772246155) (lf 7084369478396991160372) (lf 15772246155) (lf 15772246155)) (node (lf 15906668716) (lf 138001997414456) (lf 15906668716) (lf 15906668716))) (node (node (lf 6641530511650192507012) (lf 783715955829489692) (lf 130857453863016) (lf 6641530511650192507012)) (node (lf 93089501971846011145191444) (lf 711654508132024348) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 139650862661696) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783975) (lf 7305586267904576503816) (lf 17114783975) (lf 17114783975))) (node (node (lf 221203) (lf 819750800632234030) (lf 8781587024572645507120) (lf 221203)) (node (lf 1548349) (lf 7822194193255813709854) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 10403037198) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 17181016076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 114359276273686) (lf 13355786375)) (node (lf 1044931881714614408) (lf 622659) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12027736542807803314182) (lf 11543347244) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 2097307) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435940873) (lf 3441021) (lf 11811881008) (lf 5435940873)) (node (lf 131403519221903) (lf 8264916047727113371672) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448841) (lf 9371846808334429126708) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 107762542116932) (lf 7449944145) (lf 7449944145))) (node (node (lf 84023517546408279848181778) (lf 1008895937198424092) (lf 9076545771971115532324) (lf 84023517546408279848181778)) (node (lf 65424767508519) (lf 783712102170083356) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 15033172044) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753999134952) (lf 17180983304) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10551960982613777399830) (lf 900818892459933748) (lf 140750642249784) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 98966650126366) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 16845537300) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 675618013189423118) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 738668410120208398) (lf 1204359)) (node (lf 1351717) (lf 900827140072210486) (lf 9076734940747651481668) (lf 1351717)) (node (lf 12819226783) (lf 10603823134) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 1130493676490096662) (lf 827427) (lf 827427))) (node (node (lf 900803497552822404) (lf 3391835) (lf 747680007421476886) (lf 900803497552822404)) (node (lf 59926672416805) (lf 17046986878) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852101) (lf 7379517380278345973806) (lf 48933703852101) (lf 48933703852101)) (node (lf 1621353597059760200) (lf 137999849816102) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1220629) (lf 783715955561054232) (lf 127556503011396) (lf 1220629)) (node (lf 11879702701) (lf 8264961083723387158552) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 109963377180726) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 1130533262801600592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7895918115861830975622) (lf 10603749406) (lf 1044925280483475492) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 105563585773596) (lf 35737953542169) (lf 35737953542169)) (node (lf 778323) (lf 10402988040) (lf 778323) (lf 778323)) (node (lf 141304358953151) (lf 1044909887320686600) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630618117) (lf 3277107) (lf 91269397528596) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 105564055633984) (lf 140751447720016) (lf 8412526040113556504708)) (node (lf 140750441922736) (lf 95669054717996) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925283) (lf 16845668388) (lf 1925283) (lf 1925283))) (node (node (lf 5167620109) (lf 3342691) (lf 96768029491236) (lf 5167620109)) (node (lf 130304007577741) (lf 5829873772398985314328) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147913) (lf 963865983540887598) (lf 128106595147913) (lf 128106595147913)) (node (lf 893035) (lf 936845489918836784) (lf 893035) (lf 893035))) (node (node (lf 117108525670547) (lf 963859940656201752) (lf 129756331606096) (lf 117108525670547)) (node (lf 1482805) (lf 117657945423896) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 109964048269376) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975162455) (lf 1130534364192292972) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10330428896601853558792) (lf 94568939356204) (lf 936839987864404006) (lf 10330428896601853558792)) (node (lf 2056381) (lf 139648446742556) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 16845471756) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 91268860657676) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 8707655917696434176020) (lf 1543577607)) (node (lf 11879637157) (lf 109956263641155) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115941660810297348) (lf 100067101294636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 2056280) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 3309941) (lf 114360350015526) (lf 96217938911371)) (node (lf 61026049810471) (lf 711652309108768792) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 7896026217641687826484) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735087) (lf 138004279394360) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957683957892) (lf 900805692213452828) (lf 134156257230956) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 8264852999531353325596) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 8265105220901695832128) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 91268592222216) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 95662612439086) (lf 8707908134668730171440) (lf 1269899)) (node (lf 532541) (lf 6641611579735509680158) (lf 532541) (lf 532541)) (node (lf 14832803997) (lf 1130494775464869902) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 882782498684698636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 130851950936086) (lf 11208417415)) (node (lf 1400875) (lf 116561319460940) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789314) (lf 1144008871808434220) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 792723704772952100) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436219405) (lf 3359103) (lf 134152230699056) (lf 5436219405)) (node (lf 8781505959783715651750) (lf 7084333434206809341976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 663629) (lf 1008905279020564532) (lf 663629) (lf 663629)) (node (lf 7315726385) (lf 1130533261996294212) (lf 7315726385) (lf 7315726385))) (node (node (lf 100615582834835) (lf 774708756708950046) (lf 882795691481956388) (lf 100615582834835)) (node (lf 65425170161703) (lf 8264925057125391384604) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106603545) (lf 1144030862041055308) (lf 48934106603545) (lf 48934106603545)) (node (lf 17181868264) (lf 1153012773199069192) (lf 17181868264) (lf 17181868264))) (node (node (lf 122606218043535) (lf 12080930868) (lf 140750776483896) (lf 122606218043535)) (node (lf 4362592303) (lf 7084369466302363254814) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 792714901499109396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375389) (lf 96766553096206) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p38279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c1034133889a03ec07e806100ba016c09987ef21ea401c86f87f30d324c1497c47ef826603ec043808900c2017402d87ef0fe6213c873869121ca4c8c25a90da909f016c34c826725f24c6c1c5900b201e404c33a93230dd212d4358900325d240323f9c7f31ffa0bdc87347f385e60bc480747ef9ffe435c87e82fb263504ce34680fb01fa021c044806100ba0024000813321ea401c86f82f104ce44f412f86732212431c3e1c64d0f7b1a7c46188c50f7a1f0c40c884f04520e8c14b8425064d04ce030805d00b604cc3f790e30fe6099c98d900aa1c74cac87147f385e2099c80547ef8266113434680870112018402e805b0fe61fbc7fe90e501d6436c25a84810332061c58c47ef80b61a643f7931ba5f21a64226930581d6066424347f3826603ec043808900c201743f990e526351fce178869900b61fbe99184b520061fbc12f8ffa8267113407d808701120184031805b21ae1a649958487264643e487b8553096a19cc87887ef08b604cc85f85250a52410487f811100aa0d8c0ae933b031a4c123e3c41d0f5114fe3e387f28a7314e429f85c488b7002c000845aa6931cd43bd534786660e3a9a2c05702b94d0e1ef842ca6834cbc426533d804a067a996c8ed1181226e3e1889b0b251ebe3c087aea63b2334427468d81f6017c030805d00b60dc4346931d1fea41b483782f125f11a361b880fb01120184031805d00b60024000900521e64374178821904ba18a431986710d1a097c89790c50c9a1a7c46187bd103208a414b82a30da244c298ec0fb01fa021c044806100ba016c226933d21be3ff486b931d01ce005487290db096a4c8c314846ca1cb016c870932b21c6113487290e70d22121c2b6932d0cea43aa98ed33d00c203f486f805d1ffa438407d90d7010e022417b90e721ca4c6e98d84b50a19439602d932b21c619cc226932d090e18a4319869521d64c7427287ef21ca42f415c86d0a65b016c99590e30c96154c996533d86e203ec07e805d00b64be499e90f505e2401a99ec05b06e24be434c80fb00c2017499e931b267f12d4991533d86e2016c97c808900ba4cec17982f104ce097c807900b0fde3fea99dc699089a03ec043808900ba016c7ff82fb2656121c87e90f90aa6192c33990f7265b4cb434f53398bfa143a99bc4b726514cd63328470a6674ccc34f4ded9bde37b42e25333a65e230a998c66d00b211b2099c52b000e0004099489991324cbe4778818a65b23143e1850f113617f42ca532b89764ca63459322a5ef14ac59848c982260f52410c05506c605723f7c6730c96002400092f70d3e030446482290f971f2c41040b183be02c222dc64b0d3e4b9c22f41338b26116c44c88ef017e1fbc09952e989ca4ba2993c8cd1135224e05780e49017224c4055325889a1202991c44d09054c5e22693168fab205430287d511654c2e985880aa6431b64181531f8d621b9298ec67525d14c6e80190f105e2436a98cc78104ba1a4c34b87aea62f1a64241531584320972989c11703394c46088819ca4cf1774933530f85120c7c181530d87ee07b2985c90111514c260a8813f005d4c1e09d814b005d4c1687992f921ad07b62ef81eca6071a54980c44d090d4bfe44a8604a5fb0fbc1928436a5f7113434c8486a5f3086434c825c8fc323943f052f78ce64ba2978c1d925e11fc646687f0a5eb23bc434488f9202223a979c801115520ce47a8832912b4a044554893920223c23e7c7cf1125211e44a88b1108d4bc61f881ee90d721ac453881ea5df0fbc963445b8016000422d859325db21a44778898a5d71aa43be47a98f021ea2974c00b0002192c22e869f25cf21a447788c2a5cb076c0ef80e4a5c71ac436752e1864610da47fc8ff0e0d4b7e42088eb11ed4b7634786e4a5b70a2417f52d98c6a18ec37252d78c5218ac37252d5900e23ea969c0b30d7a4b1a47fc8ff1202233a469d2b10d8e23e438387d18fa2234a958c3e725614b4693a88f0a59f0fbc21b52cd872e4b2e1e48306a593086c10e83d4a58f0a24166529f87fa4a7a962d2a708554b0e3e887e7020d4b0642e880191ea20023f4d2a708511f4e43181070fa61fa295fc22f07e60b1a95ec0e104114aee22784510b894ae628b8564a56f0c7421652b5823e1c842a552b38d8e0aaa958c5d9255f1b1c3c652ad86664aae14483f307a94aa60e985d903c54a9e940885ca54b0fd4951c14508614a860f781eb07ea057294fc32b070d4a762ec878aa53705340e8529983b6061410352978cd211ba94ac8170ddb23b441146eb8dd618cc3765293a01e03a6074801d01d522d6485842910cb1f5443247bb8f7622d4313528da51a1e5a948c091251f06240e7528d920e20ee46a883aa5170bac4678837920220da944c111005d4a1e0ed8208a50b146c2a552838e0e1e34468928191ea23ca93fc07101c949f60ea831d080210b40fc927b90b649e6480880aa4ef2424409c8b1102549d648088fea4e710dc938c3b9071d49be1f68436a4db0fcc164526b885a49a647f890110b5499e1fb81eea4cb0ffc1ee81d3061610b405e886303ca201e3e98806a4c7074c05e81e524c3041c40088f50fc907b60ec814703d910c60ec81ec885f10c41d3842ea4bf074c2e783dd03c549760ea85e9080207da304c09d03a1181e30485990c0d496e1ce83fd085d) (ReplayFast.packedGroup 6 0x4c02a3fc64927b951f635985c4a8f71ac436654798e9e023aa3bc82b0c4e216445f54418d16122499153fb889a02042b6848491df01ac9fd48b78d16120e226807709051fe603086832881003633d86ab0e9a238c47488ef10b222dc3fc8627001a05e2a3ac411072151ce1bb9355272921464808851076951c63538642a8df04340d7852b008604d2a17c211285d51b61fa83d4a8b71564a2d546b90b21fe2a34c63b0dd1516e222868528b6519e1ba9430a8cb012404f54638d52027aa30c44d0d1612fc2415441a72a1c343a69441105515463b083928a9b15342d58550a8a301bca28545f87de0b1aa2ec7610ae911be225846ea8b7508c23c54598bbe07aaa2bc62b0dd123b61dd82fc8feb23b43fa461f8c3e1864a2ac3750499514e225805308d95146a159423272950e60319439011d513e16286cea72b08449ca544d85a6039a99ed33d01c9512e2228381281250c4a11d42310e9512633e8476a88f06340e754458ea2190aa21c0632855510642c88e8a87f23bc45b862691c323b44704003800605e2a1ec21100c24e563419394a877110c01c845ea8731f7c42c8877271d50de35886e8a86b1a1c374537d90022032434c29107a91d3e9be88688e971d3c310874aa86700e49b8543184221a14126542f85ae092aa16c8752846092aa15c4450d02155c23c5429884617ec1035427918e1a7a9fed35527f9509633c837527fa4deca0f42bb85760ac41ea5423914e20a2a10c2bf019d507e323869ea83b1f7c42c887708ed506e347876b0c761bbaa0cc69f282f4da4460541585b2092a9b8c4430caa14a422f4577889a12e49b845758aea16cc2bb541381064c5aa08c51b0ae51c4e38986690c85503e295845ea52f112c94b540d80be05e4001808ea8170e049fe54098d02157c23c5407a7ba018c46387dd811e0e5645387dc87270e4c1e08394a80b011c9dd5359841e4d629fec21127f9500e00b801303395006009819ea7ff08441259383011d4ff633c806b049911fe226847ea7f7084408681ad06ea09340bc88270fef23343fb53f980fa120a1b7c7590eb606821b5c36f07720daa9fbc5db27eb17c430853f3830e17e42b953f1828e177c2a553ef87be0fa462553ed8b5e16a420e87aa834b069482181b9221506960db81bd209506860d2801f03411f1e3ad87c6a7d7230447688e10e914fa620085e921c54f9e9f3904b221606b483c53e7a7ce410c0da9038a7cf06ec0d79070a7cb04440ab46d78bb61842369c6d70c561b4a9f1c5d501824c1436582ab27c323e441ac8d510694f7e0f5811125414f7633b869ea7b70a0417553d98cda08fa29dc53b0b894f5e05380ca84bb106c20f825ca7ab10641c653d38222067a9e8c6650dad4f3e1cc8b2aa79b141c27f8d76a51b4a3417553cb8cca4b8a9e4c67900de4f1e34f93c5918223b443784768453083c01e82a304514f0e088815ca783054c1b453bf814e039a9dec0a701c54eee05380cea3a747548eb86f123a54dbe1da936f11e14e9e09f93a6a77308649dbc69704b94ed63db861489e3104c27853b381ce0a2c05382cea763112c2ed84708c2f0c9421f46158c2e16a430a53af9216215e1da886710ad4eb61c393ab920a21164758844a753112c33484710bbe151421853a78bbe10c29d2c2c905a20a2c06641ef83b207ba9d1c7a32743104c373539f8bea18429cec0a701994e6e0ef81d90199236e47788daa733029c072539784360a2c017539586ee09329c9c2d30dd14e460108642a71f1a1423bc44508ed4e3617a87a30dcd4e2e222806f08f14e2640e88dd919a23729c3c33307a94e1610c86930c854e0e37687d6a7031e84375535380e24d4a9bfc2170c85206640c937d91de1f629bdc6ed11814de643788ed0fad4dde00f802501c94dd6773834f1c294dce47b888d91d622329b8c04d08dd1c6632187830e3217129b7c90110a123ce1ff84288f9b23cc3e688ab0c051e1e2e6878688bb110c22e536d888a11d29b5c81726d323b44375367841e08a29b2c073013d4d8e13a827d04a2027a9b0c3e50f114d6e3c1935aa6bf110c32584a108b94d76374828907a94d6e38a85c4a6b30d3c326804104554d5e32584a50d3d4d561d0882311da212a9a9c289015a038a9a8d35101fe03c480353519f5603e47e4534f822205629a6c1870bf2082a069c5fb08461eb2068c0d1002a034a94cc41b2531438e8718602a6971e042fb87670f554d0e0ea840702ce07da99dc4170f021d443d987aaa6370ffc9a1530587d21b2c3c652e987be17342f290e58c0a438e216906d915e22c4431420783b6081a427c5f3109d13c61448321060513ae275859b09e1402e2ea86c52505213e3c087b50acb105c3d644418aca1f3c40742098b6216a4104416183a6180c29681e282b7056c00b8160887f11041db843e8ffb015c23547f38156033a075c08101d51fbe30287c38f2e1a3693a88a8890f0c84967413391d61ff2075c44d0ada1a54243408988421eba043c65f08d1002602f806100c60174044808701f61a34075900520ea43cc86e82f1026619c400447bd8c9a08a2004c267225e0024000825f218a1f0c883413380b6099c89782190012000412e910704be0e2c86291370c9a19d43de40eb81f6017c030805d00b611340998e191fea41b483782f10d3203ac24392f90bf2)) (q (ReplayFast.packedGroup 6 0x421c844908b091242349c7936911824d7ca2d9091211e22bc849876d212d422e04a848909724c0c845505991d641648b884c8a30f108c8c2c5fb250d45ce325869ea2e34164a2588eb2196025404e809b0912431c8b8918122de4d7c1b881a3004a508437e9186a2e312248c2917100d219dc23b93691182507c97d9172a30b025404e809b0912431c8cc9185232e4d7c1b881a3004a508437e91a0a30b025404e848920b60dc48c281a2a0b74bec82d518581361224012942120b60ddc862938f26d22304a0f88af2352469c3b691aaa0b7019c126948f0c8e20a48cd8875271d41664758095013a122425c905b22de46148bf80670c96416408881a321870dc41265059a30a19e482c505ba19642f4033905b231e192c46580eb2345416e33c80672186192ca5792e711960dc40d1811101d6416aa67c8c127b9533697a88c326ad532e0a0811ca993192434f4901807e2402a63c65508bd53160b58478a9870134a60c65f08d952fe07c90bea33319e43429198a97b0fc421853ff882a080a2cad3270b2923aea4d93ff11d552ee1ba935ea0b345fc82c918525ce460aa49ccc702e6328a9ffd49b27fe431a84ac339023923ae475906b218a524c864508ba12242248459095210e192c03388caa97311b423586690a9552de2fa8204a52f151494b549b80ee4c92a42c07711e951fe2fd820a9d133a2474585c4a8cf1fdc00852cd88324b32a2dc37506ee4252475c8eb008e512e8638ffb01e63ef2475c8eb2181508e0339484a7c719e4125535fa71e49c6a1194309ad749c421c48eba18e23ac039932527fe09c4134944a920313849af48eb920201cc86488eb1ad62cbc0dd8583207a4f8c6b6490180e64c94480544b9ff6431485e90bf254301a4950529fa53e4e3aa16c66508d9502633b92e691d750240d481c721923fec86590c5207a01a433b92e72186141c475540980e6121434890cb0dee433aa03c419071d4ffe864849321894f8e08893d303464f7e20d93198bea4a1a95ec7b7087d4ace3d88614a33f17740f549019202465c24a919ea5434e3c34282d7253f21dc415824a8fe31fc400852638ee610fa480c4ab0926466247ac68b090923ae33b847710e64da499388c10b2e4f74292864508dd05862e7816091cf01849ff48e5893a501a46bc1d927bd23560ec92a0919b0f9c93148cb8cf2526a33ec67d285922fe0309472917b01bca2d48bb87d24f8a45cc219263122c61f492b2915f1264a3f47f986ee1fe2453c061285d187e035861e8e27112c38948a580de512a451c44528111ef60379466841f083c3de41e383a6078a0fac1d503e907e60ea81f8844f083c113422d841e08b2112c20f044908ae107822a83cb074c0f2445988861162230c44308c122861cc929e83f707540fd41f783aa07da123c211048d11e6222847884970844125424984220922433c41f257921264338848902b219c40a480990ce202241fc8b1107d221e45888ae90b322c444347c990b21f223efc8590fbd20b6453882c8f8b229c3e24875914e21d2357c8d50d5d221646a88848fcf23543f3484191d62102417c8f5105d1fb647a87ec8f8323d43e0488191ea2202429c90110a5043e480810e908724044214331919a0cc244fc8cd11cd135647284d48fd723943f5471191ae1c42357c8cb0d5d189e45f8626913b22f4313487d9176189a43dc8b90c4d169e45285a690ab22842d34853913a169a41fc8a30b4d20be44f85a689ab21ec26a482d90fa13521dac85507691fb642983b4866320fc1984287905e0a1a3f5c82d050d043e3f5810e8f831fb408740118f8200423dfc7bf00211f163e280108f931f24008545983b25162a24c069289152d62ee939ea86301bca1854438936510a9fcc44d27f1097610c825ca7b3085c9ec42298ca608a29c7c06f271d4d360ed934c8ffb112c3fe44878826121a2b2c7810ac94cd62259334810f112c043526783b2499a08ec1dd02391c7e3c1871e852b086c14a47a78f021e9a3d5c7810f551eb63c087ac89b3113c26c41e983b207a20f5c1d903d507c60ec81f0847f085c11f446b889611aa238c44b08e11aee3c286ba890b1134242433d843a0cf2291c4510a4508160ed82048417076c105420383b6080a94ec3eb253911b6225846c88d3112c23453fb8d2a4fea9a5c41d2695034e3c080d2a5f3020c97c533188964cc2a0cc3c907860e3a23ac677088a506423a54b38a3615baa58c17d005d4b9e25292e6a95f192c126c6790422526412642d186ba0f52165c2cb07760b42a56c4b9264552ae03b9300a81f1294a0754a98d2a4c8a240c44d0aa61202a53c077294b1a44991532d8cea5264a0548238cee208c99693dca9471994a2952ad88324ab2a50c33f02b920ae42c882a90df16ac2b7482384221114411886f049a11e41b885530345527e2fb8088a93b10941d252e780864d5c973940e8fdf179c3f7549ba72a52669bd869ea92f192c33b93c6a81f110c325940ea92b086413c5487a582109a9e8c445290d4bee15f93d08a83020c97d453b8a8214eaa49c5591ad5524610882e30495117e221845ea91f08441265455842219e4a2a548d8cee11daa16c21128920b8ca16548b8cee50729dbc07f04320e2c9db5489806a06e404754878ab211e2a0ac2112829521633c942ea90702ac2e2548180fa) (q (ReplayFast.packedGroup 6 0x4bcc30255fd8b7616d42b955fb83f20ab6985860285530ab41d482a8abf30f9c05e81e4abef485c7cd8491245d4dce12a83928a6b1744394878f26e6145c2bf8534abeb0c3c36f91e4abe71754a9b95acabe305141b555ef8cc61b3caf6c63b0e6d57ae335823eabd3094413955e788420c163ac85f70f550c0618283c3060157960a39458ab830fd4ae053058b96558c98255e3849e0e4aac6d58d0f19571e3b395c6abc3051c2a455df849e506417f55dd8316073aaedc5f30f62576621087acabaf17749525269a4d21e52aeac83705c9574e140830d11754b8620992e0aba31edca9f55cf88260fc4ae6c7b70875572e18492bcab9317743da95c2ab4b569447b55c7831a0e42ae2c40f0bde1e5aae1c5f30c2557060a281e891ff13ec47f556f823e55baadfc5d50f19544e1409512ab7b0fb421d532181aa4c82addc85110620a9aadcc75b0f5520f6409883cab6f0fb484e55b58bb654faad9c3bb076e0ee412782ff0f360e3aad8c3f1087556be140830f055556b636585d50f1d56ae2f987b10c2556a62ea9304ab4f19ac3bd55a5911a14d2ad1c25927a956863e2889cab3f1c8494e559d88061e52acdc3e50e521e2a276c8ff0e0e168427688d0ab331b7c8055597845e0cd41b25595845e0d92ac9c6df0f2d56461998368ab1f1994237558d907e23eaac5c7e90f15562639c81630725561e2149585a54e1e32ac1c85909cd4eae1c393ab0f2956062ee92670862013c0638137005d4b7e1f292df0f1555fe2ee8430aafb02440e7557b839e4edc13d557987d6176435e878caaef05141b45575845e0d9aab9c7d10e11551e1f783212a8d55c628d8570aadf1c841b4556d8f6e185aab5c14d06d155a603d802eaa671b7c47f42b385660f5419e862d2a65559e2868614aacb13fc805556391f6221c2ff443d882e1ecc21e556181024c4247fc8ff0f2d13b644084eca03f1a3c80f555f882210daaaec5f52531556e36392b127c20a9aaacc40f0f2a49dc0fc5557a4ea1e52aaac12903c54b7e96f8358aaa7146c2a3555187860b22aa7c4170f6a10f2aa6c5a109d9552e0a98430aa9311542be9226aa8f104c21e55458bba52f2aa1c7430f2955063db953caa7f17c4309553d8bb6184a3fdc7fb037d54ee34a848290b3216447d553989b21712a9bc8f9110a13b23fdc8010ff554d6163828d0d9954ce31d86ccaa631044937552f82c61ce41c8552d849e0bf2a95c5dd25e154a62ee81eeaa4f0204992509d882210ea7bec7e710213d5684e8f7d00de01b47aa4f7da13a3df40358f56a13b017c030806321394de6030849b0d0a023c9bc8478aa4b071c9e95485897e5212a91d4f106a24d02a90c04529e221ac9b8528980f24a22a8fc6850495044e089833ca33301ec8cc551da3320bec0cc80ecaa37002404754898be61eaaa3cc07d2949503e01c81bd28f24dc23a7c03529121d3ca0754c78a5e531aa8cc03911c9545e33c869eaa2b19e49ab447f8aa611faa89c85110620aaaa34c63528d108961a78224aa0719b4a815511903208aa8d3c659234d543e2fc92868e2f1c5c19e550d91221582a85c05308d515ae2b59300a9c31934a7055098cda016423842958d720a52a83c039011d541608a8522aa070164237550185e24efaa13c395284d53fe25a9452a9fb06ac04754fb8cb24d9c14b93baa9f3197c2609452a52f015c94b4855910a2152a7bc65729c1539632f94e4a82b19fca0a54f186a253c2a7ac081265153ce32c845ca9cf1a2ca7354f18cae08aaa77c333072153b61159341a6820e82a75c52b289953a633f824aa9cf12ec9fc54e5896e11b2a71c071014e466aa70c03d053a4d9aa6fc043069e08aaa6ec06b06ea523a9e3c06f0cf2192c24793c6a9b7011424794a10455536697d88c2a9af0ccc20c8390a9ab16a42b954d387e64b1a08ec18102395346209926ea97f50bc9bd9356a9434cbc46193dca8df16cc3085467808a1964a30834f10da1f2c11554618a56117aa2ac7350a990e961a7935926820e92a26c65926ce21ac22f544ba8ce05e244dd1910ab2226c43953d18cf24db69ac864d26654cb60218443021a1fc4a3752fba65e08aa94fc07728c146ae1ba94aea3530bdc07351a7808a117c11585252941468e0309488a3431a1403782d9253d466e342806f0dda5134125519985f61a4c98a5197805e063c07151938cee4f1282cd05926d9464603693d091d723ac7fd518f882210e28c4c603230720bc455518186660d928bfc9030f2d45c61488642a12f151423850918c661b32475d0c711d60994a5f508f882a10f2846c54702b9422e20e83d4a0b7059c6985059a64e21ca80fd2d90ed54076400925ea03701aca2a501990a61ffa80bc41308752c76348930091d723ac3548b1c9fb3176c2a44b1d84ea432c82c88eb09122c7480b901900d619e4a2a8375105221d412684890c96406c25c901f27a2407258ed05911d6431c85e8fd9163a45fc3258679012a122434f932d1182462c9b4938f2606460258ec67900ca0274244945506ea1bb4460908b02c606d49ab905b0726464c2ad8b1ca11752bc8c7505b8d3e192432591910eda46527ecc48909723f648c09183114a4e3c8c59369118222bc8c4876d23193f6633c806528aa0dd44148875271e416c0798fd8a0b341647fd5089a6d24e3a82cc8eb20b2) (ReplayFast.packedGroup 6 0x55561fa9576aa370f8caaa54618066546aa26c3f32ae9468e25891a2844b0104112542f808a5132021c04328c15086029942083af019ca17410f83ae043a3e0c1d70f810cc610a8330850f084c14347eb84261faa26ac44709a920b6223882cad170c7cb4540c387ce030ab34c5ef2cd1550e20495429e170fac785550180f65402a79c04529e5547e037951eab371744acd5433894e50caa63c043298d15ae348856aaa4b01cca9255ad87d256b2aa5c5df2a95228e03688a2ad2b105498c56938fd24d82433c1db10cd5a461f881ec8587199c1614e918cd23a42a61c4c529854f6602c93d8ad1b103c93c92752d195a3e20a9604ad1b17bcb3481f70e72058c2b9568b88421b8c12992daad13172cb43c4fb0c09030e2eb80c2ad0b17d43095683a662528c1635681886207bc0539308acff05440f8567d86664f02b34c40f0f2955be1f585d910024a040f1956f253959562e8812b07d6078ab23c24f27a9550e2f59542ac5f17cc20e87aaab03440c85f90f10eda1dcc32c8eb7220243e4461963caad3174cafc552d8bde49e493a81f706f21e5277dc5d71df553ae2f38602a9bf0fdcac0547f866a3c6aa22c41b06660614a20c75b072137162f285cf0c05370e6e28dc30b89110622081f686fb49d43cb87930b460df442847f1814600ec3f853e38bda05a40fb5393863623329c8c5e90c0a1fbc45486d924f213c406a81f8a6d7180c98bc68d0f294bde2bd92b8a5cb1064a9651a78bf6108c3d55097830a106c1c64f2187920ee411782c89e370bfc18180a72ad13c2e2ec81e49df702fc0f24ef58eae5112778c42328fd0dce1b982e485870144161823e9db3198cb214ec38072192c47286770c964f7401c88c311824bd49b4845f0afe591212ec699260217e412e82069d7f00dc32688e49d7701849f14eb7a5ea4cbc8d34e9180ae425a45bc4c5116d39fe022865908bd39860398111038e068a729c6b11c171a443724de580264c8a6cfc3750499170e2e18de51b3d38067268e5d091a394a6f2d6571bca4e6a6f6c1a70395379600980472ca919f6037867c9bc71a1403786ed2726092a6f0c0450cb24d9a2e1c5c32736595a6e7c02327211d3e260942c8b873914009965500a2014c018874f0b8637b4b3e8de500c637846e781b71bc6023c3ee87d726d23a426e7c0132caa013c6e74de181ea37823eecddb036e1f7440f4de581ea37926f6c0132caa014c78545c38b86399c6f3c65b28f51d3e2e1801326561d3a6e9c1b925ed1d3e3a780132caa014402780530202374a6edc65929bd374e77a8e0b218e3b64a338f1a8e9f004ca2085c3810a399cb2b85c30912528c3a7849d09523bc49cd801300a24c5a3a7c5c32cae399c24494a31df5170e73080851ba611342e180312cd209ea2e1cdd32cae1d3c6f385c31bb6379c22696692c5e014c70045c3acae374c73f874f1bce399c2e18ded1e421be475f45c39d6e170c700ceb71bc703d46f14ded8cca53fa6f3c0132735376e73383cf078a3ca497282fc8e9f1d3cb2b80852736014413b45c381aa1be42e1474f9ba6595c722874f010603d46f6474f889a59a4028804f010658bc6e781d901a20a5c6ed805d01ea1d3c7614ddb9bb653ac6f34dcf9c0203d46e74ea3852e1b4a6f6d6470b87170c2dc85b10b7e4b946f64e7f8e0639126e9d6571d7639fc6e980312735374e9cd936b00a2013c00982971ba64cbc1078e3c9ba73a8c0ee81db0fb221c404780f50352394c33b84790aa64b940cf8dcf0356374a751c1df03b6018c030805d1d454dae0ec80d09d77595cb3f8e7f9d76018c9cd80310cee07640288e7f01a20a5c9b5567f8b8616e42d885bf01ea1be46f6939b2cfb004c972536b841e4dac23b567b8c961172453c685114d3a466ed94491d2159e625a942cacef12d49984f298d621a443744efb9df6129c79452ffa5fe1e32b3ac69305e650dab39c18d0395524e171949317cd59c60ee81df0c7a18fc017566f8d1e1ba2b36c1b911c959ae94a9366acd307740ef8219010600bab33c2f701d159962f781f8acc717641f5878cacc349ec215565f906a21823f8c7f1026959763ac856eacb7126c45e5659836615649bc5657acaa39146de80f101f6375c0388d9eacab39146de80f125ca375ab29c665009a130c2364535825a14d2b28c049039550d63589434ac9f18bc31e86d0ac9b1aa4994564b8cb61b3ab08c0552c213c2eb258491094e3c2ab25cef109363bdab24c395118e45cab23c6f91c894c5e98b8276ac8b018c23c56438d624e12b20c217043209d2b1fc44b089a133ab1ec6750d3d58ee11c82c6ac73018cb1bc1bd011d58d61a8837713e558ce31986d48f971f2c313562dac5a08a2b18c4e509521172b16c81f072a546a751cde52c5a3a8ab17c1df03b658b617d80ecabf717a4afd562b8986130413b5629880210aa061c0c303c9589e127827aac4b11442268570ac4719943318546ac4317e43b081990ae5587e1fe838308565876422885eac371e1435b85c4ac33177c05780a70b8a0efc0f754558b9e55520aac15528a9585e0c88197005d58562f381d30b9e20bab09c51b0a9158461b195eaac1f106c2fc8199040d58362f285e71ac1582e2e795f8ac13106c0c28202ac0f17e40c38204ac0b17e40c38206ac07173cafc92f30c0558062e795f92bff)))) (q (q (ReplayFast.packedGroup 6 0x4a041ef95bf0da6576463e86c723911d5e1ef831d0b761d6cb75842d10ba4a043b6877110b649e4117836b0eae027413c93b7039d1d5eadf87590eae1e7c3ad87710eb21e7445c89d104f122e69db88b900f63bc2b38c8b900f646122ddc31d07be5b24b3896eb085a217494095bf0b761ebc1e096f9064e5b7ab7cc3df2dd610b442e9281289a1c8439a96ff0f155b7e18e96de8b775b242dd5671ad920f7c20e85bb0f5d560618e83df0f8e5bac216885d25021aa4b38877e8b77178cb6e85ba93db05044f694578c52515a958c241268d27b66c78d0702824ac43d1879b0f02560418e92e313da1aa41ef96eb085a217494097270ef54fae8cc88b900fe082a4f6c327063a12241b88333071e086434986a913da4faab55c3df28da23f4432931b188a5aac66053eba1fe440487c870d0cea4facae3546dab7e31f495796f893db0f7c397972711fa219498d8c4513da1b1c55e86431cce2dfc35c946cab031e8c3cd8781063a560435483df063a5bac216885d25025c4e3bd96718e421cd4b1fd7010f1556061f9833307220e3c03f822f289a1aa41b287350e5e3b64b1f8265038e560276cc69304323b64321828d07aa0b3c0279670ab030444354848904fa026c0ac81d907aa4e5c2259580ad7b09fc1ea52b1a56218bcb5e55d987be5b0c1ce8d2aa5631aa43bf877d0eb21a3c39a9712a49345a48ad86f122c505069248d8f1a0e4ac40a097308eaf3094b8b93e32d8505060a08756a2e30f241dd83cf22e11d5e18e83df0eb65bdcb8e45bba4fa30b20a0d5d90eb61d5c3b8876d0f3a527c0a08421046e0dac55985baadf7143c2684ab387920eec1b345bb8b764c0455950ad81be00ba559c50f09a2274673082068283076caec92b108421e04b8d877113a20274b1f814093a31d6ca4f8141004600b431e89d11466251c55981a30d9e1b1c1ce816b2159050636981408b770384128830682833bd414887570ee21db4a4f86bb2e2616ec2d696fb0282152ab98c31d08420f7cb64972f2dee10b442e92812e4e5c8269ccb1f1a7205a460457278e421cd4b93572f86665c8aaecd2b1153a5764b5ec6310c561cccb5e572d8ba21e32aecc4210f521f1c06996f7153a57642dc85b5063a0f7c3c0971b085a3bd442e82910d764a0435e87892e571c84b94c6a90efd1c7e19b871eae4f1e243c586c70ba23222924cd8f2492341ab92c3fd08595c8e127838eae431aa43bd571f98c60e7457b571b939e4b2455e83f512ed492636c92b1063a0f7c36992490f364f348058c7d0d8e4a0c2e88d7d0d524d22924c50f063a0f7c9e6900b24925c363638c7ca6ff1c8439a878b253a17445e152b1a6fe4ac4b8686290cca196ca4f850f29555c369bf92b10d9a18cc35996cb2e361af4b868781255a5bdc1ef831d2e3b10b442e92812b7e35dab8dd49f0f02076c2fd96c90eda1dc428794ab2e2614ecb8cc22f06d5527e3ac949eae2f56fc6c05715863e0b22958c31f25615bee21096c90ee21d5c3ac8ef50d76135c28796fb005e03848c257138a1e52acb7d8470ae2356fc612570f866a00bab86c31f0b8555ceab98860ae170c7cb84c31d22054dfe37086e308421e04b65879b26fd5c16331865b0ef54dfe28783f3153a5c143b986a52e0616fc1e5871f26fe0d9ab82d7052e065c1e399877aae0b4f3472b56cb8a1e5b2ab81c3f325564b2419b8642ae031754b7fc5d11af90dee172837b03e95bf612880e106015beea558013009a4c0426856f99afa56a4644476587ea076419984210f021d943b19170ade710c4b7981eea2e34b248b883d4adef10041fe8c08adeb0c4418b8c44add70ffcb7556f3809e033ab78c1ef0862013c9dd56efa58210bab76c3172d554d469a88fc121ea03cc7ff56eb87fa32a2b74c0fd1f815b9e19b83d4adcb03740fc56e382e607d2b50d6a106d95b861ea92c9051a190ab6fc0e91ffe5b7666480dd18595b6e103928700f2039ab6bd3b32dae01f426856d9a4f6109ab6bc07127655b560298470ada700940d156d18a1e451ab67c6c522c552ae26994ab09915b361939102ad974f348a356c98bf6108c3d756c78d8e43ea957c5d1255d5b160a981f0ad8756fc59c56c18dc6190ab5fc31126355a062ef9680ad3f1b2cb4f56bd8efe1de43528ef4ad77219421556b9a53a047c390854cad6f4a54a4756b58bda07e23a4c749113e21f2b59c0d5250d5ac606e816703e95abe18f9102ad5b2af45e556ab87be56a445d88fd075e219421656a982c6072aaa5c3f52a955a9e0b996a58bda07daadfc6c52b7d5a8e0a6854cabf31764afc52b1845e0a249364abda562176496a95f88d6b0f7c55e8abb0e6a1ccc397875f1b2a23ec47e880710ca4c6c2168cd507f610041fe8c391a7a076c199825b0f0a1ad495683d519220fd4ab48bca84b7190c3aa825b071d5a861e482cead370d6c167475f8e421cd4b4d878a8eab1d543af8642ad3f0304155569d906e216ab4dc5d11b295a661fa8430ad2f08bc13e555b87d6556aa5fc679297d3b0e2478ec29ba7129c6e9561983b25862b1bc0612c6d58e624d9638ac5b00f4b16551d80fe5472a6dc65929b552be25294aea92f123ca4b567d8e6a59f2af0c66908d1564e2069592a5ef179497b425d81060972ae3c6492c7955de20e95c68a6b0f9429a55758a365782aacc5ef2ab1) (q (ReplayFast.packedGroup 6 0x1e3260ecd2119765ac460e41c3863a070aa8ec3332eca4ab43c197a6a6ff0ff41ce842a8387070c9bf82090386100c3c897af10ba1ee410483df222e5dcc5d554d3908620dc943820701aa058c17283b307054dfe199840307be10b442e928126fe51320e1cd8f03861e0421094d306664ab4bb685b90eb60224179838ea9a7070c3c084212e8e0824a8e96f72f5e2174a698bab063e43baa69c3df29a5547621082d30bf6219c10392870346037c2a9949f0eb2547417b910121ae43bc1bb874b0d0623a441582489db317ec211967083870fcc10497b30f02070c11797b506661d6c20e9765289a0d941c8838f0e6a1cbc088807f02b2067c00d85f71db21ebabdac75704125ebc42d885d24f20f7cbb98ad116fe2e5cb588b5eaf672f2c66a83df2ee6217498d41c3845e076c10483f30f0217ec211820725925ec40e183330eb60f54bb2944d06ca5b241c7828d0e6a1cbc3498643003605620e1c3f3045e082421185fb040e5ec494380792dd65ebc0d1875903855ec619a811106c9070e2fd8423040e058c94381c32d915ebe217842d07ba2eaa0e1c20910ba070c5d593eb87ba5dca5d5cad1073a2e5a0e1c85f02662174104833f07be0504bb9947927d62b445d59107023e070c24d81beaf5b0f7c3c557ab8ece1ebabd4c6df0dd645a2ba8d7510f255e9e19992ad08321e1412d57a5830e072abd1c735029a0daab81c6e30dc25c0abd0c733046e0daa6c0c4ff1b015e7e3798106af3b5b7c77d579b817a3f02bccc23506c95e5e11a836aaf2b087c1b35793817e4982bc8c2850dba0baabc6c24101aa0b921bdc0dd06f55d8e1ee8efa9173174c0f247659cf24b22104c3df11720c74bb1820906661064aaa87210eca100c216885b10ba093c93a9281071e1e2c39c85990f291d96bb18209066655541fa814506ca19ac45c8419153a093c1c787651b1d5abe39c877884135d8cb5788b9063a0f7cbc681450412025c0e8578dadee10b442e9281190a56a46bb5763af1a0cccb57831d11720f7c1279647212e058c0c6978f080210b442d885d24f220040fb85ed2ec55e3e5ed8abd16bd5cfe1ef84012e7d5e36b57831d07be5e34bc583fd2e7d5e36b578c84af172af45cb52a3ad76242a104c3f5083e570495193bb04115e260c5847d0ae951fe1e083c928fd5e1e0b1838caf0b59a4bc1d27703ed54beb34952f03ed5e0640083172efd5d8ebb18bc6aeff21742165775843a5c3abaac3f3063e5d52b57c31d2eea1e443dc96af11714c86ae293212cc95db6723976ca9a70c7ca695775863a0cfc0a085132eea5df69e690f4aef74b54785577982c60e42bbbd5bf1769534e94088010bb23c2c3c680b30d7a534abbac31f11715db672292ac917322e43dc831d2eda5b32bb9d28110024aa494e96b3823e5acabb6c8b9063a0f7cbb98403085a217494083f30f725db4ae092a322060adc2e397312be15db6bb9831d07be100c216885d25024dfc400976caee722e46c75771828a5652bb7c785051a0f52bb2c3f304761ccc1b3437b83aa49e441b837b10a15b962f796e4aebb0df417354b1830652c2baac22f2eb922e645c9755066655dc20e831d0f020f7cb8d8757085a216c42e927910664a04bb281d907ea0514aaa83d506ca1c8413f821f0f16171c2cc81f101665dac15281f901ba3112bb5c8b117b55d96bb2975eaeab5bac45c831d07be10b442e92812eaa552ca36575591725d52bafcc45157a2dfabacc6c705020a9abaad6eb063a0f7cb9fd75f085922e645c973f2dba0c74b9f83332aee1d5c1f983df085a216c42e9279250255bcbac95552eaa5cc2bacd75916fd5d0eadf8cc0ae732d7c06e8b7e917322e4b9c96eb063a0f7c216976b27d55ce60a296dd2dd60c741ef842d10b6217493c92812eaa1e2cb59c7212e3122e62fd84232d6622e29f5d6eb063a0f7cbb7842c9173108c2fd831d11724fac36c96eb067e1e440a083df2e7232ec282842d10c21f9c3e881090e12021434e974293a35b7c95448b9884617ecb6480d311721dc43b6875913a15ce621185fb063a5ce4bb8931b2ed7047c1ef885d10025daabb8c31d084617ecb9c931b2edf217494083df26fe5c624e8c22f04f227441b5576dae32047cbb5d2a917795a761ff82ed2d3a4c6abafc85d10025d7abb4c23b0e660daabb2c85b10ba49e44009764ae7f0fcc199973eaecf4b0c4085765aec25d64ba09763abf23232bb0cbdb2bf22d7abafcc852bf22ef2baec36506d63c8439086bd0f115d6e93d81f6aeb32d7cba08bc6aeaf146c9f857558b3217540fc8c24aea717643c6575187660b7c1c2574f881607e2ba6c80d2e971744ba4d2810f195d1e0ee833525555cf62ec83eb2e7a078ab83c6a52e0d42b607090acae8b08e40a4836aae8708bc13c574181ba102cb5a573f883a1e040ed9097030a0f54778828b00f6039ab9ed2d525395cee07496dd20015ce6b8e95c0ae6f2e5c77d8d2aae6b2dfc77d8cc0ae670abc1b357318e421e2ab8ed287014e5b6ab8dc5fb25315bfe09e814f005d5be693d81f4adbf4b042165581a4f610b2abdc85d085d4f061fa93c0a39349ec0fc49ed805203923cec09d02c607323abc3ff08022fb22ddd617040d05060a08d071b1e27b4ac085bb0ee21d5c193879d013a55ea3ced5810eae0c9c2dd875b063a0f7cb75842d10ba) (ReplayFast.packedGroup 6 0x5d7c1fa97d1107a57541f48439061a0a041b98c390d8e1b7c35a82e7106223c4bb597f90f190b9ebf59275106e5d743c982e72c7e1ce495846b58dbe0a041f483c108220d9c604821f2eba20c4bac4373aebe0fd4be895d5303210e4bf586b5018a0dcc41e4439818a5d7c1fa97d1107a0fa4aea981917da2c1c66a85ef0d8e4f0421c974d195233449a1880d25021e342e385d1199a5ff60a99284ae9b0cccbc2825f06cd4f061e08411278232a4666974d26855756baf83f51ace5752bfcc0b30ba25b1461855d5aebe0fd4be880c5107a57545f68c39061a0a04bf583e90d8e1b7cc0b88f111f220dc41a87d105d65ff4bb555d5b03a0314baf83f52fa220f4390982106e70dcc21d53bd87d20374140830d03f207d42cc81630d8e5f143c782412baa23c21b9d7d12fd61044bfc80dd05020c340ea81a907d258fc0b38373200241c403c93bd262207a2c10ccd507d217bc20786c70f1223c493c92752eda07dcb348ca9303f058c39c9474b03b5d7c1fa97d1087e607458397eb0d696076baf83f5028a56f41e0836504d6074241ec83d1889606e40983b48553030436582a8b03355541e095bcb02f1c843c785d10e6a30c298ac27504fa01d498a57f9adca5ac469e4f7d85025fe2081cf7d020560560248158b0270c441868c6eb0231a9c13c57fbaff61e32bffc6c71062233cbff575d881a20dcbae579782925e5abafd75f17795686201842c8487091412195a0b01f01e40ce5751880a49d4421975110a15fc63d981c0aebf5d7cbf98281017a0c54bf8575f818a5d7ac06c41730171eccade5809a54e10b2c03c7b922056016953929caf4f0cccbd3580389be53cac00c415250d31ce0468c72afff22c4bfec0f30e0d5fee2cc8796aff30fa4ad693e12d3d5fde2fc819904155fd6202840d1a790dee93c837b2dca34f2a3ac33328e95fce0628c84afe357e44028835116120f664895d917b52046bc296e5048220f21b9c80d10221fb441d8372afdf105493757edaf16318abe0c8092f815fae205840d187120f641e82e4afd316f42d78548afcf4b04215571585125c52276c4ff062a103436f84ecafcb44ec8a1852922355f6e2e997da91730f7445c57e3a77a004c9ce57e181aa041abefc2091aa95f762e983dd2fb704ac0f157d9a4f65b92bebc07100ea0bf235ac6b5160d5f561f982392f695f4e31b863d0dc93dee1f982391ef55f4620a843aaf971a4c37357858bde103c199838f2f8a482e39c81632f0916d62da80c701610316062920b2f96104c6aa57cf87d63beabe5c0c52f963552be6c3eb25515f2e905841107860f041f983252f9608bca2682c90cc610fc3b9827d00ea424498a471fabb22d7a28fc51f0ea61cbc38f57cb864a482c1e0822f289a498c13a44418a2e1102bc1c40f0bde5e0cae257c9a1da0ddc88b57c7891e3e42158c40f05615f16199838caf87115490a57c191fa1e3abdfc20700f24a1abdec3f3029e03240f457bb91e249d4aa157b9a1ae3ffc17190fcaef30b648b3577380e60672905c0c524160fcc21b8d54aeab011c04f5717802a038ab89c071277d58feb1f8ca88d6b2b9c35a8b48ae07148c2e2570190262424b3456c3acd20e0486c4cd19952334466a8bed2ce317b4207954302e65e0ab1fcc091a7a576620586b48ff70fac3fd92a886b70d6c1ea54a190861ffa9d9d437276551fe03d807f1fe94d8e19992778eb60e3a905c0c5064a35528ffc6a904f146de03981a29f0b0facbb94f838a0a1f940844f7b808e0b1a6b3c41708750ac614482fd25b6035436c82b12cc932ee2098c1d864a49ba40dc4890d3d1f8613e827500ea4ee23afc04906d51ad636f96e5056349dcae240c5884a03120e1c4212e0507063ad91a6818b070420180c507be070c15888fd0b17219495b42b1863e08bc14483f32eaa054cb8041c184120cfc0a080c50512070c0ec83f3045e0c7c16492bf01924d8c32d86cd0f0a18f431f86b128fe4aaca268421063a1ad20dfc5eb2b2503161ef81bf063a100c216885d2502216c93a81c307e608bc0628333289a0d9439081530f1616642e887970dbe3332062c20903860f7c0df831d080610b442e92810f221ee4b6182b1045e0f7c18e8403085a21843f3885d2502078414b833f231a0704062808d1ad903168e68f8504e2099490591b70c9a19e4113881b265e1f84461869f2b7e14140858109007a028c06241c1a31a122435481c104f2482c97c864d23fe528411341c1891247341388265241646dc32686792666089a0dfc1c307e6082419f8141045e06fc199944d06ca047c0a9831d07be3e0c47b88fd02662194b5f842d160e335465d8ccd07f602342c5875b2ef207020dfc209063a0f7cb7581bf085a217494082b1ab7e57620dfc31d21de5bac18e83df084e217c099885d2502216c421927904120cfc0a081c32d8606fc04695bf1acd06fe11782b12d863dec3af81bf18390ac61f982b115665b147c1c7212c7d1d7e3dc875f1f0a09c43bf4c1d983a144c2829108837f1e040ec83f30bf6108cb3881bf07a93deeadf8d2a837f08bcb8982711f0a3dec3b9877106d63e0c08f8381037d5c4e19497130e721d641c3816b2e2d5ede20f92aaae030b2435e97010f195ed606482c6a57315fc95c57b38ec25e9e0cc8390ad8b177cb62576d8bde4d0a690c5d509c6))) (q (ReplayFast.packedGroup 6 0x615406291172f52326c583839f196961766c786df1991616e02380ccb0b31b1427658578c521b9ac2ad8512fb1614e20a8436b0a30c9420a92ceb09f05ac9d6584d86720e42c25c129255161261a5929cb08f205c376951eb08b1d0c45047d38fa610bac21c49b0d0a239a6a1c5051a8560be13a982f04f5610620185ef24fa10b406a885b24f249d40fb96692b8a058c39c86d9259960fe06982f7230d5eae20e97aaafef1a2c32157f588365fda1a3d7f51952102466a42a5868e0a92c1ec6a904f55d26b5f927d10ba1664ba4583b883a1d6cc1cc7b30f5560de3909284ad8b3c2c07896c4b06b0e6c1cf8d1ab0330facc0c58338672591ac18c3d5052b0be414a5273849e0c8c20a9272b05f012caf553ad88121d0c9d69542b05b0c8c21f47c9824604bc3e4582b90ae23f43c4582984b20bf2176c28925a6240c406932085d30bb41d782e8b04f0fac2ec81d3101a204c940878d253a1af41a582cd04fe0ed2c12c0dd2e825b940fc81f51b2e178c0b18d950ec25042c0dc7210ef16066400928125520d4c94e561dac3a2282c0bc7310e5a2eaab0ed61d084d604e1aa929cafe70f8c2e9813103c55fb642e97df87fa10aa969c3eb0bb2200494092d2a643103c99057c18092055abc7d7cf25aa56fab53c4072d4d4b4e78592d30f195e2e1a580b30d7a214413f82ccaec31a243b5574b9002078ab9fc0c51a0d5c9e03880e6ad830314aec8d0ead5b1cc432156658bb20facbe08f0aaaaf12f42b8546d804e006406652af88a2112c2a34c7381ee3d82637c3db054d2eae37096c095cf0f6c155483d80260562177c30305fe01ec9cc42e7803a004c06742098bde103c0fb4195881e5992062c2e70412031419f981b05de5e640ca8791230e2eac0a08511107a43d445dc5051ad920f620f82f126c50656062981b05ce0bbc1998209032a583c20f81db0f7239e41279647071e063c39c8c851aaa20f41fa88bb25920f541478a9d005d20f6bcc96ad302e31bc20185eb2aad0bbec0d82e70412107c0ed8ae70f0217ec8c38867040e5f7cbf9981907ea20f417782f707aa527c19a81a29757606c6aa4ae7b0361ee488b97df088120f6c0d8441303643bc18b8d54888334cc6aa839d1681082617382090832110412793628883363c10482e708322b9c062824f17560f7c3dc8e791cee5e641999785107a56845ed83f510ba1b1c434883322c608f42204bab982e5e146b1483d97562f6c60b976107d220f25d5cbab2a5e31be1f487ff10b657e4ad08ba4975731bc64883df080210b4a97885a95cf082417383232a6120f696095a0841303145d597990412318c68d83e92dee1b1cbf6842d2a962174ba58d36841303145d59799255e08241f4883d2a9631cc60b8ae718625bdc1ce86c70ba2561a639c83d2a9608241f480c517565e642038d55085a2174940946c907b03145d597992f1e5cfc6aa4209a55e2eac1048791018a0cfc6378141107a2bdc5ed8c7302ce3d8c838940326c94abe5d597de90b313ac42c95a897570b9c104842130150826104981b1756302460b8ae7073a1ee488b4babb036082406287b93026445c41e8bab1a7a5e2cb938d1a9757031441e97991756552c9578d63073a2d22957c40707d254b442d88f12b424abc6ad4bab907a2eacb565823a62210c25d5c4072a5a1ffcafc8bab17496086215927b2ed960761f692e084130314c0d820918de353436587b90da6458ac0dd81907ea4b841735819818a5f62c0bcbc7157a3232c09d799300d5ffe478929cae4f318c36383df0612100cad0885b10ba49d494097270f1a16642e887951a6e1ce40a9877704da0daabfec3fd084d5fe6330865d06d55f666428abd17795eceb538d8aad5b5ab46484c7398e62bdabccc31d063631baad1c16b02ce30d23c7c6c70f1d06560ca95a2af2b1ee48e6423d8cc61b3a0a7c14f047a0daabb5c07f06015d7e9518796aebb086c10c82fe91630fa418d86c711624f869f08788ae9b01c49cc571f8cce1b3ab7ac3330e661cbc12d48698f0a21a2b73c195031e00bab66d52504e55b16b32880d10264a04484878d0dea5712b55c7832dcd0146027805106d559f60279798ac7f108cb8e53bd8026039a14ac0ad052922ee1fa814f2f3120f6b8f8c6e90770f6c216437384820e32173c2e7018a0dcc18a975f2a9620ec14088bb2d56353241dc0c5062a31bc1ef931b10ba4a04adf8c7c86e75d7c0628c450636552c17396ab19690b9e17387b306e50b9e1b9975f07ea0b9c3dc8415086e0c2466497f3050222ec6bb48118d8e1b7c79f437b88365eca175c7350bbe5ff2173c3732ebe0fd406287b9107a332418697eb07d20bac19984112cfa0b9c61c8d950d8e17443c688f111f249e441a93bd2eb21c84bca42e785d60fa414097eb061a204461886c70dbe174417388f10f190baebaf963f05025fac18683f507d20bac61c837b0d8e20c447895af0f1a02cc2e896c51b290bae1f48281061a1b1c36f975d2ffe23c4175878d10761664483959290230374408552f8bde103ca9755d5ab524f84154552fa4f249d4a9755b9883a56e29e0c3650cd60da2958c08103451e3e1f482ab27c21e3a6b3d81b2dc90dce06283732d9a3346b7a981319691ad6bec95a086e75d7c1fa8d6706e511061b383d5043e09fc15344398bda15fc2204373818a) (q (ReplayFast.packedGroup 6 0x350c47888f910a21f4413f8b3907aa1c5c012801f01ce46126a1c12307c65d4c94e86c30d7e1c84392835306aa090c3bd826d22dd250e402880110121f4442e88fd253a1c844a18b398ef61a743548d430e111fee1f183090e721fec77d8f0b255202cc08f97371a9a5bac19583e303a60c24216885b10ba210c4289281114209fcba981630d7a073413582ce8ff70f8c400885d0ff632d44a1d6eb08591fee98d87cba31a35321abc18f0bf6108c18495492fb20a5c8c397bf040e03540b1975f2d921b6459c824587c61ffc4018801101220dc420885d11fa250cb629753253a60d4094925b06561c9c39287fb06ae32d45288a55006e0ba435f9367048a1f2abafc16307c6074c21181db06121e0439c87590346045c1ea827f2ebe0f8c0e98efb25523534b75842d10b62174428928130915d7e3ff8801100e210c42e96c5065622841da840519695b16654931b1a35095606282552d83463467f4255831e5f643ad96c92d820614778839304aa095c12f93b2ad83063caa4875b2d921b641b883090f22461c06a8749303221744a1918d073e35324a1cb0726362caa3a4c5d907c64454b60951b160e2cac4a1894507fe5afcb4e885b10ba1a0c41b92812f225d4c94e86c30e4a1d22b60c3e30ffe2004404883710ba23f42179753253a32d45288a550d861afc39282e90d061d22abdc3ef064210f21c3c39b070d55260c797d92a5b0fbc192843ca79f1af4165530f8ece50428c6c3eb2f1d2b460278156831f063c6c743478e3a148419e418fafb20d1c8c6818f15a14b661cc8d32a497103cc105245b06a4f3a729c33b071d2b4618f80c50f72601c88b8ad11ca6103c7f3957b073254b45d287ff07d61764b624fe7863e093c20c82b09ca70c7460b4ad1863a33b2519c31f049e106496d4a1188065d7a220c4bd013d0b161958a10858315242a5873108d90ace7858b8c831f0d1cbec831f231a0acc3dc83b9083e0a241628231031e55ec20482c1261e0bf436c825304c64b6456842c1868e5f648c682b307720b14118818f05820d1cbec831f22fe08c420f92db2fa64b6469980df0f7243b488b97c906ea45b4842868f2c2e1daa160c2c10f720bec1319248831f0c7c8bf841f0512093c972964725b65f4c0c790ac858b5f641a3918d05660b1418f841f05120b2c51997d9068e463415983b9063e0b1416595490f72107c169844125b61ac472986e50d46440c8768fd721aa456c89c984729c11106bec831f05f63f9c92284409fcf1aa4134851111763f9a922c27d013a144445d91db24961be492244418882445aaa4c31f22fe107c127838f25b65f4c96b86b10ea90b161629548a2ff107c31c863f0dca5d72568c7b915a24d343b5877c95a303148819117250e2b442fc831d22fd587e18e9564aaf703146708b971a360c74c3255498f720c7cc2586a90a2222ec8a354638bb26182817d46304e53f9e8ed8fe701f63e72793c7432a9128461cc961e856746341598a1094674c3c17e86b104a61b92508c7b92fb20d1c144831f058e08cc963841f0a1e4f343668fe723b61ac407d8f2725b50acebec8347231a5b041a397d9063e031415989791422295c51992d307320c74abd42b38f720d1c20f97d9063e0a2406282b3261e0bf428793cd25b24b5c81791db2c8603d4b8a8f2784c23e72159c41f03b64e7428793cd002e08c479382b32e29612e8ad91030dfe458ab60c41f063e0a2412792e525b6037c54e9837258e0b1c3588217046608c4b605837863e0a24972824f273a08c40238272b04f18e431f86e4afd7009400b80ccaf3b00940665735858e616c13956c18eaa5b9caf15321a4f249d499052df8e52174409692dea31b0d1c24397d896730f8c77d984b16711c7e1f1984b163d1ad61cd8356868f363c66483470e3e1d5c0628311231a2e345fd83dd0d69463638f8311068e1d5c1ec918d0d6a2d7a8c6c75707b20c4421287b9085a61ac42e471f9b1e0d1c062871f17f65b0464d471f868e5f64664918d0e3e0c941f783e32fd65e7478592a90166609cb9a579d8ffe49e4b9ad6e518594636aec8c1682f70fbc192955e82ef0f74bce400782f6001c0bb4347b0aa0314c2f8347231a2dfc64d8ca9196a0f741cc842b10ba2004b9a5795a5524a7408f9836a31b617cc2a80c530d22f2c69e8d0f1ac60e643dc83dd068e0c44213885d10024aa49409795253a1c841aa877f04da4632c34d8550f7261a4c2f8311068e2ef41ee842d10b6217493a9281253a1b7c39096af0f25606e94e8739303561b61f295beb0d703146839819222d61a6c2a8d54b0cf5fcc96a959ab0c717e4a084d91837e3642c2fd85f1b1d5e56188979530c65afac2fd8550f72617ac30c39f2fce546a8bfcced1abe60642f5917e95a32e345d2839f15a1617ec2f9860ad776064b5d586587c64734c3195a0b0c36154062986116fe326c65a83e3063a5684bca9863b0322172c30c3150dbe1bac8f5585fb0aa031418487b930be2f2c66a8d0f1ac60f942ec931b10ba200494098192552546c94e811f16920d540c29860b0bf61543dc985f30aa1ee418480c5030a61945bf8c9b196a0f8c201842d10ba200494098192552618c94e5865818a341cc2a9865177a0f8c184981910ba56846aa5865b0aa1ee436f86eb2419618e08f835530c3463413581ccb0bf) (ReplayFast.packedGroup 6 0x421238fc38907a90cee17c833a8ad75abcc07433b81d25b743d74141960e1d6c38f95e30f8e56e40a082f926964fb420e82f326c60e3c08b821d07720cec52b81890ad610c40f695250efa1de435486a72bc2144445d8bab223644ac7b4849114dd295e37186e1033e10c401180131b9e057435398170eed1c7e17c8b072dba1f1cb3387ae85f32c1c21185fb040e461c0a08a571786034c8d381d90f02461438f97990dc20be41fb92c907aa0e2408b97bd1e42587431786cca30b295c881423184625ed252bd6ef06122c1c06986d9084617ec0a087812b464a64ad98207307e3b641fb96fd14ae4eca543c0c9028607a252bca87230a295a9d9d83f084617ec103918701a6469cb7293b30711568e58384230bf605043c095a32f7e081cb7e81c18846070418281a2adfb0fdc0ec811702220aec0f4535f89124d7aad1d6ef2b662c1a1c4c3892b45250e1fe8942addf0504b75c3f12fa14ece8d380d30d1e17ec21197bf230e0fcc11793b2adcb108c0ed878125925dbc1ea961d1dea0abc04b9810ad8b3f047b080ef1ffd5b06023939ca77b00549de56b1802a004c07256af804a007c071569d9b9e00a4071568b843a00ac010819f072d59fe01380e4ac3b42b4b3755b3b07e0c9aad1c1170e371c6c19e5549b07e10faa69c6630e6d51de0bf9832916b22d4aa1544b87be0e64acd92a711e54d8639a956a8b7717e42dd52db808e0722176c3ef08260c8417652a9ab36361a922c5df07ee0324b3f520b881a5b926c8c3ef21390d661f0829906a20d04c1542ab8ec2067a141c3d906b102de14180b705552c1e5838d8e8e0b19e433f8704960f364458380c5222e4b6468351c787b20f6c62b4d91818a341c58381411b22109488b831d049e0f641cf9841300e0c7c20183d9085a2174940885b24ea566c8e38bdb0d8e1e349b085990e425abcace51c7968209141dc81ed1b0d47160c281caa11f0844a3b82489b233644583831d018a445c8478c9b073232a2847c0c50dbe423c67f918587be5592847c3d9073255946954d91960e109418e9807222e2c1c0a080c5211e3644bd48c9a9b231094193831d08060f64216885b10ba49e49408d912b365c44c1297429b2349d4b07930d2b363644666508f818a341c1cf8b40a0870f7c3c647198d2a1c626a1c407081e34f267ac28107c21fb25e1c3f1211d2e5e314866726292dfe00a802502b92ce6375869a960f251c6aa4a558832093c20785ef2c8e482c1c749478c2e251a1a4c8330fda0d2415349ed85020fa441987ed06825d624bcd2d728f5251e369916306af1b14b86418f873e5bbca8d4141afb2063caa4814106ae27b418f8d55063a34ccb9f839921dd1f2ead18b4086af0314683818f02825f64aa4835714aa461c17d87cb018a251c18f831d25b243ba4a3d18701be10842fd8207030a2c1c00d8979128e4f94094839f20852c1e21081db0f020c7cad992c905125b9c118973494ab1f2c1ef831f0bf65a2c210949f2dfa28cc96d930104825cfc52a820702c60b148c68d2a94ab2e5c5e3831d07320b148e3855923891f2e3e58ba494a304a48214a0b87325b624f6c31f08420a2412792e514661d6c1c78393043a01e44f68a0a941f1b645194a0b863e1084144824f25ca0e3c1c983b9067601e45d59399128b08cc1634357afb20504b858356848b093c84b4141848a55240a08b7f174a5afc42e928107ae5dda122c0c51a0e0914bec814106ae1d5c1eb831d128909160628d07031e17ec12292992fb205041eb95490f960c74b758945885a21744009281303243bc15a8839a1821d26c0992a8848b05041db83b92a92063c3a49549048a1c7e18e8315196909161db818f0bf6081c0b1918701aa5f641eb9549052e0914b7597af10ba2004940871f1e160b1405a80b9042217649549753253a618409186c30d7e1c94583894504850916103816303a632d468d8b2b0bb20cac20292452a361ffc122885105be534a3a4c371230e03543c8875b2d920e3c36c824110720c743a44839996a0c5441c474990721d24b4e839f160d20e665a82e90e92606441c4943873258720a0cbbd06ae0504bec80c51a0e250c8c68cc092870c441ff83dd085a2174940880110b6074c78592a9253a5e2cba947fb858e1ac433386cc8f5f4f34287900686e7009c01080e285cb0ecc194837305c90956012801f01cd05061849549031e031412a8141171a2e945af97390eae0f7c216927d10b621742f185ed24f24a045e381f52b36058c5e182b38eb250420a0c2b32a920954184818f0f2203141f587af17f6326c6768ce101ba102c0a08cf5085a141442d885d10c249e440087e72d6207d495481091626058c08f808503910ace1b88255061255240c78791018a0fac3d78a0b141e2fec64d8ced01ba102c0a08cf5085a49f4282885b10ba21842f6927910021f9c0fa82b325520424086805f016a02e40d5944a8f5f0fac12a830906ae1d5c216885d30325cea38bc75b0f5d0d5eaa48d5484ab0c24aa4825516fe2e941ef83ff085a2174940977684ab0314b6097d9031e552412a83e303a60c2406283570ff65b2436c89431e164aa405980b501721c5cb75842d10b621749409753253a1af4390834b10a209fc167826d0ef51c5eb6486d907c63b640e984230f02076c1848cb514a2295468d84050656))))) (q (q (q (ReplayFast.packedGroup 6 0x1054103462187e64aacbb786e880071dc4001862104d243b2310c77126aa212c7ce98bf000618843fa82672386129c7bf484bb17e630c7cb47f58ee24d5400198bf1f3a1884a738f77094e3e8c07a91dc8c4346f47c7921304ce539c8e780f52051000e3b8935522521dc49aa848900064fec286923080071dc43b798bb26aa000c3fa84a7109618841378f7690971dc43b798bb26aa000c3fa848d094e48dc92698b51f4918863b8876f31764d5400187f5091a14a4310919d216e0d4442646218ee21dbcc5d935500061fd42948655094e212c022835129e2213440b881d21723d6c37688dd29ce09c43958ff9214e18840eb484b8ee2122434484831ef11fd6244850d247d000e24484f31f3a48c4137827104d252149fd855311b6000c9149251234a477485d804506ea01aca7888170dda5054123924f05ae51e48194003893e48ac8ca91f72166212c1ba806b036a1fd4001952291b746f424f91c2909b06d41ba83a110962134376861e909b213442588db0dda62da9aac48929824d5424486891bc94d56a6193550ee2454c24d9138a6ab1dc47bb5235a6aa50c2918d8b92462484c24f9234b187484c25392349f4740cc25390289f3b630c7c78fa3093e3e72c61d8c3095a129c91058c3a452128c91f58c1806e548ac5fd8bf1f46124491458bf891a126c7c758b9b17248a4245923eb17311cc24998b8a33b46748d258bd8ec20672c5dc771222d4e2e342938ab17348842469230a3ef47dc9159195216646f40da837506a20e82c5bc72b0c4253729c4d389045511860228460845b011411658b580ee4caac59c423040d5b7eb6f925ea4d3100c2f59269306962c62ed8546b15f17a4302868d2cd162b61f88a6eb15717c4ab853178b66183a435c5e7262d20f600f883c88c321ac230519da33a12348ca45bb882a16eab49c3d906321b1cb4958a98bb64a12b50c3f3045e5a82b11c5d90bfe225494e547dac461b343c2947ca6fb5f349be81f6b14f546c9be93e2b09f0cacc2758a5863220eac51c5e707be181445488ab24ea4a04ace878b31431ce4c4fc7210ef555ae199956ab13b107c2fd9187040e05f4856589b87be0c6436395851075626638387d11159625e18c8428b12b0e6421447a988421ea29d7c281275e564aad2d59b0e525692c49c3e303c56246432842eac7300dcb1c56e3880e5b8aac6c5db2d0951561f19454877b0f3c2e186bd077a0b32a0ec06f2839208e0378822a723103c9c854fb808a53ea78dd75d1e350df6204837ca5ff0f7cac6519780f2465a594c5cd25fd2c8e5948d410b122c8a594c58d0b0e2ca2c47c409193961fe1ee987eb11b1d842b747c38bce1f0c301588b878e1712c44c40307fe0ff465558879f1612847cf5885a52e0d92c41c3e90f150f9e1f381e4b1032ffcaa18c18b0ff5f9c0f2411d82720472c3ec5e70bd2179461b587b8cd211c2c3cd2d52b515e2e20093e2ae9f0374ba7530ba6161812b88c6990c855b162f487ff100249e445581f901f218127a7d6c52e223d3c07d8faa98e731ccbc58f4f0202401a149c2930d755bbeb77846ab0ef179c8725317a62e1812c3ac311062e311ac39c4e521e161c61e083b706cd61be303906d085d61ae0128017019d61a62728fc88a9f1cd42a74115822a0562c24c2173091619620187ee80a301449ce54cb815a0f5228ec51d2995617e2549214adff5bfc21858558bce1812c25c3dd03c9612610d82c8b08f172c2e48d48b0834fec3bd583587be5682c15c063292d609602893ba96cf1af42e1411d8a420472186c30d16ce0c445b1430d862e0c345ba4fe5853e0a747f258218cba19841b358118cbe11bac04cba7017e353abecc4032c395bf644a878aaddf0164b7e536b8bce4daab74d6ef2dd15c0e19a83cd066e5c0abdac3f52eea0da41b382172dfd5ece1ef9628a92b085ca4a5743842e5d0abd7c0bf16955ea618b831113695e66199841d0719532e19a94caaf2318c431f86d4823b0cd408e56338c5258cabc7c40108595e2e63980f501f23da2bbbccad1df62dd2bafc0150026038aba9d6c908464fec10356e187e65b82ba1c21904e55cee40080c2ae7348b491c849d1f315cde86082a3221d5cd68a4867722595c5e3328468adab1994b6a4763883a1d8c729571181ea03c47a64fff9ffe5c447e480ef1ed15c4607980f71e994c2e98581f69fff401c7d580fd1e9d31ce7ff8c7321e90ab62f482ad03ed5c3e06080bd16ad422e3c0833321155c36326970b80d6367ab7ec3f300a6015cb5056efadde3f2407d8f68addf03fc0808f4cadd343d4b748f60adcb01e403d97c4adbb02fc5b356d387ea0764b56d2c92e1e0f52953d2a7085d5a762f48604ac3b0f7cc0497acabe70c5c1888bccabdb17a420095b38c0a4c2c0fc55a3910e181aabac01d2da54fb636583e92be51cb639696ac8e3f076c38f820aa79f4c1c0e853b387d620049408f0b2ea602cc9e7534bab264b44adf51a7a5a21e328c2c6631e4357b43664947831209641c941418282251c18e8d549a73051c0f847cb8f9634e25e1c3e52ac92c1e2ef95748fbb00e43ee4a6f8bbe07ba52bc3732d3a190a21ec0712e2e027a19dc079033d05060a0910285f30fc421e414186762c1c210830505f2251c0a08d331aaa0f7cb7b842d10b649e4bd98c2c917700dcc2147c786ea) (q (ReplayFast.packedGroup 6 0x348a344c7810dbe34ec3448d22993f327c65386898ab215de795849d1b5d0b6e025827b0d46085c1e683c7071a012c13d866105b61e143c191f70aee190a2bcce9f1c4e3b5c4528eea8aef113422c86a90b6e16f42268579079a0f1c1c68781143e29b453a87431dd63acc1ba8e3888b311646d78f0d09223be222cc4591b56126c7794459891a129c6d642db8f0a1e0c2db87810d121dacb1286428097098413582db091211640258e2d2a7615da760c067297d15de1e683c7071a1e0c2db87810b7a15c43b5868f0aee469475e4577893215da716c04b08b20b6c135826104de3b048e184891bde38b478695031dae3a947158f170ab623bc70485450ef53b0602582db091216dc2de857329353a6e3dc87768097012c16d84891d364fec226845904d609bc3c28783042e1dec33586430d223b0425285769d8346f475c404b9d36116413591f70d22012c2bbcec50df23cba025c3d104d63a6c8fb869105b61224025866d0aee4fec22c826f077e12ac760965328a60b3479b4ec19d821be47914f37a69208fa74dc26b05b63a6c22c4edb8eba15ba6eacdd51ca93a6e6f78e551c5b126424a8ec50dfe3c726f7cdef091e126477c4def9e1a12947794dd58932397a22cc26f1cc50b6e13782db1baa11647874dd585b609bc91486ed04c23aac1358ec726d21e04037951f28624e2ca0a82d306e248c42a9941b1e711166137826104d60b6c763844d24521bb476f8eab08b238c43c285c107a616dc2d782171baa3ce433f82d9049237bc1bb87191e7937be79c8ec70cce1bd479b4dd581d63d0a22cc7850f0201aca6e8375282a19c4123919d1e710b6e91486ed04d609843c283c70f020f3474d8edb11864bd416d838d1bde19e4a11908d0f0616dc3c085bd1c4e37547178071242638e422c8e2b0ae201bc3b594150d1e38d222cc7850b820f4c2db85af042e113434a871923ee199c3358e291c6638dc22c8e2d097a4fe2909ce2f0b6e16f439c837728a215cc1248e2b05b22c7471a508d80d65374a05824b282a3b8c77582d3242537be1308e4085b7098413592291d363b6c46192f505b619c433c908d23850b6e130826b24523a6c37687830f020b6c6f7948f06e248c491592378d2a15b43b5522ba6d21bb4a0a948f06e2092c16987830f0248ac3b5868f271e3c4a915c7850f02154c23c922aa463392491486ed272a39ca6f7c2db04c248a49b48def08ee3a926f7c2611d3e09ac9148e9b1db6231499388c325ea012c1e383cd1bde0e3c8468629246237f491b8ea1097215dc29295270aa63aa40dd8592a46f4b9c754523180e639840e3847b013d4236130844d00961e143c185af0b7a085c8fb86431d4219ac11b8eb1298e37f40e38111211937be22687850b820f4c2db85af042e1a549fd871923ee3aa425e86670cd63a847538ead08b23ac216dc2db01d637ba915d2131e2537be1308dee85b7098416d8def9caa01bc72042db84c20b6c6f78e409e87113413787850f06085c34895a70c8537be72483771ce50b6e1e683c704c20e3c13592291d361bb43c283d10f023d0c17e923105b6508c16c922b1bdd0b6e3c287811bbe0b6c9158eaea463092464f8ddf097a03e47534f4384c248a43768f43049239027a1c26104d648a474d87850f020b4c7a18eb305b23d14915c6910ddd3d0e1308e4104c209ac9148e9b05b20b4c1e683c7071e01cc470922b013a11343c287830f02085c07395750aa611ec3a686430dde1c343358f42a45709841e683c7071e347a74dc6ed078e0f3474d8eb50cf2406c711922b11864bd4918838f1da60ddc9ca94311d7a3b1491b8eb90972347a91bc00100964b9c22d93711c0614947688363038e4f0a918c6ed1d6a48ac46192f52036388c9b487850b820f4c2db85af042e3b149c78ebd089a1a549fd871923ee12f4333866b1d723b0476584591da148ae10b922aa45309ac130826f042e23049148ec71d363ad4915d22b1da63b1433c94c91da21e14a8a8eb9283e1c4c765868f2ca63b3437b8ec0a45719e434f941f0c963b2c75c91f72ca63b1476094510dee3af43488ecca45309bc13088c11db6398a909c68f0ddd47de3c28783042e112c336864288b3193c29484df08b1467616986ee9db7012c3c28783042e3b6c226919d0cda190c34886ff0df21c0c79f96791e45467622687850f06085c8ce86430ce21a448b991bd8df23c028cec6670cd6467433c86ff1d59467637f94c91e813b6e8ce8edb23ee46f49098ef32a2a3c32909cfa50f0a1e04372868f1e0a514477c51f79dae3e9476a51c38cee19e475251bd9d4a3e947504edb8f0a1e0c10b844b0cda190c3478edb0dfe3ab4b2987031d4d3b6e8de8edb0dfe1c0c8e194511e22594c78451c3a2c2594c7924edb9dd658f432387031db546f637f87031e3946768ce91a58df23c4a8cec6f90dfe3cfc7d28f012ca61c0c7914edb9dc2594c76d4f1d9e5a594c78e51959e1e3bf42488db0a1774a546f050b7809609d2859c29f26cd429e034948ca06755d4b6d502989f61b145944fa58c96123c9ee4fa387e207a232ac5290caa1caa7cec5570d021d327cbc6df0fdd3de628380dd1ef13e3e20085e921c93dfe1f486c71651070e3c081c29ef317a42e695b29eb70fbc96948db90024a04443816125392136211980a9097105cc1c47f58bea) (ReplayFast.packedGroup 6 0x192c01c87850f0619ac3fc86750d3e230c46088c725ea1bb41ca943b287a149439b8235045e0d8c36a8dfd1d5a06dc119808f1b8201749dd8dde8ff319ac254864b0f0a17043c183d30b6e16bc10b88a3089a190c38c86710d3e230c46392f5072a50ec3fc88e58a4a0d8c39b48a38952192c01c8ea52a2e231c1ca847f1e191fe67598e1700c206dc64f45798f0a17041e985b70b5e3c14779844d0e311206724804b0d3a09ec24085791b76001c3fc8111114623bc47286470c921ef47a048e58066127447281a9037a208c07780791bd136ee3fc85452a1123be025869d04f623bc8fb86470c92372c7a082b72c6523be724804b0d3a09ec24085790ff2228c24e93c8914712748fb8ea9114600cc6e082b727b2584475888af11824da4a218eb30d1e3abca2498251bbd228e75481bd11de239415c86492c223ac23fcc7f91bfa00d43de88ee8ff3367424e91f700b2228c01a87f91c1a0adca2893bb1c2e3744347867d1c2536760de81b71c192ce6a4e832691df3aa475681bd0c8e2392452d3c52991228e24e94388ff300cc01a8dba8af31204025869d04f639246d2804b23ee36bc24c94511b721a3c2bc4481a3ee012c34e827b090236b43fbc6910af3348c6da448180961a7413d8e4923ee114c3de84811d4a3c4403086470de23c4c34785791e2d12068fb866d08961e142e083d30b6e16bc10b87190d22120434dcf450de24582240d1f70d22114c2408f3f1d5e191c0308579919612c445244818cda114c37886f711463c7ca1e94ff105237241ca80331e5a11fe258963687471e04be942db87a20f1c36c82d905fe1aa44ed400780960b6c13680071b523a7c76f8e2700c219e41d18eeb08fe120476a9173118e0e5464f81b31db912060258da904da3b7c23f80610f0a17041e985b70b5e085c225866d0e323b5c8c985b7042e112c2d787850b820f4c33687191dae012c6d4826d1dbe11fc33c85791dce120415c941f1dc115e64578edc890316dc10b844b0b5e1e142e083d30cda1c6476b96111c0e00d4b2c8edc88ff12a424e8ed51dae1a548fb43a38096001c6d48e9f00c2389c16d826d1dbe502c41486ed072a23041d1847f09623b7223fd5c71dce5844703803529f90e8e16d826d000e3b7c0258da905723b8423f849d07463b5a23fc7390af20e8e69d86f11dc508ce01986472c6100c6272845c800f0b6c136804b0f0a1e0c10b83a30e721a6c0188eab1c6201841bb8683287a06c441388290fee0e5459c8efd0072023c2449195089a22fc19f848108fe08cc003864288ff57ac11f8f3b0c5211fc3fc448180260154707848111dd2ce61368eab287a20a41ca88270fee06c41bb873923ee001c9ec833f117d001e1368781056e0c7c6e39461091203bc6f58b3901d201f40f993250aa6001a018c2db00621bc43de8e6891473a9c75096771d4900c61d182db0d3619d43de80311d5a388475786471b9a1a7c4609369114636726e6c49d1b3b34ec75240318f7a19d403093950dda23040188e351c66507c24e8d3b1c551ef63c287bc806301849ca86ed118220a41ca8675036222fc19f8d9d1196023ca30941f0c8a00c411f82b9056e37226cec1b100c24e544148395193e12c424e88a49a771e143c08e0a914b3c3477c8f2f0d2247da34dc26d009636c46d28d9d0d36348c6da86911b5a229424c8dae9a471e143788db30f7b0ae4b8f469ba8161bb4460804b0f0a1e0c3c0821723ee36ac7d28dad089a190c3338db30de21a263728db487470b6c136804b07461a246d88da51b3a36e433c901b0d2a1bb48fb88c11b564d5c6d74689889a1e142e083d30b6e16bc10b86891d563884759805f03621a5438c91f70cd63a847588c9f1d521ef43ec468980c21a6c33886951e7a38e480d81b110521bb41ca88c10d1212c47994c9f8952541a34dc061089a1e143c1821723ee190c322866b0d36327c33c80611b3e1a7c7148e371c5e1ef44614c9f8d3638c477e8f3b036200e404787d91e561ef697a94328d371a6c77e84a71e551a6e25884a91df10e8e16d826d079a0f1c1c6804b074647dc22c8f55193e1a6c6d88da5235636aa34dcc9f0f7a1a6a64fc7830f0238c471c8e2b1c52470c3b5855308f2505c7d247bd86ea06c464f87bd20363c3a64fc7830f02209c41487f7072a5034047855300721dac782469b9d5638847528ea10362192ca8c43a380963d5416d826d0ce20e8c7558da51c423a9424e8c9f0d361f5a64fc1b1093a51840478dc1006a0adc6fe96111d625324460869ba6d2464475443a38ce2012c7aa82db04da0e8c3478f3d1b7238e478b849d203606c441486ed072a2304344d461011e53246e680351e920adcb088e16874719c40258f5505b609b41e683c7071a1a6c1d183751b3a38c4715849d23261a221d1c5b70b7a15c4338948f0dda2304413931d0c5209b402587851a761a241d182d3063e1b3c64f8d231b6236d43788db2993f19c40258c9f1b62507c6d94c9f8c5219c40d888e7193e0e8269dc67100963c3c69d94c91e321db478a4d3b9b5a12c478643a38ce2523c37688c110520e54413931d0fee09b4184804b07461a22691c04b036212741d09195067e4f6264fc33f006208fa344cd9d1c621274a648e3b0eda38da1d1c3a3091252ea1d1c781193e1a246da8f3903621274a0683a324d2))) (q (ReplayFast.packedGroup 6 0x184426485f10ee245142ab8a9692cf3664532444f94f2137400d863d0c5e1b3436291631cd2113a00dc63d0c5e006c225802903b2393406689670d9a36f42728e669b3311342258d991c5638046ce4e2b889a395424786811cc536766ce844f089a1a04452444f889e1144305860d0b8936766cc844d227212348a94d999b3a11342258e2c89bb3664225844d22321374340911f093244726ccc4dd0d023664246848f2291366626e844d0d0244bc252912c8d031134715868122721dcc0019135226e44b4883870d094e3d9c13790c506a23662340ce2b091a454c715848d0922000c3b98f6b229e4544885868104de09a486490e1008a01bc1bb96b729e138ae226844b225244643b98003224a449c88e91050e1a1a0424d8f6504d2436c03783771c56523a716d11909264472715c827113e3e72714c4a92f8d371e6e397cc9c270ccc1f995949c1f61e40614de9863a10ba6dac213042a1fb26d3c40b1ef12976b5f8a5c8a4f1764ac1966289bb149c26e8a9c94ff41240dd910889bb36d426e8de91c1e384c6d38a7e9c2744ec30691529c1f006c0f08029019a13746f48e131b4e383c05f8a789c2736d453fd18d14fd383e22784511b863f843058fea9b970fb46e0c3332add36d62938db515392a0e22684512cb9149e541852695570c743844a8389ba2a0c455880125023c2c2729662950737a42ec86050bc6384a293cde90bb22a0c30285e30a4d2a0e26e844b115637046e58a7e8a4f113422886050bca179c541965d151913766f48d9d0bb2112c26e85271b9622ac7148a9c8a4f149c6f48d9d1c1e2aaa714ce130c093886226844b0d52027426745278a4a13746f48d9d0bb2078422585e11c42384c30288ab10024a04be6929d0a5a3be477b92ba89bb37a42ec81d30bc6388430288a91156200494097cd1e164a74b318e290a4e214c26e8a789c53112c2f18de90bb2388430288ab1b96383e7078a7e9c4337a46ce8a9c9c27113422885e50bce2a5cb2e8aa29c1f0fac2ec90292b7e1b142d095829b3b383c6ce844b0c1618347278e4d2575383e225911a9bd337a45324e0b900622342994deb880610aa6f4c4f31bbf112c2268dd18d5213226e6c4e32241372e40092812d725f326e3d2d52cc5370640092812f9a14bc94e4db5889611442ed8db50a9236ee390811f2e7936d62258451316136c63c085f3257536aebbd96629b4f14a4295973c9b3b112c8944d998cae01149c4865480bf017c6cc4d9b8dda4da4a62948e9b3300dc0d8808e9a4743dc7b580f5201129d61f486c70b9a1e3250fc3211eb500c63288030914b22948a4913b092a44b24edc9db20ea156c89b49db8ab2155c84148ef91de4114294905291df14b4295912491cb194c85948a5914a44f424c912a914b12ac249912e8f4b1e9437248a38d62615c366489b808a117a3fcc6970ef51fde8c88e268f7b06f472f471987d64b14b3146898972526a335cebd1da6155c76246678de23c4a330c2d31d7515e6a669370806300fc0184481836a226a23fc3710aa639820dbc063006a06dc04744538f0a1e0417997ca80973c3479584951e39001e0258217000e1164333869904be098c2298ec71d961e143c086f10dca3b32229c217000e116433386990f0a1e0422986ff0df21b9479f404b8096395222cc7850f061134b8842db8b9a628a025c04b1b420b6c229c00704c6398a16dc00704be1e143c18677093a0b6c225866d270a114c3c2941f08b21be43668f3e88b31e143668eca88a7127433b806327890b6e031949705b50b0e1b182c285b70b6c781866b000e097c75c87830f021bfc77f86f91e025f4cb2143a38f061e0434b838b0ed50b6e24e867700c62292003c2db000e398a16dc6a3042e1984119826d05b6392402587850f0647dc32183a31de600e422c84530ee23c62229cea51e2e50f441483952c6e3c321d1c5b7078e1e041e685bd08a6124423f838f07461aa453a8a1f0e8615bc53643a39d663b4c1e883c70d520e8c17f8f4505b2276a23fc453092216bc2de87710ede1aa42a38a691e6a14a47a5445388a63c143b88f0688a73a84a1e882910ea510c77c42db800e012c10b8db104da198435191f71b5608cc3c287830c86369c6d287850f02114c16d868888a7114c22c42338f0a1e0c22697f6800f3924003804b0d3a09ec24082331b4a36ac32593c71b5a11fc00080671b3203ac6dc83770af2545c2448d2328f236d22bcc04b1b72192c33c87831186230497a88e10af2154c3a68daf0e1a12949738db708be366c33588e48af3020402587f7260111fe02593c71b5a19e43c1878108fe23043769395291e36e41b8923688ff012ca8a8dae846712041198063292e393a119c48100961a7413d8e49000e085c1198ea100c211fca1e86ed118215e42588ef88af319e4a0f87bd1dfd11fe77987830f023c142bc856d0d2a4fec322876b0912430a119ce49000e192c2548233114611fc97a88c30d3e545c8e180eb1d6511fe72482330952192c23f8395118e545c3fc447f9c9208cc254847f0e323ac4a638dfc8e3301846ce8c9e88ff192c01c84a9287614940038e490466228c10b805502221fe4030847f193e06a40ae82371caa1e142e083d30b6e16bc22687191e65228e254864b0cea1a7c46188c125ea1bb4a1e87f99d6250cc75442338952) (q (ReplayFast.packedGroup 6 0x12349948e54872339e43b98ab1078e0efc21b85b70b5e1e041e685bd0ee20e442b994c30a8e2a8c55c8cef19ae338c6758ce90e8615f47994ab9a90a337c55c4aa38b7a16dc2b983cd078e0e4475a8e231d8a2a8c7694ab9800e0f441df831915720b2462a4cdf8b7a1dcc2d78547000e0f441df87810cd62ae416483191892313462c8c531e4e313a55cc7850cb61b32558c33f0ee62a3402485af0b7a1dc455881c702220574a61854695631dcc13483c715620efc21b800719be2ae471f4cdf8b7a16dc2b983cd078e0e4476e8e271d3e3bac1c0855b063a346255cc3511cd92ac60038eb51d020d447684aa386f2156c66f4a8d800e2a347428e9506a637e2546d37506a20d547034a838d4651c2532c0071d2e0d3c70b4a618cea4b9a52ec0070c9a192474a4a398b5e16f4a5c4a17800e38fa4f8cd8d0dbe331a4d9c55708e922bea0b88ae9313373c991497d809201cc4b0c1c7013d253620083dd0b9e079440096c52efd24e61cf8938925f5afc93d920a8ec70c7428390e4877b006c20c828906664ab4ba381df077a59f401796e530511a061e483bb06c91376c398fc0889f005ca00444d80361d8c5d5444b889611347f084df1fbd113627184e52429112e91d8fe909c24892016cc8b0b122be200dce210035008e2af912c8037299426e86810046006c4b0802d089625f200dc44f1506008c00d802d151a24bc225c5cd0d52113422584c909e6628a227c721004600b4227894d0b9a0c74bec444f805a008c2e697ad11f623f444388651dc63b342f185e71bbe113c51c41538a0e0c74c37401b8046262400d802d129a29842e683df063a4fa44d98aa3115222cc447886514ba3b8c217842d13e228e41cf83fb142e054c199824f1562591c1bd934702c62ae439c92f69313100c2e683df131253ac3e188ab25021bd43c649898b9a100c2f38988953b173ca75906d05792a364a685891561291e283860693c74074455463d87b20e7c21546378ec2578a317c3df27d113d6042827c89e317cc3d342bd87ba37aa011ca470037008c00d8a9d005a0af400d850715390af600d863d0c5e0af436684f11e310af615e89e3003618dc78942bd89ea0c8420a8a6d0579268618a840d2a6513c63628a8c80530c8416340238c6e13d4014802301ca13c400d8a9d0a0e143c4d09006a34f179cac951a5881a3e5a8ced0eb22ce0b8c80951958bce5a1a497c681125d464e1918a6c89eb006c28784f4a31f103c9f151739fa2433c151915ca24b10349d74ddf8bce179455c4d6783aa103c6b34aa38c06179c55149c387e2557a27ac01b153a377c27a89c32c9e44fa890c2a3053a4752861d28114e93d161e88f4493c71b7c4f149a1934203744f14a798ba2145c09695a494d3001c1634a6580362a72497ca690b1224ba27aca7909ea299285cd6d92f1542ce1f6918ea11b469cae2504589c2137c7e74feb880262927cec6cd2e293de61ff842c9eb70fbcaa74f55a23661a489f4f4bb132181a7a2c00705913cdea8b937b0491298626e897c8c6f18f431b8a610dc93cd6895913b0ab241da541c5df255d29b61f8843694c3006c0168a9c923310041ee92b6805b00b428386811c4217f431e862f0d9a143c536891914c21b1491d4a6d8c6e112c35494aa93570c74084499b87be56fa016c02d0bf62a0a4c4c3df21c524e6bc5927b2c512466497858314d900b62fe850f0a0e262401687b3148d00b648c85071312008c710802d148e105c182819f127242e24c9c5cf07ba3e3a4c4c919063a254e2e683df1f1d246648c899307be3cdc814899a9233141c7108919082e1ecc18289ab0bca160c79e89530b9e3cd4ade89889d4f3a9c0694f438bca40a279ec4171e793cfe24e8f889e7b1eccad84a97838262ca49cca9702d224e279dd06d08551146b9d88aa82a7054c2284f3988460c1279bc5e913413cd630092f328a93cae20598a69e47106c0c294ee9e3f1cd4b514f1d867a60c278cc50f227d3c4e28791409e1f059c81c4f0791de412a2a7c281061e556a228c44b08a2177c2a74f0387da5642780c4232c0913aeadf86c511f222142754eff86661074a204efd89223db277bc3df2b151fa61f287e92b353bce96081e29dc70f7c9bf4edf88220e3276ad2f30c0d3b3628386049c431a047108a649d97454c894852b20ad3b1e4558eb9a502566a757c41d26c53ab60b1925c9d57179cace4ea78ee25b22726c0e7230d38ee2dc86129c730c8497749c38d8a1b1c4e14e3593b641e2718c5f10ae1366620a950e8d03366471a84991c62112c340911e9c6b112c718844d223138c66cc848d094a1134340912e9c5f17743094d99889644746cc8e2f091644ea717c4890a1938b614f8de09c570bec0734e018eda034a6d8c41f2c0936762d484309b331134896496dab4623ea4b3c03729e1132e2f484072615113e226845131190af626e896c8037137400d85dd12d9006e22784dd0c2a006c4b38db11b3218f431b862f089a112c308939f09921b942f88771057a36748b38aa3152e1bcc37d86df22c2440493489e30d9e0c8452342bd8c7a18dc372844d0896132c89691330c7a18bc226896d152e1bcc37d89db226243cca9286cf057a10c26cec44d0896132c31e862f12da2a5c2ab855f229a41e43799525229607aca2784309b331134225913b2256) (ReplayFast.packedGroup 6 0xe6ca6c95168b271934a1345778cf21934a4c4475857e4eea229c5f70eb21e9a1c8c0772959095e12b8f67091a3d9212bc4a709364462119c5d12b4901a6026846a80b70c8c3dc404b8722504c00d869b0aee012c1c8821904661a7400387850b821e0c2db85af0b7a095c744867708a611d419f85930d2e190c3898645151a4f7402b88c126d24644b2284791c3e368c02d8069276e0e2c08881c71bba42b498845938b7a170400385b70b5e3a242298e850f061dec33492970e6e37e429281bb20b2164a23ac3910d36095c2de85c1000e16dc2d78e8908a608cc2bb804b0d3a0efc1e684750e7215bc67998850ef511d600d83910d36095c2de85c1000e16dc2d78e8908a608cc02582190f0a1e0c74b86970c86191423a4453800e154c2ab85591d2e0e8c70f4257803608cc1c885770096086400387850f060efc2db8781079a16f432684530cd24a5c32183650ce21a5c34f856f11864cbc3fb8cf719e608ac12b804119b21d0c70b47f7803608cc326839100961e0c3c282190aee114c3348643252e1a5c34d866713663b5c1a78e088ccf29947754453803608cc1c8857704321a743c2878308a619943fc864288a708cc32683910d36012c34e84531dc23c447a0867727ba0d4446188c1265e4da43bd822b2322000471984790aa60e8a229c2330c9a0e4434d85770096114c45f8a8d0cee4f7402b88c1118e4da41ca91911c920d44b1c8e371b6e01fc4b04453800e0f341df8367046619341c8804b0d8e089c626932f1e8a230c22993dd0ccd1a6e2bb804b072208cc00385c10b6e16bc2de8e8d1dba193434d8f0d27ba230c99793591c1a4a5c798898929e2089c01b803d1b5e370c13294a31d8a0a7c796457780960e4411985771df2504c0038e8d0c9a1e0c78694db27ba0cfc4c488c325ea4cbc44d94f31bc2149439b86630d963cb22bbc04b072208cc73c869b142e393c2bb8ed70cee193476193dd25ce36a446188c11c0e20c49b487f68aef1934a90857714363b0c78a89f7008a19343c192f5265e226ca798de10456149419f87370cc61b2c7884a1b8c9a1e0c6d68db729b64f7419f88c325ea4cbc44d94f31bc2149439b86630d9636ca2bbc5771ca927de461963d0eda3c5a2bbd4672a4219343c1867729b64f7419f88c311824bd49b4889b232214944fb8e150e6e0994331857693ef386c418c111038e012475b469ba8260e422bbce110dfe380a025c39104661a6c11983911062504c34e8f0d0aee012c37886ff1e5e114c76248318962126425594131b5a3c24b298f110cce114c37f8ebc8d37504c6f7439184661a74003839104f10e961cc97de874354ec2b84391846639e43c08391142e19344fb897d1cbe1db41d08eb31d3e37f433a935903764b9c40e932f074a3a8499388c3084a0134334869f0f7211bc24c85fd0a4a3a944188590874339244fb897d142e397c6fb86790c9a4d640dd834f25ce2074997931d11860e84a8b8377095612643b68f171e4a3c14b298d3b0d3527de72f8e41142e392470d864d0b6e16f41ba806b203652bc6cf882509324cbc9ac876d0ae6393c94b949b1c1120c62a99526872308cc00385c10b6e16bc2de8a5d07223a147468e7d10622a344be8e1f06ea01aca578d9f1d0e12ac24c90c71d1234ecb298e930de23a3a418c0071d0a39f474688311c3e06d41ba93fc9063001c74a8e8d079a0efc1b3869d0b8216dc2d785bd12fa152c6fc852d19e212643bd93fb1d110e46119869d072227dc4be8a8d14361dec9fd88311d6214b46fe4a1b8b5e16f41e6897d0a962a3400383bf06ce1a746789841143520c611986790722297400383cd077e0d9c3c08a1b2a2e33dc46188c1265e1bb41158227007a0fa4363800104960934ad782810dbe0df44184a1b9bde01349b281c7147127de34e85af0f0216f476e8ea9131219e43bd93fb1e1a01bca6d8ef9009a4d940e3854b1c1a563c9ac8f2d102e1bb412586f105a61bac797439184660e4403b869d29521dea1c8c2331baa39547248e5f1c8222f470d42339cc60e44138823293133b741a88f30917f3c541a88ed690331b1c3628c4e8467398c73c83910466099c40c87731b6d20666d280071b4636a43c28783077e0f1c1e6872106a20d9c40c87711b71206600d873906ee0e3c4f98a828467398c1c88e7904ce001c40c8e8d04662a8c45f8e948467001c73e8e8507a20f1c1e684ad094e126c8638e871d16539c69d865f0ee208cc6ee83071d260e3c74b82e306ee275a45fc0071cfa018474285c10b6e16bc2de940f1d0e197c45f8e8928a21dc474b48bf800e39f474283c7079a1dc4119838f1d2e0ddc50d48199cc60e4473c8267006e26245518771157222fc7998eeb10323aca45fc03715621dc455c83cd078e0e3c00383bf06ce22fc76e8ea906a20ddc66c48bf800e0f341df83671c9206f44fb8351117d2ae67738f311d623d24b1b9383287927de75883512a4227dc750865f04652ac672f8e49006e2ac478a8ea5103353c440c9636956300dc03196390fb21f5c997936929e250ac3b88f489547398c3b98e789313262472f849b1ca9262673186a70f061a2c3c289888723398c1c887830f0a006cba18a828723398c73c8007077e0f341c8877306cd0e4673c8e630722530c0398773156216f42d785471c9e39b472f852919e2)))) (q (q (ReplayFast.packedGroup 6 0x3f2c7e38fb91f9a3f1425288bc9cd738fc00c8021013e06a41b880e308b6106c20c83b70c72087410b81c7031a0d942428a711cd63f0c7da8fc71f7a0d3c91a4e6b8032009c0674a7186e6086410b90d9217a3ff4538903e9c7f116c20884190d520c9cb204e09843200640108027013e07b40e380cb1f723efc7d58fcb1f8a01ac70494af1f8209c47e64dbd864e09ca465c219042e430485e90cb1ff6433403388ca94e30d3c71e445b8686038c10c8019043608740138371071e0e3422d80cb1b7e36f41ea8fc3042e3ef400c876f1f9652547e68a6b1f6a0d840e393e494d70d3c9ac81bb2681116e10c821d071a0e3c07186310032086c0108641004e0dc40ec876f292a38fc55883d50e6e177c22d80cf03d528ee5388a3b24d229aa22dc5250432006401081e7038e15147df8fcb1f9a027c7e286790912116ca574e3f804e16bc1df96f28687038c00c821b0042087410b80271fa639ac8898e6d21a2032c1a18cd91c7e43fc75a83d503ce414c1a789b7062e27d275ac21921d2106c20c83731c12404271fc027003200840718fd301963364736834322260c9c10b90d11cda39ac31f86310436087420c83d50d9e079c8af9053069e1b1c4db4e3d930a03744ea4e09af520b5c4ec491b936e246c09489548687076475a40e38686038c31f8631042e1b3cb9b434381c638244da8343083625fc1b980dd20010d0e704821901c6436410b90c10c7e18c410e8371071e0e3471e88170dda50c488393fb0d9e0d0a71ec03d26ce083c32b910d0ede444a704c21701c6430410c90d90c7e18c410e837105a61064b23838f1c12209499782290d9e443a704d4310492091c883867900124fec88684bf1ec528fe1c682ab85560e3a4e5c09d23fd038e07189c4868726d4244863f0c72086410b83710eb61aa44e986e70dbe457486790e722ae194c33c8e090d3d08f639c891b043226ec1cf831d136e3abc3b089d324d2272a071c0e3047a5e4410d8343043a085c71e8a3f07a90a7615090cd053a43ea150c2a3054242fa71ece3d0546399a51fc0bd0182258c49883f507e227ec1cf8a3e868718fc31882171c7e1b3c1518e68847b02cc10c80190042085c208841b08320dcc19382732c824d44263809e81c702f410c821d212e3adc4a780e3047a5f14bcc93d5082225ec4ab892f12b908f605e8219043a425c4a78217047a0d941b381c72e8609e41a1876f071d0d0e2088419064d08f605e8219076e5e14757897a81c73adc05e8219043a425c4a7821712b2038c11e8163038e06344b985ed1d860e3c39c83431d8a1d6c4bd4ec5929e075410c821b081e07dc406881312121e6436c8cf512ae3b14183434386860d0481e4ec3847a058c1f0894f03aa0fec20c81f706e6255c40680dd05021fb41a18ff0847b0f844a78219043a085c1c693d5083a0dcc4ab897b01ba0a047fd83411acd038e05d8eb7017a25640718219043a425c31f8ec305463b447b9823d1edd3b46077863f0c623b14367900c9d8b0084b3f4ec38042085c0138ec281c7085c10c8279043a425c0d48021004e0d4485e8f5d01de03f47fd90c701c6539c16990c53086432275bceb701665794ae080c11d793b0e7ae80ef01ca3fea75ec9fb0e5229ea75bc0b32b8218c432095e50e6e18fc10b90d105461b3c8af4eb588220fc49644eb381ca10641834eb1922202f448d438786560e1a754c5e920513a96181975d14353a8600e801301993a7eb3081f69d2f3c7c99897a29d2b175c05f987e9d27550439b4e8f8ba220ba746c40106225604ba74e8b883e4c62744c40107ba240c484890b1002204c43281e5032a03c42164e87822210c2740c41f1c0507d60b181f49cc70374b7c4e55861623ca727c7b11bd5389e1f885dd2a52389c2184e41a50e5efc4c44e378bca33da719c521032215ca715c5831b89389e3fa8db32d29388e1ef958508590f9e1ee80bd2f020f9a710c5e70b92387e3e6959a8f6b17cc3da84170f550af61ee8ef30579385e08f88012f99385693c925c9c23100c706c3d928c5382646188c1265e1bb49b38001291d380e2fa93190036081a6fcc80125025f3495a878a9bdf100c9b54deb8bba570a21cc1690871377e01b80612cd6523a6eed4f10e1a205c470874c9bab17cc3754dcf86f20dd48d74dc3a14a0ddc84c4db98132024c01748cb8c8e5094465824d20d6434c1b8807302223984411856d218936de03d8e2a9b67029c027801a9b5f4a1c1db81ee9b5b18cc19986350c52096a6d2c75b2c5d368e03e93249b3f4d6c29c87369a77451480980f71ee933de2e4860299e723c447d9279100e07e43f8d7cd0fe23c2a678c3cd077e001c1b2873699df17c4a594ce98be2146c76d46b38d6602ac26c401b80364a22671c01b313916ee00d85ba99bf006cb7f4cd980365ed262ac01b2dc1313600d97749757006c9e74ab980365ab2558c01b2da51cb600d872c9547006cb734a83803652c2532c01b2de9297600d8baa9473006cc0b4a1b803642b20e1c01b038527de00d91709367006ca8e498980365a024b0c01b1e3522fe00d8ef49137006ca6f425b8036096a3aac01b0ea91fe600d96168fef006c983471380364c2234dc01b232d1a5e00d93968c8b006c9c246438036190a017c01b005d164e25198028aef19e4030864d006e15dca478593011e) (q (ReplayFast.packedGroup 6 0x38c0d34d678d8e1b7c92c4cf1803200ac2ed85dd02bd2a3e42e9281151e566c4ff49678432086c010802703da4c341db832701ca259a55ac631003200ac3d885f32b5637ac6d2953d276228a40af8eca951b5aa41044a71ab7e27ea4d3c5db2b551ab6356828685570864010802b043a104415589a6840308044924a51a7665fb251fc63f0c62006401386c5017e03343668fdd1f6e0d4cb324a3b843200640108217205e59024d3c219043a3b7a4bbc96f1c222ab24b9c7b11e7125662f88021005655c4c5e8cee929318e4010933e927f06a40158021033e08641ec839f117610ac42d927924ea24fc4d38ab52b8a065492596690db203545168739259a24bc4f3493f91760f641cf842b10b649d40d48219127226bcc2785eb037e262cace89830e721064b454929835200ac010819f043208744fa8985140e284c497967113aa4f544f948f38e860e1a45dc401080626ba1cbc219043a106c0cc8761072d204e21086e888b7116cacd466786a25cf21e2c5db0c1d0df6490986712210d0e095812d12b10b7e52c839914690b760c6855085ab17b410c821d2d4e07dcbc389f284030d0c10d821704ae0f14100895905be27d41fe82d525923a142ec871930fe1af405982a3059e26da16ac2d50402095c16f89f507fa25641ee8921078a00ac00c81570432107c21189d5142643649f381fd20020b5c16e82e3084e0df442d42d584ae080449083c50056008416a42df84ae080449083c500560d0c10d8021043a39241ea841505ab06744c2816720e1080633382d5078a00ac00c825702ae0d0c10d821d05be0f5452882008f330f8cc3042018f3225ec195820125be25ba100d84f12e60fec19586390c62006428d8201250a1534c5485a912ee11b42f38813096e0e44a4a48138ade15c439c81632755080628d83fb0c72008401587210eda1dcca4a8201072215242d488130ae6257420a819c8403008401585750ade08040ce481387ca171c3c5845b91fa219431e42df8c6219042de87810b6e381c546804b025233c43b6897b1dba5fa4c2781b912e636a425c856e85ab0f14015801904ae055c1a182171222116c49483fd05aa4b247038e85151a0d542ec8eef1dee1dcc184964085ab116c49483fd12220f8c0e9832b078a00ac00c825702ae199c3cc89491026107c48f88bb02c607f4bef885b108621441c1863f0c720b7416a82df20464e3481348bb923e0f8c0e9832b042e22ec49f873931765d443f0885b061223ca49fc3e303a60cac10b893f20c65d448c588f1302524fe3a18381127e40ec0989863127522ee10c821720ba45bc0988355127646cc3b691b530c61d0c49f481392520ff448883e3043224542f796291d3e216c93a96c28f330864010802b08461e7c0ce907121b20e0488a42b38bee0aca333c3c5222d116e48883e306560f14015802108b60fec20a8413082e06744a489150bde247c10c83731ace5d3c06e881320423fdc48482df07021e6222dc02b0032095c0ab83430c62190496485bd0b5e16dc5468cf128fa24c43628ee0878b00ac00c825702ae0d0c0108217078a06742a78415259222ec51d834f151a116c1bb86670eda3a6251dc9210376397a45dc02b0032055c6fb454f8a9e0e6c1cc89288a9f24841ce89f4878b00ac00c825702ae0d0c10c821b043a0f142a783d5117624841ce89f5082a3c3c4c248bb805600640ab903907360e64494841508260dd4538454f9bfa0dd46f9445b8432086c10e821707360e641a789291cfa10541ea43c584ae086410b83c506ea0de40d6892106a60d3c8ba91770eda45e21e2c2570432085c1e29087069e24840dd909e878b095c10b83c507360e641a9834f122224a4849945b0ede1db4b209017064a247c2a7891a878b095c49081bb20f10d0e00c80210056076c0ec825702ae0d0c0ce83c508b624844c281671c31116e015802103b60d0c0ce8219042e116c74e8e831c4a38141c083551dd23b943b68eec88b7086410b845b069e38741ba8e7a88b737ec1ba8df0878b00ac1a1801903b2095c0ab892512b627cc0948df486870f140ed824c84af0064015821d042e0d9c1b2873502b1093610c80210056087451f423d8c9a0934a8b40e38c7e18c410c80190042087410b802706e2038c1a1872104ae22ec1c7838d08b60d9c66c836b07da032c0e38fbd1f7e3f0c04f865709121b3c7e7823d053e3f0413883271f9a0b4c33c8f36849b0934461800125f5116e22d89fe92cf609c18348bb88b6095c04283430e42038c10b8411083a106c20c987113ea284c4c28e3d13aa26dc18b81032415116e1a180e30032085c01380cf1f7a0d447e142578686038c10b821904e60c2413c821d06e21aa422d832705a61064b23838f27f61ce43b0875b117628ec4b382571ebe438424d90dc92cf442c883849b1ec5095e10b82571ece431489681bd3181095e31882172862209499782572192259c7b54257a8a6095a45dc219042e3ef47df8fc31f963d347e381bd1175116e10c8019043a085c013837108220e3c1c6877127f642741f880cb1f7a3efc7e18fcb1e9a3f1c1a881bd24690d0e10c821708b6104420c8dbd1c7e0dc4071834308b6104420d841906e60edc31c8631043200640108641004e027c7358393039615443b79297090a382475a80cb028a1cda75acfbf1f86) (ReplayFast.packedGroup 6 0x80649081311221041601581050032033410083f102ae0dcc3db863f0c62190415585f51d26550430993b10daa13744908911127604c421444dd93ca280c4b7812908510aae066810505560dcc00c8027019a08041f880cb005604140ab8021042e06749f389211d623ef47da834f1f85080606687b7020a006410d80210056087484e84dd02ae19f42d785b107aa10540ce93e7040119f61b98019004e1374065802b020a055c31f86310d9e03343db909d0c72086410d80210c82087410b953f2b56184c0d1876b0b6e16e42fa83d501ca4c04c1384130cfa41448b9891a89bb0dcc01385dd2de50dce06687b7020a008401583ef213a13742ee953f1026068c2f985f5004218e4980863f2a8e1bbc1b986410ed60864ab384890cfa439c8a6907f226622f4888467d93e2276c87090792926402226ec0cd07de18fc318821b042e51b436682ce8853413c82987291d7a1b2c4e4437d825225ba126c8f911fa20d44328ae7075e10a2066c0cd0bea19f43d8837d0c22143406685f50cfa1ec40828019043600840158027304e093426e81a30836038cb6d831f1d4913762fa8021004e52dc103841f01cd09363d8837d0bea09321bec63100324ec42ed85dd06f909363d88611049a232caa984dd0ee612f4a4a48cb820a0064015802702ba2a5c52444ddaaa61db4677424d8c22130c2609494819b19f43d881050c62006449a80cd2762290c46593f51292256423840cd9486041433e87b1126a137446585f1020a18fc00c80210056009c06680cf273617741fb843102ba554c28d876d0ae64c4412683c72a71232e49f892886fb00ac082801902ae18c4320837c89bb19f43d898270042009c07282190436137446592672a520c9c1db830691971374010802701ca19f43d881050c7218c400c802b0c82055c4658a3f1ffe09c4a5593f706fb1cdc1be89e512ed28fe082802b0032055c33e87b1004218345249613033e4f9c4908911147e24c2465c105005600640ab80210cfa1ec404f8a490a9a1dcca4a44dd8c7e18c410b84dd0f571b3416544dd8432008401380e50cfa1ec4c138301148618fc31886cf09b919f6082863f0c62086410d8021004e1eac40985f30bea0394c1386150cfa499ca9486cf076e0c1c1938a43155a232c26e4aad8032008404f8f4e9197086410b962a8cfb18543d58019004e033c1fb867d29f24ea43bf467d8f56177400c8027020a54fc40985f30bea2ab406783f708620a5c30a850d091218fc31886cd0a4a609c01086392602039410c86a9099e232ca1791232232400c33e90da955b1eac2ee8027020a0064015815d152f235421883f7019d204e2ee953f03b2041400c802b0c8254f40ae88d50a4610c41df83f70fe617123d5c8130bea54f408287ab005600640ab837d12ee0d0c82b4813820a24d4409810514920084015801902ae56d40cf93e6951f1b349244a498056041400c81570c62190439b837d12ee11c44f24977949225dc501481390261852538c0e51ffd27961a18f0686fb04141be893a8f4f18fc31c87a6902717cca9e86310c821cdcb94850c8f57008401585f5152d1e9e3d588130f4d253eadf89968ccf435488b82df869e199a082cdfb042e0b7c1ef810513fe20e442e8de907322ad445d92b6907320049409819107104166fd83df05be04144a7885d13ca4a04538494f87be253c2ee8cf12b560c2445d842c929f253c528c401256d2796082885d2502566c4f2831f1bf927960828a5112ae4c344f24a5185be04146fd89690bba4c34ad589a3125e2ab216fc1051bea55746fd821707be0b7c54793b310ba5afc4eb89d507322942547cdfb05be17641ef955d0c7219041848a2507fa10b4b0e885d0e422004be6811f03a2072c13881870efe1dec3d8876a85bf37ec1ef81051bea55746d48e05061225a42ee94b5261a56ac27982df13ae2884acc8a3485bf62241ef8a8f05be10a41cc89d52b3227ea702c1051bfb25a4678c63f0c62259e1fb87a58d9a6122082cdfb063a0414b2087498432085c071910321de435c85f87730ee243fcb1a910089bb006401380cf0c7e18e410c97a906e61b9c87d97b909ba2772082cdfb1b52086410b8309064e1e943d88cf104f2027402581051bfa22ec184863f0c621b3c1ef8217085a217454788012502259c4ff8399221e43043a48dbc9bfb086410d8021004e609c0728307152710645124105810a18fc31886cf07be18e410d8641043a076c2fa955d083e3a2c1ea9605040e03541fc876b1cc21774a5a81eb09e602cc08287e710c20b7c2018a9299e336a419387a50f620c2431f86310d9e37ec1ef821b043a09c43548771039e07440258cf11bfa076c20f818707aa0fe40a38e05151e0b7e50982df2ffa28d2702c403151e2a4e2148a93136e0e644dc4a938d8e45845128743152537f60e78163061222ec4ce842d10b649e41048a9e99e3086410e94068f4b086410d80210056009c3d28271039e074467895ab2d0a54fc0d398271d651e9631f86390c62086410d80210c82009c3bf877d0e6e176cac695b52a7a56ac3d28eb30ed537ee6d48a429beb0c7cba1917f013a37ce3d895669b5318e431886410f6e4af430b8da904e21dfc3be87371d2656d42f980e30ed537c6363897e9b7b1b1c4aa4da98f6e185c010802b039e074467896852a7e))) (q (ReplayFast.packedGroup 6 0x4e823d2c63f0c621e9217ac2f5076e18fc31887a505410bd631f863905ea1ba2155c2ab06e5264e2008a0b2d4d0a0e1cc832b050526161ee84010bd2264c21680f3239125ee01080271c99258e2098321055525562f389a092770f74b6f4921880661da487c3e31df5233620c8a189197100c1ff89ee917717cc3d647a7af265d8a3cec9d90dbe2962313c5071f2d16c6184843315320c7c2d889d91b4e263a2d8c55513060f7c98d885d2502253a2aac50712a5153e1ee842d10b6217493c880103ca16642e789ad2e9e27aa26dc9570dbe25ea1cbc0cd14850e462bd82ac840308044fa42d58e4e1c943134257900222ac715420d8eb62552100c2010a4a03344b48219043a28342a78257115222ac93c927510024a0492f8949023e1c841cb8a070bca0834490978b130a106c16a927714250b5610c821d2b3a1ce41c7420d8bca243c10681a90f3a261420081f924ba01940b787f084af153c29282d504ae1c84b9e839112910b5610c80190056047c0ab925f0f3a1ffc16e898524f249d4503840124ba0b546e2855b083a59a450942578a9e173c1ee81d304ae07943ff880924f223f41cb9663140e17946e28e2b0c0a24843ce898513f6497426d855510a5095e2a783dd04ae1ffc404927911fa16c41cbc3970a364a143b089850b523ab42b942578a9e14941ee925f0722095cb314391921e086410688f124f20e440d4879d05ba261450384010bd207e492e806502de33ca1c8c8f124f223f44908e2b140e0e5c4c288cd035a497212bc5cf04ae24847158a07072e26141c888ca8a9f173c1ee842513e60ff43d3854f063a58742168e232dbe1c8442e8863023e200494088871e16095e12b85b18b62281a3d3c9fb07ba5f7c42e92812b7d16c62e785e50c0a34844fd42578b9e5e542d4825713f626141c8c4e32d39095e31c8187039a15341c89570840325a412b89ff005600640af98670b6208023cec219043a425a100c5cf040224ec92f8799100210041fe88ab134628a47158397154916c6c338219043a16c4c0c8399101a22ac51482dd212e2a944d18dc50b0249743ce8a668b63619c1ee8219043a16c4b1497df1346425c51445b187ba085c41c885c84af03344b48a0d30ce2aa2066c9690b621e9c21280cd04ae0edc1f98a03084a033410b87b113ca273c4b183fd11760e5c51a4a03884a033410b8305140628c248dc721123528c65448e0f13a51e9e2d88969084a03343d38a312c091e9e10c85b105ba25a421280cd0be21e9c492842512de0edc1f989e512c7085c4e789628f4f1ec43ac87a693731ec41824997861210b249ac9dd01ba265a48ac401313523361ee8865101258a4be68915025226122d8c02b004226e43d885f32b7223340d385b1003200aca9e815927ce24d22d8c9b90f6217cc4b488cd14761094066802b004256e40d387810b620fcc4098425019a0fcc10c81cf03960d843bf827121de41bc86b837512b516c696485b11c7528ee21280cd14630edc4b749bf804e5b6a466c9b90846190421280cd0f0218c431c821d03b631544b485d90c7e006401386cf0196204c3d880d30c6200640108027230e0354ad58615276213cc8d488cd21e243ec7e084e5137d280e4bb89ce93cb086410d83090852609c17f49cf8bb25f64c1a872110ba385c1b549b993722a7a4b1c5d93136258c4b749b992d21094066821712de0fcc4dc872106d6047cbe6880110ba25dcc1a49b9884a03344b783f30bb25f644bbc309054125be10e821706ce36ec1b2496387e6274a3a4d7c922d90a861b9863104320064010821d042e009c51d81a92c825d0c354881305420cfcbd1846f0e923364c38836b038e0e344ad86d50ee262ec001917d23da473ca9091dc92b7006401380cb12b65e6c4dc47498432085c3b9876f236245f48e691ef239e0ddc32c804529d90a861b9964110261d2214ec29d1f9e0a847de829f1f81116e22d83ad25bd256619592de92ab086410e841d071d25262e697ac927f6014215434383b60d0a498c3dd2fce5f72494c1630ac5249620083fd1315246e08f98a89223179c3cb48cb92c624c4a2a89fa86fb162467b43438f02108c96442018686080449d434386860df45014813863a0c6c4dd454f8a9e27cc50c839f12491bbe1f49028885310a44da831913b110a6187831313750dce10e821706e60edc214836724c6590236ac6d50dde370c85046ef8702373c8d646d5a396373c852467d8bd25d3a214c43f06e6104c20b84150c7e18e431893a30d9e10a44bf89af0daa260a214c3730cfa104c20b85e90852274c4db89b507ca564c48192812b7e26fa214c63f0c621b3c31c8373274619f420984170852284c4ea86d58d8e57d2214c1d506e6104c208841707f610a41f48a3513de0cac53a828126dd10a631f86310d9e18e41b993a30826104421486c72bea275a214c5e903aa0dcc209842913c119f608283730826104420b8415139e2aec4d68a3113d628340ea85ef08530cac1f2912486e70dcc1df843686e70dcc21b83d707da0fc421489b72c8210fc4aa8219043a085c3db87b30ee2273c4e9838f137210242f385d91072240c45584dd8f2e1bcc30244298d8e0dce2e192c907e20fb400c80272c82032c31f964b042e3f3c887843f219a0a743b989b706a2457a155c21b043a0fbcc248b6707a9) (q (ReplayFast.packedGroup 6 0x106239910100824514a7c8fd5096e08a487544b78982075c99890d2808311cc880804101f2404a239c47304e23dd2239c041010a34ec80994f901de3f52020d055008201e4038807d00f6420c7ba913721d600d44534041a2a24cdc0209136811f09b488040418082434c1378f7504c643ac82a81b9006a126ca1c4041a0aa010487582672202023c8a294f91faa08a613480fb1ee9023e82a804121d6099c8808101011d0896a3d9160811f09a47ba404183ae44041388f75008244dc25b88f529ce451488a8473117901060eb910104e23dd40208225228a53e47ea88e704520184047962d0fae45848cd80150e9d239e0dc9150914f59648a8422583ae4404139915904e23dd4239827322b2075c88082711eea4454453803700c2023c3ec87d7265e4da4a78916b044a415494b84b70fb74e3c89b422584e645640eb9101222a09c47ba803700c2229c04787db263a1f64997834f044a08ac14b861911ce0b4c59c48bd83ae44041388f75006e0184453808f0fae4da42a9938b266e44da453c1bd22a109ce0eb910104e63f5405394210ca71bf48b0427384e603f47ba42738cf219340388653226e12541399151013a445445e936d21064154088882284e7013404f911522a219e445e936d04e5194e02680710cf2193425c809f222a4544255936d2e1609ce82a81c72105075e0eb88a72289075e329901304e63dd40eb91370df6459ca3c84bf053d229e329901304e63dd40eb913729ce0eb48ac88258df2459a329c1d7226e09cc7ba807701f245141d6916726561be48ac447f8e064512239c4ad22a109ce0428309043e09041394227894e45420ebc1d7044e3dd4114c49b22a1089e0eb8227224e12348a84227a986194a0ebc6530d0a01bc0eb8f75044e451423991272ca653e48b08fd50452205c3768315049511ce0eb8f7508e627fc23f911483af04048a281d70d6303ec7ea41d7806e194ca7c91270cb2075c40b88e526ce1a1e751916083af1a1403786ed282a092c0eb916705a6404c37580a701d2466c03c94288ca74564343865329c2422440b46878d0e4562329d1590ca61a1e24c91508ca73f54342806f0ca63dd401b86870dda229c75d901305a6029c07380792106366ca0e808e8d0f00dc326881706364d9a329c64d299e131637694e32846404a113c227053f1c0c8ac4227a542404c3438fd5008e538c40b94fb224e1314a5191610ca6239414f91150082089c82a8351252e45aa343d1a122ce1c0c8ac86870e0245848b686b10ee6378c8b5881729ed11fe23f905528ce454223fc68500de20c44128871291e11fc9c549ffa26e420ca5d911493f7192c1358265222a434c875970b28ce545484189f7a0aa20c446149f5837206cc82a8db321052166365885880071de4001877e93e7146cb1049ef802e004c0d149ed87d20c64953878c84af095ca2a49e787ba438a4bbc5f712ed27961ef880d24f24a0442d88a9208610b4380860493af0f7442d885d24f2200492e81af03c527568908fda939f104c8c9493987b224e24d6c3ed2fa126760ed97b6932f1284714498b8736613a4bbc18d261d202e187880a92df17e4719496788224d1a4abc495214d08b632c822c8f570f0c3d549438f62369222cc21908b10eb625e94a686930f841a4435985460d62121c21104850b961d682e4923f0c3c4f6425b8832096a486c41914c9242eb8b96ee919b0fd466f43cb87965c0a44fc3d912850b161ec82c4904f196c5cb480b87d25d623e3c5fb2ea51eae1e889f68f4b216c31e4305882e1ecc182479fae3a57923cecf3b0c051d2627e84ca8c37086c10e8781082e0f52214c9770852078431f8631042e0c24a3687aa885318fc318830912ce25a2171c42107a903b621481f3043243b4169863f0c72008401386e901da45a4171901488530b4c31f86390dd245a436f899d01a62a7a17ac21b1cf239dc10e83d5042e0fc41f689570cce2752124c21921da1e748b6824902c60e041c987488493445c3ce916d047a1b6417a821921da19fc10b90d507f60ddc1248825104e4cbc44f8749083610644c189d913de082421492790aa60b7442d874d123e629431e861b044d1d263ce916d0e92275a3cec23d0db20bd410c90ed0cfe18e4320879d06e21dac3d2879f0f8d1e7611e86d905ea202c466879c901710a4405876113ad202e1ef823d043243b433f86d907f60b4c210841f08321d248b6879f210a1e941ba8a35131659a4aac890b01aa21944cb83008f4b08f436c863f0c6262ec547479f8aa615b48a9913900de547c414887508f2000c24c915a8e93086439c8749152510a610c823d0db20bd48768639004200ac3208429083e10640d3876b210a45b41c08a2d0ab6454a214c3df047a086436c82f521da19fc10b90d5076e27bc4f386db0f3e49a418487a508511e7e48682190e721d0c39d89d7211e106c1c986530cae260c0b187891016082217ac4210846107422989d71306008401581a713ce05cc842423d85ea45a41db823d08661e941b9423d85ea086487383b7047a108420e879f22ce25bc1bb911092df0fec50c89d706260f7c216885d250256fc510423d8f72041411e80cd12de257211ec1050bba10c419f8217219e0864873821d22220d9c3b9876d22ae45348b38377047a122425292972245268e31f8639082e) (ReplayFast.packedGroup 6 0x15dc64f40439b3a081a01ac03122b21be48b38473006200cc0208035099e010c8758f751e520bec45340438066449c01891590c96545c0208f750066449c018915922a2075c869821700c2230446386ed072a508c64f80fb202627d47ea404180624564019912701ee43ac8a89515006a023c8a284bd226e00c48ac80f721d619e402091010066449c4608043098a00fc7ea408f8082023c88040f7806245640209101006a03dc33b9137097a11fa07bc041220200cc893803122b2192c07b86f90e06459c8a283ad03fe010e01991270062456432588c325ea117c29288c126d200d425e9151226e15e4021919122d6415484181c71062044441090d281ef00cc8938045096d010601891590066449c4fd9150806b03dc89b80351eea00c48ac850d0082451207bc033224e00d47ba803130564562020c0f7202651e402040358062456407e91370cee00d48758033224e0984869911503fa3e949b689f683fb420c0368101806245640199497224d03f62608035806a434c1359101011e14348a2408f80620a7a01ac03122b2023c4618034811f00cc893804500624564997820f052e023c3699160811f00c48ac8033224e011402fd32f041e4bd4364967a806b00cc893864b2a2d00c60188f75006a023c8754031a22a00d48758033224e00e402f803110520e543a74031806a43ac0199127007200c40fe886c806300c4869803521d6018401991270072040489b8211210602048a8932b286645148b582250c32194412580fd22c10896019912708ba010c26f84e120aa45841618fd48423040489b803121a600d487580610066449c01c837529ba187c123867f08ba0b4c8b3943522c2137c8a2826d29ce229c8804101806a43ac01991270072040443b81fd8fbe1d3a0dbc07903fa15aa080c035044903f6169803521d609b4a1a9779220100c601a90eb00c200cc89380390cb2017c3ee905502021f643eb92f5265e4da46f0822b29e20d041a680fd228a00c4a7387da806345ac32e82970066449ca798e7f26d21bb401a90eb0cb208442218e6f202606dc971916100620a6c3608fd505ce4cac89b86852a3e4e2c3dd82e10a2e215c38841b7a1d6459c8ce94e881fb00cc893803521d6075c88080fd0b263f548b0804f08ea03dc8094101806a43ac019912700be00e43a7405f8066089c89340358066449c1348f75044e00d482a826321a609a47ba911504ce440410c80fb1faa017c3ec932f0201017e07a805f0d610406019912704c6434c133910104d23dd401c88e50d0e378201ac033224e09a47ba911504ce440413190d31bb6207c1ca80f52026040489b94e70069040624881b6806b45147ba810104ce4402019c0331eea00d48ac822904d243aa114c03522b200cc7ba808f84e209bc88081d721a500d601a90d300663dd415c84c3228a023c89b822911824da44ab901304e643ac132866c845300d4869864d0572122404781ffa7ba44da01ac035117a0ae4244808f226e19dc8a881ff210622bc8c841ff80663dd40ff826121d507fe0198f75057200d408881c703fe45ac32480730912023c411913683ff1514410408f80663dd445b84b9045100ce240915909ea420c0199137006f020499b4033806a12048ac803721a64454738805709ea420c13190eb022245440de82171ce6126c047901300f236cc00d8fd5015e00cca3093790fae154c376943106e2069c0ff853b2a11023e01b90d30902456407a808e89eb12048ac9151006e434c88a84f5226e596c13190ea89eb00d4240915900ae539201bc035090245648a8805729ca44dc748916b222a195c01b963906a25442240c4f521d6194c89b91510902434c75f8577837a4452240c4f5090243aa27ac2b90912445427a85772202434c41288e71faa0adc9ec95092a960342412c67905721224412803491cf00cc244874fac6e454227ac4f506121a74042827a8d63420c6d9901289eb1204184869d09e912063a791010ca6086488a84810d6122f6748916a890344dc33b82b9091222f4841915109021494a8448bd806a36cc453c0f5202520961ca8e91118e53248b5474f8ca644dc8a89115037a3afc12f90d28ca70ae425a91450ca60102336c7032201194e15c84b5228a1c0c88096750ca512de13090d285731a74114c035252e1dea020c6f722cd00d688a84b7226e01048ac915104523dd425880352202415415c90d30aee4db453590eb0ce60dc48b382f325f10ae6020915922a208a47ba84b7226e12c401a910120aa097c875867923460e54463941f22c20ae4b3b91450dee4f2c8b344b7a0aa45441148f75008245642588063222a522c0db4229a2a208a486984b7006a4404020915920aa099487593d122291306a0990ea896f01048ac8499095644dc8a29653075a45843789166845300d41359100806b00d40209159098212da0fec0e703fa532a112d38f21d500d63a79013008200d489b9159044a08a4453422588fe456201acf75044a415401a804122b259b48a842258082456441290d30df2459c33686470449229e25a93f8904b1d3c8098041104a3dd40eb90eb22b203ec37c8fd522ce029c6db4825a2b211ccb29847e8e9f01048ac84b701ea3dd4260c4c308fd12de0209159096e3dd437f916129461ac225bc04d0dfe50b48b044738dfe4582114c6911049)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22442b144efab521b2c47c888509dd12d62dd84f3096a110c2238a4514ee267c2ea86c50686139c4b58889017e2024785464190aa13a231fcdeb12d5159e22484450e86159a31cc1d50892111c2d3881503ed18c610481f70802296a313c31d0b6317543628e22896b12d42d846198886112422385d510a621fc36284ee8b6316c430c84ff14ed16c62d88a77148a57248c6896a8c33186453b461f948a186e1828a948c3307542cfc4430892111c2ea885310fe15de36284e6896b15dc30a8443088a44e425a91288aef10040ea87b10b622a842bb859e8b774ed452245b18bde2a822cfc449088e169c41f92ff10ca2424c1a86f50f2d164e04e81ce8aef175453b454f8bf255c22a2c3811bbd14ee05f974f01ba0c54bb344f588e613c6979890e870f546ca50838689c3111c224882e89bf1064aef44dd87d62ca21bec5892b3608cc47d859f110e0df20ffcfe513a907f60fe81fe89b7013cbce8158898b0c7c97244c18bea0a7c10344b787b6625a240c5e70bd230ca23fd6550b123b5223ac31121c911ce2e5919488bb156c2ab90a882af00bc0ab815d018e29ba226c3f703dd10d61e092ca8867218c443885b24ea100c2f385cd09ba017a214c7b109e10ef646788d124ea4a04bfd43ad8a0e580201ad0a9215e155c8554019803200d21cbc0191b650e5600c8db886ff006474043758032380a1b9c0191b590d3600c8e408687006471342f580320ef2170c0190899006e00c801a85bf006467142c3803216ea15cc01911990aae00c8baa85430064396429f80322a8a14dc01915050a6600c890c84e7006452e425b803228e2125c0191435092600c89b2848f00644c4423d803222fa11cc01904b508a600c8754843b00643fc421b80321fda10cc0190e25085e00c889a841b006434d42018032190a017c019005d038e2d4820681970f64490402b8eb25b22010c40d2519006600c802119e20a82013c5dd27e90066010801906e608a41f780b330921af42e1861b0852391c1558963047a36ac26d401992d2290c00c83dd0042085c214842d10ba4ecc01082a0803300ac01080e300320ff418e895a803300841b98019004e26ec4ae881301965e6a015c021040208740158a59081e10344c7917f13b100ae10e8201041a00841fd8019043600ac2028407081227644c78a591d4a008410c84292206435c3cd837f0061087601083fb259d08361068a1884030fec01084291c8e00844b484250c7218c4320821d042e10a49d990bf1c8a217462a842f05be0802114c0210436085ca2f8372844f4d0c93d925a844b17640c74211a1862172107c3d9132507fe8228fc483fb3d548228dcc83cf179c07b41d787be173428381058d8e4a0a07ec40d0c4d03ee20685cd0c4d03de2838f7e819b1734ab1959a811f0cac3f640638af6438a030c3f321150086031808f00c200841cb87b88043008418f80610042018c07b820d12d2176406683df0612086c10b897b124a388c216854f0d7a217405982cf07e620e4100406180c6290c0318021011e03f4318863f0d9a018405983f703b20c2410e821707be03ec0eb88cb020a10b4aa5885d06ce4a0439095bf2c3a174453d41d787be1e041a192c907f608f4216885d10c24a043f395bf129e277449a979f2e9103f61fb81d90f721e041a185b1259103ee18f802081db1b142ea84031c45023e0108063011e085c73c8e770c7218c4320821d12d203b41248c550cce0802047c063004207641fb80ed04921d9202dc4211175008601086310c7e1b3c07d91628043023c0ec8063064e18c431f86cf061203f402d878108424b241eb80211376294c36385cd0a0e4a0c36c949f149a17947bf4021841a271401083fd14490086363878103b21084964821b004e008400c8ab106120f5c10b90cd1cca10b4711885d0b9a4a04506878906920d5414c904f03ce3f3a07ec08f06120064010802701ee03f408287b119b2552c4e987211392040620185d12c3903f607b808f0d8e0f7c00c8021004e04141fa8cd92a521c840598789116223f41d78865314903de0318a42811f25a455e89c480c7018c1f783f107da10d4318863f0d9e085c8b186c71b7a199c4db40638c7e18e4318806301ee0c8c047861b25921b9c19286cf01fa260c4d7881112fd03f62db89be811f18fc318808f1cce0c94367408f83b603dc04740fb8d8e271207bc32303e6018c31f86390c62190452b80f701ba375c6ec92c881ef03dc4f585070bd23dfc19289b481ef1edc17a408f864a37c2031c6410c6218fc20a86390826295c20b89a308660c943678063135e260c6b3897e80c7278406e9037206a1b7c36389d280c3086c10b83f7059d017e2e68e2280bb49e493a82092b1259a2020c1b503623daa01cc239189900d607080df005e2a8cc194033a16e09ea018c0350066449c0189159094a454201ac0411eea00d489b8063020100d601a91010066449c0208f75007200c48ac915100c219c433c867321d6459c88a82f3010659d40de92f92602097c8b0960f21a6599c809805d193e017c3ec40618066449c01891590c9652648a880411eea0184809807d011e03dc7ea857728c103de01a910100823dd401891592a024efc33090ea811f00cc89380312c924562030d1510062456401991270c96509c0208f7500624564019912700ba) (ReplayFast.packedGroup 6 0xf9475489b08d8314940a288ef2a120daa277c56707561494215868509de1b02029c05327511b062e6853714b65a3c4d881cb2ce617a40b18a37080e18e229bcf3d148913be39085cd08861124223811f028a3a4429b8e4b1116223442988f70bd2566c4c38f01142910ae2b383ab0c7e002e54584ef14fa15ec54084ef0d8215ec2e686250c463c043ac80310e8e23a4a35800b02f317a44cf400b87be06a44cc800f0016112422381d50802214c31c885b02f20de421546c18d0a2a2c1828a408d0b18c479e8ab70af62aba277d6911482051c2e684ef0bd21004b54863889df579405981ed076e4c342e686852c0a13ba342c6850d0f179454a46858b9a07b41eb8449088e141c3b186050762460a1d5c56707562a542c1857b0d0a1cb430c8a408d0b179c54a86510d0a07b41eb90288d0b2a542bd8a908ca3160c49b4631949e15ec525461987be100c2f385bb8b9a1d8a1d5c3ab0bce173422484470c3207b4bab83b707ae1c84b0285bb0f1518661d585e70ace2a4430c81872c0a581c1db83fb083e175c318807d01ce029c0f785ab27e61ce43ca890325021942318c5e70892111422385750e721e544818e511d1d18662c381a90bce173430c8145023a57040598631039607440b1818b008e00bc0638685081e18e2342c4430e26260427e88588c634a942d485ab023a18c434289948c63179c3c885cd0892111c0ea840f105e240c40687950e7215cc0b186308d0b570405981450b9a13bc063839503a116ee2dd88f08c33179c2e6861911e21946acd8a008c33112422385bb90a607544cf43ab8ace24dc2c685891522179c2e68449088e0eac0ea857790a6153e4548ecc8757177c2f383ab07621024201854f13224bc44cc80b30c31153eb0780ab14390eae1d585bb133d0eae28d85df0bce173422484470a9e216c42e927510a64a043ca83ab0f161ce4390854b02a2267c28d85f930c61944b0c821c8a9f552c2bb80ab13f218f451e40ab8bf2552c28d85df03b2153c94284310a9207ac39883b7077e11946cf8207015608722a7c5f90a3604fc0a886512c320874017847d0a9d19462fc851b0bbe076410292871b5e08741e394828aef261c31e899080430a0401045678aee12d42e685e70892111c2b346498e423c0a30fc4230ece5e9a2bbc5771542194430f46418892111c0ea85e9231118fe27d86488baf061c0a281ca8b7717e429344ef8886111c4c084ef1331167e20f824b040515de25a85e50892111c2e685679cb646222b1ca8b2a86288a2b0c5fb0a4d14ce2e6860284330864a2c45318f720502293c3f1082a0d32071c41501c652f2273c0eb227112d654d84b389662a8429387110c7d12ce3b284e70886112434285eb0ac2074c2e98563111612cc25a857d0b76175c299853102c61d0c08f81310e421fd44c68f03130d12d62f584e111221d9427384b5132a1fd40b185bb0ace15fc50e955d125912ce34285eb09ce15842e981d309c220342b187ff0e221d9425a84b32d4e5fcc50e95b713f112ce2b0840f0d0a17ac27385d303a6138440693e30ac6222c43c81e10d0e110c22484450afa12cc2dd85d70a6602140b181730e72047c0e486408ac31b0434285eb0e221d9427384b50aee297c4b2857d0bba0d0c2b045778d821a142f5876509ce12d422184490b3e07542bb887f1106223c44687c70bba0d0ca5e8995023e15f429947c78eca139c25a8449088a257c4a8857d12521fd22bbc6870886111c2bb459f8d0a17ac343859e8d83174427346878eca1edc27986148ac31d94273844308921114a5e83f1023e4274299888b111e158c2b081d50e862632320c76509ce244c493813128ea248a2b1c449088e17ac42944e78c82139c2b18a5b134e292a320c56315222a842f995408baf112422286868ac71d942eb87b70ac617d41a1953d12e1158e34285d70c821edc25a8449088a1b044ca89a512a2552c1f89691130e427448b898d0b0a05ac20488f3108e158a360c6c10f8e5a4454847c78bae25aa360c40f0d0a175c32087b7096a11242228937152225ac531816907e216142b1954b213a225c5008a27109223ca342c6851529190634285eb0bde25d41a189a88baf1a143b285d70bc617acaa08aa68baf1d942eb87b7096a190420781d30892111c2ec882f107e240c47d981b0f2919060e98449088e265400185d90e421b022ebc7650bea1a149da954109e62a9c2f585d714f916ee2f585ba8baf175c32046858d0a1d962738a448eab1edc7174685888612d434287b722a644a4ada808708d6456c02684b11eed19062218449088e074c05f86408e9f5f342ec90188e5b29f4b4889328e272664b4789328e23139c3db8a448b77112422285ba8dcf461ca3c87c68d9f4a0440097cd12364a72360c8532ffd1ac62ad96688097012c2e244e789ce29da1bfc3f724ce031c21880c906fd1a6e28694b48d0f1384a864685896a298a324c443088e1922336c7b101a5139e25a8443088e1b142ea83df2b7e23e444284e709ee298a333c3dd073e521ca8d4661863a05da293c4b50a4e1b1453b452794c629dc221844709ee149a324c3df0baa192225ac4b50ca3194453b465d82d6227a328c3df0baa1942329c4430892174c0958e0b2fb90dee199837a8ca3110c22384ff0c931b14ac195be8c870cccabb45bb89c2)) (q (ReplayFast.packedGroup 6 0x51d41f28c988b4f2fac07d8c368aef03dc64145658bd2369c07b8c428ac7369c58244e79b4e334a271c5070b9a11245ec85e307d21b1c2b286d92505138619084c111564a0427083e529a22fe2270d5bf184513062e684b58bce3b32228d20b2eda329a224c0f717b1111e3d996ea888b107c745820702fa092a219c5dd2a5210c4027841b0982029c98c442baf7a5704053829a87af100c189926b2b250ec63db95468347045c0d143ab86260ffc87241a380fe068a151c6f530c904d6199956f026905e6219983482c31144b444135901a240cb34981f0411003e3db909c80171a5436040058ac62a8409a8a91000a194c49b800f1e02002a002c005148903e61b88ed90da9002e151813501f2001400584b50b9e074c224844707d605e48c488530c621ffc45488f10c0a4a743c6816114561c04b9242a382f2002c00781350bf612d42e781d30892111c8c49299076104d609a80f9001e0a8c1598199000a29147718a26854704d40d4800b096a173c0e98449088e05e41d5918882f31a1c25a4135801612d42e781d30892111c1f5813502f20a8c2f288530ffe22a44788f0b1a421812151c005096a18fc5274179801612d42e781d30892111c54085e50aed04d6007853f126d03e607c8937001612d443188871c562a543118625096a002c43188871c56158c30e81350a4a217440085cf2a364a0494e872b11b223843a38759006104d607c885d1002001400583eb026a292cbed892a826b2a4407c8653126d03e642d800f0846002c25a85cf03a6112422388530bca581454a400f81f2267a002c2a3001612d42e781d30892111c00291890bca003cb478a94801f12d400585cf0892111c0e9800502f24622002c711060a001407c89a90e22105c2fd8207088a1ecc273884a800b002c38882a3035212d42e781d30c4a003c00284490c3a111c2f2857b0ca220fc47d929d0e421ecc3bf877931760d4c1eb813485471c44151842b09690a8e38884b50016173c224844703a646242f2861a81f3002c25a85cf0c8212d42f4800b0b9e074c224844701f20fac2d3883f09c2202447d88ab253a058454840f9896a17a400585cf03a61124223883f11f60a8cacf80f8854712d42f486e681f3002c1f580f90016074c2238449096a173c2f4883f11f655e207cc00b096a173c2f484470892074c2a6883f11f6598c00584b50b9e17a4223844903a6169c40481e50166138445586050e26138c07c8a410c72102c20389df144638e478193d913820a8c3d990d48c73002c25a85cf0bd2111c22481d30b4e20240f1863902c606bc0e5893281f3002c0e98447089212d42e785e909c222ac2d38865102a03e2389c4b50bd2158c00585cf03a6112422383eb0b4e20fc270880911f622ac0f286051a422a2a388c56315411b9e08f86508ac71cb438881a9096a179c00585cf0892111cb0a88ab0c0a074c41f88fb0dce202448187910ea6078c0f2811f1a421d743898999150247142b1475d8016111c22484b50b9e1d4c38886e71012078c08f9615101a2a323a9c3eb00151d3e11797a28e2324dc25a800b0b9e112422381d30bce46242c486e71012546c396874f081e102438889a50762281451581990ec251d2388c00b096a173c3738809074e07940f1811f0e5a179c22484472c2a22ac30281d3107e23ec3a987111a4227f23a9c00b096a173c3738809074e079420485e70892111cb0a88ab0c0a074c41f88fb1a42288a3a7c449088e12d400596151206179c3cb85cf03a622ac302883f11f61bccb31472d948a12d42f3800b0b9e1124223961511561814373880910ba0f74201984b01fe10b2388c7351e051b9e00584b50b9e074c22484470bce169a360d30101d601f477846858eba1d4c1004653896a002c2c486528ca3002c0e98449088e1d3a2b3c3dd02e617b474f45618a3617ec2b9453f830e0aca274c09728ee12ce048802e841717e410e820a801712cc0058a9a88871ce4425400b801625aa1d8c3b10b12110a1d8c93d0b062a9a1d5c651152902ae0f683b72c09002e2b383ab001602ac1d884e90b12160c5578305154d13a64a5893d060a110e2bd8940876302ac1d8892b0c7e24ca1d8c589149618fc53e40ab8b9a02ac1f884430b1a160c1d88aa1060a1ecc4d48e75213a17a42708a2f101a4d0a221c3f112960c143d989411cea5bac84e85e509c2245c493880d2d4d0ec62b084e8815717342248447088614fc4a5892b0bf6108c055834d12820fdc2f2891d31361b1c1d892fe8a7f552c2e6858d0b0613a42fd8423069a0fdc0558a4f141227341cf85378d8e27b2055c5fb01561d6428d84ef8dce15ba274ca7301562ada221d54b0b9a112422384431362252c52d8a1503aa17a420088530f49110eaa584430b9a112422384ef03aa17a442984e110b62034274892b12824974b53855b124e1d6c01844ef922e160c4d444e98b06293c504839f2f65110e15981630b9a29144cf84010bd218e2215c9370b06186a07cc5e90b9a0f7c2008605085a03e40fc400b8856159c1d5800a87af14fc46f872a8017002c1eb872109de17342218447261a5a44af280b30a6e23e444284fd09d114de4a495ad13790f5e00584ef2d2207b4bab83d70c7e3d0c52744ef955e3cf431f8a4a8857159c1d5800b0a4a10ac34284ef0d8214dc52d8a152d1e) (q (ReplayFast.packedGroup 6 0x1c4672783ae8c7313fc31c43af875e03fe21280fe8297052c0e543af9b160ebc6a985cd07be141c7c78c2a8c47167c2d9813721290ebe3118d530b9a0f7c28383ae8c470e1c3118d530fae0ff46988631830a1d6caf146239b16354c311871085f30ffc17c46238c46354c28386308fc70fdc54346238f72188a388c3df0e2210b442d9279185619f4663438584860e123efc4fd0dd31b144aa4141a5a2566a07fc0ff1aa61ba40a087b31b2e1f7c6468abd139e2f1a3efc41307de0c84c298a6d186a0bb45e346e98dd2273c2b147dd905a1d723edc72d0eb91ba62e6841307de0c84aa3985314da1eccc3e86e90fb34b4c3e2c8ab1d991ba65ae84e117911b562e68605112a56a2343c5e9185519ce3f58764856b19cc61542af855e0ad41ea45a78e523df2215c42b018202fc5b7442b98f602f45d940ff870e10ac07f44e78dd25b22215c42b0daa139c34385a71869139e6cb84e7186d1b5679e87b302821f143738da70da91f165be8da716b910ae3e2842b0da6187478c47c58a0e360230ec6c50d8e31ea215c3ef2fa21ecc28793cd0dd610aa2d1c14301923e8a215c9f1228103fe6af8cb31a96173407f95d3231a187460a8c6d17461e0421181db0bf60fdc9869299250e081c6ac8d1901aa10ac20283a719d61b641f2959b06565b2481488fd0712168cb5e8856870f0e1c59f471f8802189a2c6c5d120850e1e2c6871f070d1d4e1ce8e948e57193c39588dd0ea516361c3858d03ae1f143e487d7863a1f1a3e4c403080230da3e3c3df085a217494095bf1ae91f162f987b10f89114620084508f8b1b046ba458d83ae16341bf83870f760c74076c0ed0e271c4c20181771ae90dfe2ee837e8f770c743d887ba8f7f1b045d947bbb07e440a076cbb301da2f2216ac6eb13e243f2002c00505a91ed600287f08f5b00143e44243800a090a3d2c0050f7d00460028010801b00140064765800a21ea3aec00511391d4e002887c8e8f00143dd472d800a1f1238fcd752dda320a2c6c387084a075c2c686d3064e1c7c3d897088e3f0f7c18e84e310ba4a04adf96c718f51c4620083ff17d510ce1fb84328b1b16348c68d748b1b0f7c2c6831d0e2217cc38f471187be0c74388871f89c6217494095bf197e360c4978c228e23250c3d886c1197e34a461183ff2d7e059c73146c1863a0f7c2ea86c52aca388c36c83fb0f5916365dd85f50bba0fdc0f7971d084627c41ef831d2aca35d21c3c387167d15de05f8638870f16341c38d52876b0fb480b41fd83fa3d521c3cbbb03ae1c442ec86c10daa0ed438985f30f6a60ec39c918d1a522af42038167070e31ec65d8cfc876b00141f581d305da103c2bb87ff1012201c93c927511fa5db4b3495c5253a598c33d86ab0c9e1c343a688e3287e084c10a83b48e232eec0eb86e70e22576436086d48e232eec38881d68e2746346c147118dce1edc36086d501ba1c443da836f0be660ec0748ff902ce463469447118ca202fc6c146c18bea1b02373d18d197d1b568c68c228d831edc4d6953d02b6415c094812b1a150ea636f83a78d8a13fc18a900b0e0e0ea41d3928a8d734984785458d8b1a354c0eb8c2b07e21edc84e81a120b64212343d5d9198d19ce06e8cc68ca70c944e146519b0613fc6698d83062a175436286388c9330dc6118beb0baa6162320c4c90d2a52aa31fd50b0ffa467a31cc0dd020e1f8c3f2927911025534ba7458d83ae0d0c6a944278bb2546a0ebc1d71b150d261ef83ff084e2174c4d86c705025a4c2ce834889c75afcc1a8cd2875f24846c642f987fa329a0ebc50705f102ee18b85cd313614dc0eb8a750d8e0ebc1cf88f911f620d43e8888715ce31bc3858a470176193411586730b1a4cca17cc4e305f20c740bc8d8d063a18c66ba83df0b9a1b148058e230db20ff4b64875b1a61138e2718d528c4b22ac45998193121188e37589f122d118766b080fd1965159620183e689c7362c17c84e3088e54b42b1c61d1775138e27189cf0a0e159419083ef17764b4c45585628acb15945b7918d18f515deafc97cf18f5138e17c857709c5187655e8c828aef111c3d980d30bf6212cbf8933b0f0221345dd8abd082a076cb3786b919060fbcbb7871f04aa0cf2271c2f9167e138c283857719a634346c1831507ca27c4ab245778bce15dc64c8cbf0c370f9481445778b9a46922b2c0f70bce2af45e444e38a0e173420a84e32a9629b41848565234a331a2b2cd931b06162436289f11e95138e5dd84e30ac63e1445545638b9a18142f38d8c89c7173455e8c8f234a310a17ccd8b0b9a30ac2f482f888a30ff460342f985f21004224c3df0ec50be617c8d5281ff369c65940f1929a261407880ff2bd90be66c5845105f2121c22444e18a0e4e42224c5e90aed0be6228844909c22d74271832105f1138e5ec831b09c5138655e957b17b11126c3e8c3709c21122260d2d31155114622885cd098217a42b1861b03b20fc46d385070aca181445488ab197e49e494086c520524d0c3c383e5194e1c8464c953106665ccc845461b8ac617a42e68da716fa141c1f58605115222ac93c880125024d0c0f1951b253a329c08f8649193113065f5831509822d74271832505f1138e3d984e289832af4a968bd888a361f42d384e70ac61304454927924ea482c10484512cd232fc0b187392052) (ReplayFast.packedGroup 6 0x14c5c485cf07ba03c45fb887710e21f9445586070c0a179c6848759230e5b2406a96bf063a26ac64a842d085e06f417d83fd16220b7466e48838c0e21ee296894890ef2174438c8012ec633e2414cbb90b0e2ea2409c51b0a22451c3dc85f70eb20acc2b794f5010244f4a529323228218a431986f10d9a44fa3fecbc51866016e18e805a8f470374657418b8ae615bc0c594a48ecf086c2a544ef8eb213ba254c7670952123c77e44a9a25e12a47b34767a232447c24e8f648e9741dc2a98031070315d497c90df00d61a0c1c0874b11d220aca4746c18eb22212171c78105120b8a352c6c5208515163c087a32ede4d7209fc5fd0a2604fa175c5130a0e48fa09fc5072275014e3f583f700a6177c92282b3027e051c3d480c703e104fe15987590bee146c2b780810bbe0bac92283f70a1604fc0ab450b87ee10c2271c5e92b650d7628386c11825065e28781818a0e451a029c7eb0eb20fdc2fe8053032e062c0c042bb81ba33120cbc7eb0eb2014c2ba819700fa01dc00982bb282621e42fe82970a1600c42268c73105211ac15b907721be3da488d90c70d0619642a242bb8fd61d641fb85fd2f12065c0c0c181044207a40c082211e0217dc0a181c70f521a5c2bb80e90112143c17b96e8832f1d642fb88790ae6148443d40538fd61d642fb83f70bfa065c02988290a1644ec15d835d03d210c482480c92a1616ac88d856f1ba6020404f8f6886bb17dc4be87fd22360d7404094a52f564c421aecf69227600c414b856f225616ac4099443089a0cfc4388397265e31cc1168882857744ec3ac80310bee21e42b9857520ee113429088132826542c1108eff21be446c03b83811ed206cc2538b1880a71fac3ac85f70f020fdc0ec84e326720d740f48431019216ac2b7808104424e6408b84bf00a65b5425c94e50eea31cc15d85070f4644fc89e86f1228112fe3ac80310a0e1aa489d911b2092298489e435d8bee1d64271811106ba4d1402b876708e24c44352847d00e613421aec5f70eb2138c088878107ee07646e88081033a088420e876706ba057425f801514e1138e2b984e31025065e3f587590bee5b244448885104a065ca528876910b22142ba48898fd60fdca14882503d21fac3ac85f70bfa50a4444850f032e0fdc0ec888b1d22015c446d4e50ef5222e3ac896f08461e04354835d89a6012434b815d07aa0d743bd4889904a21de43b856e910b5b24a3c8ef091070adc86344d98d6e02bc26c488184f254242674767883a1d9c1fb81d92f7a422ca77828b0336064c017487f8bd2307a43ec6c5062a1c1a271c57510f211f4271844c90f7088422648798b56535243bc5ab089921b62f3861a90ab0f24b4d476986661da462a465f88e2542432f86652dad212eaf0890a86b7001c1ad4849abee265c79f920e908f100c206988e904b031c41248318d421a94100437d825a0df2416c6290e6d20a628184fd1ac92096064821c84630a2418f8230871b0ce41c6481f804a1484a9c423187ee08c240ac289063e4afc40f97d5102920860c694d6903f0c7c11780912bd111d61ec8474874b0f641d247a983161ea2110c0c704412056063802e90270fdc2d58521089a10c4064815c9023189c67c444180ee11023fcc4fd1af11fdeacd8d888fe33524acd8ce48fd717f43eac5070fa91f6e144831f058d1f5e1ef89208fab1ee4b6847c987865efc34b47c78b92172c61047bf831655f2360cc0f0bfa303428986c08f5306040174713830204dc0e54651af7a1942388c69707a91b9e01783952bb91b062c397c28ca3051408e95c10c3b031c017818b039516d6b4785f9082a081c0c88d99082a5efc1fb80e72e3a00540ab8fa28b4f49d48d34577818e02c42d6844c8ac70e6c4ac44e3818e0ae2233c7e32c0e061c2ba896f27e601f42d5802f014e1132228c3f72ee110ae2f487d50cf90ebe074900686f30de42654387803e004c0ae41a383460bf2152c23d0f51088e41983d907fe0a041528cf48443032401740ed8442088c3ed400b81fe002c18492bd01d903fe07f80ec85f35f3c979847283c3107c14483f70fc6010c2cf824b053616d4943404382fa04dc02140ed80160c746a9409987c6079202dc9851299002e005805b075e0c8c95e405b80160ebc9da84f300b6026407683eb03c20be4aec86e685f32facacc8c2283c317646698d83186e1b142bb40ed83c2105cae683ef0ac502663db81e12fa20fbc068842b0da618747f6405b875e002c02d84130f6e56c45dd405b875e002c02d80e9056a1edc80a405b8bea0d0c20a8b7d17661edcae695412b7a0fbc5e08b8b0b4e2dba005c387075e03b40058d530e262eec02d87c90f8d016e2fa841f250e037c103829b2aba0f7caeb837f028618748cf80b31aea34146988c832b7e0e64126400b9286002c6a984510f8d002e21087b12912016c370823d0d4e0b7c0058df308ce026426742d5876e5c72076c2f91aa60b5407642f985aa0ebc271894305f21ec42f995ab2a7a171c1ef842d0d82454cb0e87bf10ba35ec400852d03c5138e16a8ba3231a352a16ac711075e0e1c271832705a90ef61de870689c7575c27187d68c930e540e744e38bba113405984e310c21f9c3f586490ca224bc38f8cbe8fd7177422680b3042e4e7c0c184f32fc252da3ebccb319d635846a586df1785)))) (q (q (ReplayFast.packedGroup 6 0x8b60ee92410df2491a0eec6f50dfe490a09fc1dd119100a6029832500520fbc09f86a7051a09bc11696c12a6a0b2a116c13f051a09bc351877100a6141c2fe851300521734192830507de0b34b47809701224e944519323045a15d45f3816305f50b3628984be851b17f40298513064a00a4146968f059a5f8cb7442d9845e2acc95f42cd8bfa014c28984ee851b17f40298513064a00a41f7828d086e5ba420a97e2851b0c9425f413f80a6141c2fe851300521734192830507de10f4b47813f01aa5f8cb5796570a064d4c95f82c7059a251413088a30d9a0b7431d833d2ede0fec27190f521be450416c828c8a070c94b74413f80a60c942fe85070a260fbc277843721ea04fc89e955f200e0f0c281847f0591140e998826122363b0486f44ef864a31ca21ec513064a614425f97e3087a5ba225fcc7326a23a84baa447fa62a209c84841579606037457040298bfa143c28380290b9a014c65d83050dd60e041f786512abe10dc20a822d02ad0f3e3b884ce87030c9402941579606055c5f3436d8b5621e4ab0856e8053014c4e7802886bb09640cd8550868f16f41a383d4805300a402983050bfa141c28786eb01d2401c8a0835d051a17a464a861b19790d7606e823a816300bc11080b085f717a430288a924f2082466541578bd21814454927902ad0a365f78bdf10da2f92116c507045a0c548eb823b8dbe30ba116c5cd08550646145857682af4d0c651402980a60fbc2fc84152d1e081cbdf882503223e8c0ab8055045a0a24014422d8b6a014a0cbc4b1094a3e220aac3eb0519014e02980f18bfa065a029c0f100a60bec2fe87b902aa162a078c3cf00a60bec28f949f0eb209ccb8382fb00a6527c28f82730e6608ec07885fd06ba14448638759067e0a5c42580312286446c386822d103a237432a913a86bb140c69f428d9206236c48442779a2e344c22a8d10836f1e8c60840538bfa1ee4078850700a617340db8f0104ee17a430288a924f219f45ba918d195909de5a9918d181d06de1ae87590bee141c17d83f30bfa09dc28d8735036e0acc1bd856f0a1e11ec72b828d06661514bd5428d87e64c4c988822f06d909de3ac85f70f02141c17d851f07e6014c2fe85e10a1e11fc72b82772f56422cb83828c84ef17f42878e5701d21d6401887910aa609dc1c0907684ef17dc3c082770c0e500c0ce881f097e18ac238435d80a617343ac879101e2141c17d85fd0a26191478084ef1d2e1d2c425816306ba132c2f48b911a2614ec64e464581e2141c2fe813f10262c8a1e7c5fd0f710a361e183cf051a1da432294188c0f500c9a744ef8c861ee226cc3df205106de0db87b888ff17e40ed918728525b249de84d90bc2197c2e285691ba10dee28d856f0102504213bcea100e63ffa078c5fd00a60dec13b82fb09de17342c587b91cee092423f83dd01e221c443d866088ff1734283847f112e61522c5c5fd05f6147c39a851b0bee0acc3ac949f0ade141c28782730102204c72b823b08c60924bd193110a9913be029837b0b9a2244283831d12a62d345ab83ff0c4d0dee17d82770bfa0dec3ea8155883e17e428d8781230e5d1c12584ef08ca05521bdc05305f60dec13b81b70b161734283831d0fae11fe44a8bb6836f0dec2fc81db0e6a146c1f987810a7e0acc3ac918708465b242b78691036e5c74a1b88552d4109de23f85fd00a609dc41485cf01e20f7417d86070ffa1ee473b8249256e21ee20183fd18151ff6a4f86d90b9e03c41ee961f183d181e42e886310024a04443925f0c0e1ff428388828ffb0c740bc87fc90e321c4613460790ba200492f811f0a3e527cbb4827288ff09dc41485cf01e20f7417d831d0c0e1f942168be908060ff42838bef17c2190c23f8ad68c0f20a442e880124be173c431888701e209dc18e8be70a0e30a41ff86070a5a587232dc3fd15f912d620183ff199509de25a882907ba173c17d82770cb621ec52388ab115a20043f397dd0a0e0c7444d8921168521ee1bd865b07ba173c43d8507063a10b449083fd1a6921ee42e8801250221ec92f465b8c3236222c5c3dd0b9e21c46bc8d3507fa198213bc2fb06f60fcc0ed841f05125aac3c09187293e0b8cba380e101be0bdc13991990072092c9368f7b0cb609da25ac82907ba0bec1bd889d311212d42c588b2896b0bec1bd889d311220a42e7831d02ee12d46bc489d905217f402991870a0e143c9de8255273a3c047e48159017e41246b9812b1665226e20f8289023a061c9a6824b01aa05240e680851ef60c240844829905222cc43288ab25020bec02985cd07e65afc8218b790d7a08bcb8a4897915249e42fe850716b2143c33e831d21ea0c7c5bc48298b9a20a428380530c0a17a45ac48298a0e0bec02988290c0a179c5df837b0eb20c745ca83fd2c3a1c84b90489587be0c74313900b07fa0ffc36c8b99293e2dca414c0531052140c5d448299052181a17dc2fb00a62e7c444d18d1a8d1f961888f7885f7141c02982fb0fca22242e7889181e2222e8c68c1e91132d64442c5e910ef0f6420085ba8fcb0bec3f285cf10ee179c201844890ef173c43b851b2c42221469a83fd07323a546bc48858a7e0c740c7918d166521dec33918d1ae51f9617d80530b9a0f643f28bbf10e3179c20187628fcb0f643ac96c90db20c748058bae85f7) (q (ReplayFast.packedGroup 6 0x6e4827491da09640e40d98f5092373e6cb9c84991f21245ec438f98922702040cf490fa8d2515c39b490d93de4f92485c4d50f4908762fc821c92130c3ca8948fb85224b72152c6330dc60a9232ac3db0ca922d620188b491e71754ac34717883a1c5a142c139029200ba10ac3eb0656048c39283530e4e1fb41c182850485084e109821510a1239e3628fec91cb4b44ac948e38bea50a4211894312e640ca276c4ff09d91956ad7965f0ca923862fa954091bf106412782291ca5152e2ed854a91bb0fac6fc48db87760a3cb7948d9a5465672276c9a10b3213b22b3c3990acd22de90b9239094e3e6a427c6df16851ed618a831d15fd0ec65a087b507621b4c42787b715e2228e3639162909f1ed41d886d30f6e5b3a403c0c1017e2b021d8c3b1166518e605f80d50d710ec636285d5076218e4403952b068657240598ad709da2ba2403c3b10d8a213c40388b70dbe1edc8b188a322d122de8c68ac2909f0c947ad46398f6e175436283b1109e5724a9580b30c72458c45191690dbe2c0a31ccb09062a18e2427c84f231a5764561484fa31a2b4c561884f01ba1b641d34807a31a2b4a047c3e5011d1ed64038b40821b04343da4807916e2c9c4038b32869b0fdc1a648af83b20fdc17148078e3e250c1ef95bf11fa2194b5f88d92dda236c40388af15f9236e4578aec900f0f7cadf88fb100e1b142ea837f063a388c1fe9763158d23664578ada919f1ec4af344298eb210a245bc8cf11b22d245968b3b07be56fc47e88652d7e2c24313840115d20dfc45b48d991b22c9a467cb4311b2233c59248d9966623462018626919f4634564487f82d605a4601469383b221fc1714621b0d60b9c0cf412d8c422e1c0968bb08c4304a40958cfa88b71d6cb648eaf0d260ccc0ed841d0f0218821b9c02d08b635d42c185fd0a0e0dca466c16b02d22ffa145c7350efd018614580612ae9232e14786e8912b0e9469a488d87b60f6462c487f867208c412584c48e970fcc1448a6913390da61e483bb06d1197e18484de8b4f08c400c84c48a8b22ac4008f0a88b713f4016800b0b0617f41b9c50f22750d762d388a886b700b400542f5aa86328a16cd543172905462f28d8c805b18dc0168b32829f09241e982f4805b18dc4658029005a053c1fe874a829f02ec62e402d805a053c01488cb0cbe18dcb078150829f18dc465814f040200a41ef85cd0ec6179c446420188060ff4696414f805a066446582d90c6e00b432f814f0a8a100c10042d98c6e232c28d9621032608062e6887f0891054643f814f02a208042008c2108b62fd2100c5cd07be0b641cf820085b3626c62741518eb2527c2fb851b0bbe096c0a8420185b21e720c9c4030802309a0a7c761083207641fa83730666147ca6b835d10d208040c982992782053c0178367051e0d6a446c0bb18fd0546942856f0a8e0544446465f8c6e2ebc31b80291196197c60f960f112a0ff469248958b9e626c63b465f87ba173c2f484010cbe180c3ce88950559232e46486371a8d232618286371af200b431b89cf0a0e179c0148c772c022eba45fc5e901ed22f65789601159522be1fe86268a2b145442946378a0e22ba0ccc1990c6d22ee2f38d56915f00a42fe88ae916f5bb457c48af8a1e1b4c362913e914f093c13c46e988324e1a32fc3dd0dd2197cb1487ff036a3852374d25f07ba197c0dd96288b1313ec98242d98b1235ca016c02d197a173416c45a18a0e25b453a42d9805a0b6428391a5060a35e2016c4fb005a03042e585a0805b00b40148c3e805b172c16c86e90856574c18280290da61b145ee918d0bf22dc4293802d2295227e06097ae913b56a45ee489b882a29b244bc0bf01822daa44ac1ad13c502c634b80b091230c6cb4f40bb8a0e02ea2b3c4070acd197e2e789d688b70e7c22d45b5863a197a0eec70103b90d7e1fb85b486b70d7c1ad488387e6565a43dc57b1c6d21c62bf8a7890db100443d48558052002a262c2890989212e20c972e86e710641b9483987d620e2334c6691b3d09361ed824c90530f7449f482788023a7a17ac3f305e915e62528578903f0ffc201840117dd204e1ff840319851a061ce86808ffb04a49be47d789f6351a3d1c5cf0b962dda02fc6c500bd1e46ad48c5a8ed317a460845a18daa56a436585a12a6d1d2e63b87118b9a626a353c3ff061620ea340c3dd2fbd19561ed8e54843b087410242d98a0e00a416c86548cbf0c6c63446558ca232ba16cc5fd00520c9c28782d88ca3351cae98c6889af147c39982008527135c149464598e2574c6a742d9863a43d213ac3e527dd01d611796970c8a09d403a8cd9018e0b62322c0490d023dea238c04d08e118ae38d87108c0f4cc4b4182c88b7f036c06b872c8b6b4e9c110458b8a3616d42c5809e8b6b013402485488b1701cc03b95708a8b15146bf457789fa33e22a8c9450d991516680837d16750e06a018ea10a89082e61780dd1995014e012801704aa082a014c02900a60e0421f4545af3a067229dc1d10a073a4426744ef8992134425fc04d30f510f6a7a856e80f701ec038827a805300a42438052834b06947a88f6303763daa014c053060a1bac01485fd064a1aa4283850f228243d437c913c868f18a484842fb8d525bea166c5bf068d0a36884913b037a3da2116c22d23a500a602984870051) (ReplayFast.packedGroup 6 0x520426686a900161d7c89d4501867e017c20f926e899b0dcc13e95090a021334597493d8bfa143c63946a384a61a8c13d49378b9a21f249ac02d001617942e6860511564a04c4148d3892e48ca3e6c5cd0f9a1e1a434cfa11eb2157c7c9451190d20a620c0c5fd0a220602424c7330e5e1db446945018a022122499caed2a862be2494c93516591d7e2bd8581166108d611a875e91ff22f44038fc890fb1814455928110f90f26913855f2161068e1e481a291a709ccb64467da53a25245d3454f8c5a18a43b5405f80c2078c31b805f06e6153a2c4c5e5167624a42c48af88a9f603446985e50cfa49e42e6854e91a703ec574406394ea2f3a02fc63703c601841b98b2700c6017c46940f98d5209f202fc1d507fe179418980f90af617341ef96bf13ca017c42e96b503ee20046da810d1595234e2f28abf07ba40a456f4063964e552c03188d30af62cf2469c31301f1018e1ff85e50b9a2b8c18983df00c522b656e96a7162d22765778f7f09f62c92426cb1b2ce22cea3c8c3732d122cd231bc00b0c6e1e443e4cda703c51e460308c1e8e930e5c0e745a18b422f5238ecb61157a2f72322c373166d18be1b98ae48c3f227461345d7b0421dea215c5070855097e2f4825e855f1da407b40218dbe00820f1cc950227234c030861f0e922f9c31785cd02260fb442a81e3026a175a0f1c8552ce20fb432281e3055e2dec199936083c75a440f18ca48c8b59c4207857b0e3918be2e6811317de17a43178b8107d61912317c1e310aa18bc655471d855a4dac0b1873928ea328a089c7910e3a17a408987c905f230f23e4c5e907591c762f4871d0226051428385e90b9a1814454927915191e465e68bef07d2179c3a7d02917c91d26c06861e82ab141c0aa471d81ee2d8a388c6fb0e024232322d029198518beb3881730e92330a315c3df0b75187e0308be7195e10041ef85e90b7505360a686091d2d17862008710855f2e04b388b7283c74a942d7814503b20fb4208833313860abc8c0410d80ca04340f144cb89f605520f4c1bb036a4df20aac1730995044e07b8c4681f31734317406181f201840898c95195e5a3c005884d0c3e055411481e90baf17342f285070c0a22a445592751002175caa197cf1941175e8c68cc283d3187c5bc415596f210549378645109a5a3c00583ed0a0e173c2f296010c0a311c62088ab02aa3704aa18c3a82270184469404383b61f8c1fb804325325efcb1f87c90c5607a41ea96c928d2044a030c5d701f20184c288ce6867b1c7419e45d780c21b4c40c85fd0a0e3c62297c0bf017a313a187c0f716c90726b018c50824b5c4c9ff4061824a213418780f9024a01843a78f01001607245cf8d511f0a22ac43d430f824a2134030812501f23c04187800a8a4740a4578446f8b422b02030c061301a04921e5c5e10795018609285fb084603e40ed94292db600b40058061061f179412fc0f718d107962bd8d5083af0c3c47f412581f2075c29185d730a224b420a968f0016179493783ed0b9e191428396010c0a322c455857b07d613744008dc12c46078c35f86c318ca1c8c08f812503ca1c8401d852f06d61824bd080b52f2e097c237824321b51a362bd96028baf075c07c8d57125a148e2eb861f177e187c20a968f001649bc3228507234e1a342914645af4609ac94d45238bca1734291461fa54a0514ae081c90b52187cc0045d7973e072432285d72c1a07242eb800b028a5a642d492990f2205141fa81ed308e175c00587d70bfe15ec2c086091a811e4645488ab24ea4a04aa187911a2521f659995a915e5075e49980f903ae213e1b98b2683af0dcc0eb87df8fbe2cca0ebc5fd15a6552c2e68507109e075c2f289290bfd213e28388ad0fa22cec427887c83af23240eb4935aa862c5a499c373168624b62e780fc925731a46e58c5e9253160c2bd8b4491ff179c36f86c911fd234e1b98b028187030c57a47b58bce2efa3bcc28503a11d462f28b3e8a4717fc5dd857b1771139e02393d6815f02bc2e285230c6a18ec3a884e68acb1d0c43542118b9e159207cc21101f21de442a85e50d4e0f7c8148c928d4f0c743534779842203e464a83ff0b9a626c62840f981f208a40e483df0b9a21542f285070ec618141d583fd11562dcc400928124be5acc4a4465b87fa190e2e783dd0ec503e63bc9445084a0c9c2da865b0f6a141c07c800b0bca4ba407b83fd187503e632181870eb200ac07c86d91876234c5b947b5884a0c9c2da877907be0ffc2e6989b0f6a002c2f287628f6b190c0c3875901f2317a3bcc4250b6a0c9c2fe980684530fcc0ed841b06663c8cbb2976f04510cde39a93612ad61dfc3bc83372ec107260a295c12d32032406385a905360814b9381c88cb70514ae091870c3f50140e8445bb04a5702108c42506e61ed4283821115f605e4584861f15d6215422d865b25d1187e21287b502f22c242e6989b01ee0ff42f28afd0c3e002a108c21110aa1a9e1ff850725d1084657982110d4d249e2e789e6924b417c1a7835322f657ac8f343e187c2102c1534909880242e2333c5d90ccd0d660e896110efd0d16a1b862925c50d0620e875b02ff05fcc2642a785021b1c153834106b22422153d5bb068a4f841534917832e245a491c3f907a9065e4918197116d248e24f84ab095a3e32490d14b1ede))) (q (ReplayFast.packedGroup 6 0x79c156806107b210942e487b5061a0a44871842d0af6216c5dd8b7916d60b7441b97f505025e32156c3ff08062e02148c425061a2de4a258b9483cf36c45dd85c91b6205440f3860311564a044549275055a0a42157c1e71c3d0ab6b0480df030a13a40e74291801a566c14842a5974e550c5c84291971e550c5c1428f8af63882139c3991169097e75c885c83cf15ec00541cd8e72578a0b9c8a9111e058622192f6829b566c030411da8d23c72086c57b01990286ae082e730d60514050810d1bd904161f48104801b173419f800d023a18dc09cc5e501ed047608e833f001a18dc2f28061022604e45e883ff089104e608e833f001a018409c980d17b904e619f800d01fa044a08ec33f001a369c0894065823a345a006c051029a0032031c007230100360b0813900ca014400685cd014205140b981cd0016179476688ab11664a0443298a507fa018a0e6c13900a200340a28065014205840b985cd021a141c152885d10c64a0444386050bce187a0b9cbcf0a0e0ff418e817925d22f740868bd882c304e4032981d055e2f4208ec4072ce205cc1c88d5c80cb014400681e700ca028408e8051254a171c48a411d8bd204742f4816109b231720b0c051254a171c20085e902c1047626c8c7a814305141fa81d906661064288959080cb079c2f081e7084a17f4028800d028a04343dc85cd067e014408e81452f42141c200825f0bd217f4af68605115249e492e816300ca073404b809d012211c4289802f2442419c050852b138e4cb212fc5fd055a058c0e6809d05d5079ec0e825e832b1b1463f416d8e2205e2086c51f0eb2527c37186e104e6135cbfc877a801b0a3c5b5828f03ce17a42e6810d0c0622ac454805b06060034005816d0666372c20c952f18e105b62f48603115249e4b5388ab2502151463280bf0a0e137494e83eb0c9e0292006c30303ce016c14785cd021a0144169855305a20a441f685e90c0622ac9408801115249e402881a9253a598c1f58f0b2ade193c05c80b5065205b46328c61081e4dac3e1819504121c8c06d800c82db17a430188ab1152075420382ad2bf636d4428816d0b7e1ab2181c1e7051e173408685e90c0622a493c805b0606002cb53892b115504360f385cd051e2dac02d810d0606002c2bd8c8086070c14634410d867e01440d485e907d6141c30288a9115649e440092812f9a4a7429689c7191608240868194852317f43dc8c7118b6445c2838379315d0a3e45f81e782722f541488139157a0a3c0f3871c85e721b421642d18ec22082147cb5b0af6161c005828f16a90a6e2f384030c850a3e28f8759051e527a148c1390b410a3eb838272850b227cb878bd283bf05cc41341818e425bf20a7c0792ed505260ef88ca8273107c028813901a6461c06f80e1050a0dac1b4814904de1dec3bf879b04c209ac17f4149827205248c340d38e5e034a0a4c05101be03843bc4139b03a01442fe8181027218240a74139827205240e3859e8303014420f981d03b617f40e881cf0272052414d824b051e4a1c2db82910f725ca40c0429186c20b420a7c7b9030104d66a795431a25014609a833f00be17f465d80510492053c2dc8e770f723abc179871680a30cfc02f8135197621542f2837300a2141c2e68605115222ac93c9281115a08d4b5386a5163508d63528ade82c32794b5340a583aa180c45492791156103c3e1936b032a08246da86ab0cf61cec2ae87652312029426a413580a204d41b982910bca17340b0889d08020f7cc4d8522826b603409a954b00a20a442f28161067e017c20983730b1259c411a83332a5e22a443d8790846b179442686ef15d905861b98adf0dde2b5209ac05106e66034016987d02c204d411a84fb1675058656f8abf02c22b5209ac051301a61f41f680f715ea2b04b38813515d90a9643698a485230dcc016862f166e2bd42f486ee818700b432280c3159d08de2f2868683474ddc19d407586661ba4003836680a30cfc02f8075046e0c7c01681db04921cd40d180e101be01449228cd880a30fcc14480512c760a420d1c02d03b6092439a81a285230fcc144841f03b6068c06f80e104962ae428e80072f61068e20f8203034651320a8c5e702a101d603a833f00be0c7c11b40d38e66034a11ac373046908de1b98507005a1d4449b423595f20dcc36a8b3a80eb0dcc283802d067e017c20f8751099a08d4144822f257e49b4beb97550d52173430288ab250208dcb8c807509b508de35e87210f0d08d62668373005a1d442fe850f0a0e0cfc02f841f046e5f5c1488235054a0c0c20f82fd25ca3bc41308e6106d50a9626683730a0e00b43a88237052208d419f805f083e5f5c2fe850f054a0c0e06f940519b223fa152c33f00be107c26682372fae0dcc283802d0ea20a4411a809f0d5217f418192e5203e140474d4291867e017c39087330e5e173430288a924ea0a4435180d3909209cc0694291a5ca093c42580190ede00ca11bc4cd06e600b43a885fd0a1e141c19f805f05220a94559823704de1b443af91870d1d1d7e14a822c8d1f0cfc02f829106e6141c0168751054a2acc266826104de0c04372868f0ef50a9619f805f05221c84399872f053217343d58605115249d4351884905491a8e016800b06e624d449944cd867e017c01683730a0e17f4287893d0d46) (q (ReplayFast.packedGroup 6 0x111e30d8aca8887186c58044078bf61c5a02fc05f00c22b6211ec6bb04790fe64cd8be487d31b7c6ab43e7ad122fd21e7d029184107960f28d52875b0f8c45596bb11650e5636f8cae87231d640c58452870b186c6a3437989b233e2151c61b16ed05e6940899a82db0f7c2e685e902f205b41518b2886e71b141cc958686db0fdc34942dd87b20b721b4c62d11bd0d8628383b085071004141433d8b9a0ec2185c1e31935017e19f805e8237046c19e4113867e044a175c1a906e50aae202838484470c2c11141058b520db2073c4fd2bfe5f3a029c05301ce0bac0829691001a0da42f482ab2d1222ac40097cf06c10da65a5918d17a50d8630d8b64855731dc073c8bf01cd07fe0ff90c681cf2af417581052d22039a086c395251e00ba082c10d020a32020efc4fd2bfd0436082810d0bd217240068507055504360ef810580a60414175810d1e7a120407b410d820a014c61485e9075a2ee2082c8bf021a014c1758f3d0b92141c18d8105051e273c175410d917e003402982eb06d20d841758053060a04321b0c05306c203da1b4cb4f075a179c2f28bfd060a2fe21b0c5e70bd21c7219dc74903a10c3e0eb88f085d70c3c1758c68865317942f48c14861f0c3c175805309f61da436a430f9a8e0bae175830f07be31dc2e584010bd21d8a155c605055622aa187c1df05d75bb4175430d828e146c0cc945886071ea40e742eb80a6178460f42dd87fa6252168c87b1ae505b62e6816c855f2174155d28118a2566c64042959d8e21ea11bc4210eb65c8a086c507046e0434005429197d2566c0f1428f84762f9a141c40f081632da139d241242e13947f1425f97fa469c0f1425b8db21c5a0c0c4fd03010546481880d11560544301421b8a2a2372108c75b0199079e36c87390cbd077e0298bd483af49e493a81518d62082208ec39903bd039e0298b58819b251c20c817f005d014e0a88053015b17f428785070f66451a029c151084617ec06681d70f3e075c0a884230bf61e0406681db001a04748c3818712ee146c2b880530ac201f438d80e7015a248a08ec507001600341fc81d702a2108c3c081db0bfa143c36983270b6a47448ed918704aa079c3cd811d23b206142ad90a283cf3a9c11641d783ae038406680df043605440f382df009a15340e6c1cd04b65b220f3c0e1019a037c15541d7a30e05420e6c25b1c0105460a887eb2d1e002a0e4c1470c1106660a385df27e215243989452830313c430241618b9a17942c08003030217fa0a8c0cd0bfa0544b4887d482a3141c2fe850f0bca00342e686d302a21814884913f1156606440c41518b9a141c2f2800d0c0a0c3c4559281218661b45b44021863600820a0c0eb079d04ee2cf813b039504c61ec8272819b054409881411e020334b8d800b0bca17342238d2f1aa20f940cc4151819a003468140cd82823c04005857b0bca172428385ff11564a0406681410262111c780800b0bca003467393ef14ea07220a0c15102820584662840d1902075c6b94161991635fcae98cce82a305040a884fd1ae505460a081311b62002c00685cd1b12340c1f2814d02c205443024161915222ac93a92812a861e3469386cb18c105060b081cd03ce002c09896072c0a0edcb7885ab2c1e5a3c42380610bce4fcc39c81410f29079e2bd8e2100c107360b08db1001615ec2e4828f0399053694c8185029a16a40a192db03d507360988db10016179c00685770bfe22a445588b324ea4a044329543139e00349f781e71d561ce40e641e78fe256a462541cd8bce0034201891121c6629436c830909be31220b0c1cd02c25a3c6d88d4f18e2574c65b416182c2002a0e6c00d111a058400596051b620fec030987504be10b20b0c57b0bca1fe406682ae829b4a640c2862282730a0c6514131827204c4006814d0bca079c005414d8262053409c806102c203dc6358b6d0f66173c0b9d11730321f120b0c139029a32045dc85cf24ca331209cc161029a04c40e68c6b02e604e400541cd8f6655220b0c131001a07340b09186839b002c2f2814d026218c40e683ad0cb631820e6c0f716d90586b478160829b0534098800d039a079e0c3875900561b044879720839b04c40a68173ad1e461c006816187f2108c318949f0eb20a5416693f2829b04c421185fb029a05cc00585e510f622a4455888f10025fcc0b081cc82e704c421185fb03ce081c005816302e621ea0f3cb9f029b1724098800b0bca15ec43d88ab10020534bf983dd2c060726030800d0c6231240ccc3fd0ec50536005887b11564a040a6800b10f622cc4328199074a04c43188b948333002c43d88b310ca04c40068b65314a0ff43188b8282c3081c0b18160826306640988d891902179c1d64199977204c60f3813130ce06640e4800d2d1e339a0e4c00d1a0a179c006857b03910736006800b0d1a312a0ccc1992d1e355a0ccc00d05222004455887b001504c60f385c903320184bf981310ffe200493a88ab039a179c201860512761bec48841cd80c25fcc400885d07ba1f94665419983ce0b440c2819904225fcc3ff9275039a3aaa108c00d042231420ccc00d05222004455887b0332002a168c2d130ce100c2e4800d07ce3142168c00d0522200442e8895055f00346844291afe655a462c41e78522079c03085c90f6a2e7cb4782ae8523) (ReplayFast.packedGroup 6 0x1734204856482a3215407880630a0e179c19e8605115249d4aa1861b1635032e07885e700c6014419e83610c0a22ac940815502a20c74065415582aa0626031833d01e2179c1b0887c82ab018c1b0833d01e201440168155161a0c849c8889b15b10556016828900c60cf407885e706c2181445484190a020c84990889b0c362b7a0a8c99b161d03c60a8806380c603c40aa802d00a6078405681890b9a100c2f2850710d618143a188ab02f2300a0c4c25f02aa100c016805303c2173414483f703122fd427e8262831307640c4425f82aa100c12f4263941e1fba0c4c1452302001c3744155805a014c0f08155015a179414483f703b2010c28381e50c0a303c45488ab0c361b1493a928117e61e1cc40872100e905562e587c72d22303a078c04300c600b402981e1185d018e2e6806302da02b40319671081e1794029802d008617f40788507315e4e4430284e30fde1ce468988a901aa1b640eb87b90c361b1466b87cd0e4255543bb95f104c610d2078c063015a103c2f2802d00a60624283860510d622a439c92790412058ca6b8ce7005a014c031840f0312141c05685e50c0a22a4435927904121ce40b194d701fa4a0407884fa80c70a4405685e500c6055402184d91a59018e1488401005a014c1fb81d900860a54168814500c64ab2168c6271a010a5620080ad0bca10aa148c053005a010c14881891aad0a460568053005a121c11ac0431a9e132c68e41e5890e014a0c4c321138503c602983f709ae031c922802d019a1ce4030c50710d500b6175802d00c22c0c056c85500a50186030802d05222c0a030c0ad031200b40308235160501860168061198902b601680f080c302b414a8060831300b43d1818883bf179c0ef41898bce00b405680610a0e181445588010312077e201842a805b0bac0ef802d03ca24b456641e580a60794c2880ac83cb00b40ef85e7015a01842248b9f09ea351a0f1c185072500b601681df0fbe02b4194800b03be5a441ae82d0805b077c2f380ad00c200b442783611666172c0f1402d805a002c0ef80ad00c208d416888b310ca0b7c0f28e211aa10b4623982d086535a3c46441df85d6077a0a9c39f02a5097e1f2805310aa17942dd41df815a01841f285cd04be00b40c0800b0bca0a440ef83ff0ec50a46056985100a506061488043005a2b4c59d84dd03010a4602185cf0b962eda0efc043174e60246a785cf03be026212fc25f046a054212fc0ad00c2010c016800b0bca0a5430d8d7e83c70ffc23a415180862d0a089c04305d62ba207dd28110020fac785929d2cc636d407d40fd8bd2054207dc0b50c9e1f72056c0fd008600b4c3e82eb015a03ec6138bef15d25a244598865231a5afc5b09691183103ee07d82eb03c62b5c5f285cb09ea0ca45a6969117c503f6021802d30fa02b43e38ecd115222ac93a928104be044c07e8c2e84bf010c12f83792b260a421bcc0430c36309a194c043103e10aa16fc3d90fc903de40083e3312636d43d640f18086332a05dc043177d02b62f4802d1b4e078c28385cd07ca002c30288a911564a043c5878d0e4e02b40eb861b014902b60f180430c36330a02fc3f704424b1a021c05f0086003402880ad00be010c028800d00520a241f9878108425d1c2fe822f102a0c7c95f971501e25e8c17786bd0d661e842e183cb255502b606982de808702b402180f700a6114c05d8c5081ef215405685e500860de2056c043015a339a02fc2eb0086078c19480f700be014c3538854865302b40218061182203de3e4804385d60ca402180f70a0e461c06a85cd06fa4e4c10885e510aa2bca194c04306510df602180ad164d010e07b804306f90a8e1fe83ac8087010c02988550bca0842021c2a30c62014c42a85cd07b21794021861b0ec60ff45c942a380a621542e683d90bca010c28383ab05450df6056805310aa17941c2432980862b3207bc0f70652215418e855509c90ca607b85e5065208442f280430c362d5a194c5e510ed08462e68507063a189430240f7815a03dc42a805315de22fc56e40f7815a010c2fe85cd0bca1f5c28786050c3622ac5ce98192211010e1758043005a002a021c5e50422010c194861b01ee2bc2194c21100860ca442a82eb0b9a17941ec83610c0a22cc43287e508860e9430d85a7163508d6986805284230ca4108805305d60d8418e895309e25bb456f421186fa0ca41ec833f00520fdc922800b05d6179428385cd0c0a22ac459928110ca1e2c3908877046a1f9426b874f018e4fc4457821102350df61e780290652173444284e506fa0e7c29b8bd6879f002c2f2832907b2173414a83cf080210ae1ec8762865300b4056800b0bca0ca42808043884617ec19f878100a607840214329805a02b41948501015a0ca424085df067e014c0a383f70b9a49140f887d7018e10ac30288af11564a04108811b27e20f94b98450185d6186c592442b8c36303c2158cac890302b419f85cd005a0ca424088ab250213ee30d87f0890300b4240418996ea0f8cbbb417f82fe08840c4937289e3014c56a402d805a00a402944e980a62bbcb018ac885c328cc12782e0842b101410a44e580a62b8216fd74505bd137eb6e8c6689bb17942f38b4689031f5c24044d78bbe34e2266c073033d12060f2860083330664af24453801a2c42224c3d907ad))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc14086c7116219541a98dff054d02b60528be7004202940568e4f2d7e216c42e92752502566c0df8c32815b000c21283e5067e1d5c6188bed0e52174418885311dee512c60480ad17b60c9c15386c71d9e57bc76440ad80061d6c20e817f184a1134ab285a904b502960528021084a0f940568e4f261a16d419390f7080210b442d927903ae082cb5a40ad8006332401085ed07ca3a32052c3e500420194200831d085a2174940959b198901962f68e8c80c7000c06e8cc88043018c5f3806300420194aa2811f2b925a446658cc50a2e566c187823280cb32bc031c02100c60194ab695c907e21d543db95cd0bc637541fd823b185e564c481920d1e8e247c5ea406580c600841f28e4f183217ac9a58c0e80c7008406e80632d2254acae480b3257a1d543db83091baa03a419280991b121ca42e88065190d026636f903680cb0a043c740638042393caec8d568043000c0108c1717da5a4479e8c3118720186acd85eb11c9008600185ed004232d44f496911e7a333466a959b081e23c447c927924ea20d4aa196692b8a32a439f873b0db6270c1848653188a3304030817101b607ea030c6c707ca02dc28b889105520ecc076816f024e043a010c00300425a446aa4021800603742f683e500c2010c79e80212b3623c493c92752dc6018cac98d3c80c710444e1830900c5008600180211b29018e001840b03aa23c447e927924ea20dc0fd816305ca215c14095931921018600180dd0bda0f940218f3d00c2566c47892792dc6194c69e934b1a5501860018d95269635f202dc0031991008600180211911014e2828d6e80a3000c6c740438006355201cc7612e4500b694c85a925e204940e74029883e080c10380df01c216cc2d48766801b0a241f9874b00720b1a001c00300a202b42f28043001a100c315400d8086000c02880ad0b9a0184001800d00a200b465d802904523452021c003001a014401680bb0b9a02b42f283f30a0e1814455831f25a500a60298043053600a4001800d00a200b465d805b0b9a014c056806117fd010e04c80298bfa010c001800d00a200b465d87b900c6016c2e68053015a179401483f32ce203f4940816d17220be41f59663066e1b0c032857b0149016e0168003001a0a2465d83f3008617f43dc8e771cf21ba2029c0bb00060034028802d197617f405685e500861ee473b8e79255a014c60c886d0c85014e001800d005a32ec2fe80430f7239dc73c92ad0176173402d800300a202b4006802d197608d2001c05301e2030c17c8003157a313a029c0f101860be402980cb0006039c58740c380a6000c03180c281e3014c0a840e790aa160c09d40538196000c0168053015a0fbc19085e501ce614c07892d305da22ac1f340f18006032c02983ef005a0c8407398530b9a018c2708b4e8197000c0a58153019603c20a9c14b02a3010c00182eb1629052e07380f105f2000c14d8ce481e3000c03186191709039e05685e50b9a000c0318043171e039c68040cb85d60a6c58640c385d62b12001c0c30006032c27a82eb067a179c031802d06c222f4302829b1156287c28040cb85d6179c03184468187030c001c0030b9e02b42f28053005a032c00180430bfa1ee42e780ad0bca05ca065c32107de1f62001c003015a1604029802d0196121c2e6806301e2077c5cd40f182aa141c35482da819702b42c0802d00a6018c0218bad090e010c1f285cd015a17942fe87b90a0e181445592812e561e2a061c06305d60602030c4090e86018204cc06316b1000e00180990196179c07885cf0c0622a44559275100251540a5813b0186010cb0589328297179c2e7860311562004a2a88a924ea018c0219819153a13a4494885481e3032c2f385cd0c0622ac40080c30006032c2e685e70c0622a493a806305b1032e00180990196052c04c806300860bac56940cb80060264065835b0086095c6e28b2105462cb2065c06307ca010c5698ba7073e17340a8409982c202b42f2802d00a60a2403180990196104c19083ef0b9a180c45492752642550cc298b508197026405685e500c6010c2e68603115249d40ef82a4813302b42f2805300c600b40218b990b9a180c45488b324ea21941d284870549000e0318003019603c42e781530bce180c455880128aa026409d88072c062bc20a9c003019603c40a5c13b04c60d6a09dc02d04be2152078c003019603c4175806308dd03c6243802c8197032c001c02d01e2179c001813b0b9e052c2018def124e079c3e1414b8b9e179c30188ab10025154593413b81e205542e681e48007058402980f10006100c01685cd0311000e07885e700c60f9402185fd0b9a180c45592810f161ee40014113830a052c09d40038e42000cb948b9a81e3054c148821110aa002c078960f00b6044a108c0430bca095c1088b2c8523054c0b0c0ad1b8a22acc0c910a82a7018c0218ba702c2054c56941618086018c05685e50a6622ac940867d0e42010c1f285fd0f72141c0b097291759098e02185e504ae580c57c40bb80c602ea12fc32107de13046e241e588060f642f3802d1bde1f0c0f390e28313283c3e1415580c62e7a0a8c06300862e641fe87b50f3903c60318043174e31c4b0180431175030e1758063015a215406140cb83ca00b2031c2eb0312032c078806300a2215428381511616) (q (ReplayFast.packedGroup 6 0x14c4010800b00a602840f082890fc60fdc2fb8421293e0b340c585732f121ea402f819081431f8c1fb8761031a033443c80c703dd024e00180a080a7008400580530eb2024c05b8060814333246838d87289634ca049c7e301d20644010800b0f521c4c25981ce81131b9c2864061800614c2029c0210016119c074802100161f8c0c887a90aea21e4afe83f70862014c03b87e30042002c0c8830280bf0a241fb80210016527c9bb93990dc2599c2a8805e80a7050c09b80b080430084029806107ea4b82030c00300a6575c0108061254a16a4044841f250e116c06985308113000c03080532bae0084050853080c3000c02980212bae05140ec97692b824a94bde85a90b5a16bc29882890842070cba3896101120afc11e405380420184ae78053012602b403080211c9e03145fb81250d36050c30440c590321b4c20082d12296075c42d831d306902b6030802106fe014c5fb9267018e1f8c10b8e4f08020b44b3880ad0832096406682b10e720c2493440ad8c4e336a049cce700a7018401095cf00c20314727855300a602b434d81270c7e047409a8093063a04c209ac6d3021a23c493a9543026a09dc6888d170d8a15f49124127828e5794173813a823b01840568053018a393c09381390042025c08e413ba33e072cc3581a6827300840e88143023b049408e41279a8a35746388d4f0a0a0f9422a80c109d502b60308021018a154c0e480ac824b17d4222411d87b230bc2f6811d01270c7404940ad8c1202743548143026e073c05681a704963a2a056c07f01022202029c061042e0244029409390da0f64179862710ba3ae4693405380c2085c0e7807f00f2058c98680930bba0fdc218811f00420a241bf80c51c9e0c7c13d82fd029e1a741fd86d9024a02b427986110bc6014c3cb8905108a61142829783180102b605685eb0f2e241c3e88aaa815b0f6418e900b1a5a083c056412580c24c347278d570bd61e5c4819281021b61b43f8409380c2085c04981cf004201fc078c31f30790396201926b2b39031603080c50042559c086824f013a272c3548358818b018406281c901e1031603081250c7e031401084192aba393c2ee8553049e4a4410b93250da6236c0938309027604e4b7880e505ee0ee4149838f06d208e43b687710cdd04e62f583070db204e41ec840324d61e5a09cc13907ca304484685d10baa352209dd291049e143420c826b04da07440e784a90286584411f877b25ae0e241838a55273207f460d41278bba236c127841925ca0bfcb5896f127324b5c1dc919f047e5b34b23412580c2008408681252a520ee4093412580c21774010810d11b655742a982e72732049209cc13b2b3623c493a95c50d8a303a086c21724ce1f8c063801f021903160308021018a4c340f683b9024e03c628681990b661b5a062c061018a54a41dc919f01e2008420c955d1c9e154c1279647024e0e3ca9295270c7e1dc413c96270952087c1848c752baa35a2093c419049e272c04e9647071e4f640a040c580c203c4aae8e4f0bba008446d82e72732106412792e5060e0c2436c83e5185e0314200842d10ba4a043fb41258832093c04e86a9060e2c7444040f1a522085a062d5651a9d018600180611a0d026600183e518c6322464887290ba203b2030c021139e03140218003004201840f080f11aee000c96c809881e3000c1ab83e518c631f418e839907fa23ca030c00307ca5bdc0788c09184a0c7403040f180060f942f6811d0c4e34aa062c00300420534021853106821d6c4a380c506ae029406590430baa35da065c00311fa21947f58c84818b000c1fb822109ae30b414483e5080203142168309128a0b82062c0030196217204cc3170d96030412695a88043008406295d7192a0314aeb80211c9e04941a187b70dd603a40788bf701ba0262092c0c52bae008407885eb024a02dca5a85b509e6103440c9532824b03c406295d7004204944978bf6824b575c67340f1818a393caeb80211a1103b6bdd878a818b000c010973e815f000c062402d8006341a010c021005a55741a180af01da393c05b85b501e2051c6588ccf02623292076c0af005a00841a1955d0e52393cacd88f111ee49d442080f1023e04e464e9543196d02be0168021068655742a980af01da049409385b501e2051c6c481311a5d04ee36386c518f1049e09280ed0aa6008401680af068655742da959b289623c493a81bf1a690496016802101da0d0c328410fa96e081c07ec3b72de103c62ee85f5233e0b5421840ed804202dc016c003005a3322073c0031b0d030e0018c84805b000c010802d084a14c41ff971b2852461c0b180d5062202eca2582dd10b620dc42188a10e725b2436c93db074e000c6be930d18f901862ea8372805b000c01080c30a625a44016806100a2550c48180cba5024aa2030c0031a7a018469b402d830a00b2061c0031e7a355205dc0031a6502dea5a821724ce031c286801f03061922057d42902fa108c8c387810bba17d40ec971d2db6579405740ad9842306c28b857d046502960018c2c804302940108425067e02b40a380b7233e4c3405995f3064e02ec5e686c703a20fe43698047124a093205dc147233e02cc727930d2d7e390c820885b10ba49d411181bf17b902de0018147084a0f943ab8bed06224c34af28bdb064e) (ReplayFast.packedGroup 6 0x12b446942c792365ce4258849b245d0b0e83f914d036a444215fc5ab28dd0ac622e91fc81a721fc0b38c228083034c0208f53055f06f483c41ab923a0abc0d581b920f10abe7b581af1ea50aa61ef89d0854f35e436f8cbc854b0e541f48cb6854721e49fa421b8bb2074c42d821b10b90a6e20188d8801f0fc400742958a3614840ae42918736054a108c17301fa08440c6898b029d09de27b81fa84c71004ac096b484bf1edc4d6411b82361712076c6c518ed00a607693ad0e42058c014424baca2073a0cac32300b60c8c1928195187d081e7db8fdd03763fa20cac7b7064a06520e1d53f0015065636988a281df3dbc7e780ef201906463638194827f1b1c5b441178d8a1b1c5e940e3879a001c1b240a7814e0c141a1813f082a029c2fc80e32d1e08d4293960f038606442b18c1d02a5038e0538d990686038c103811704960b0a103c343040e096611186d30a1e097a125c0df00b5081e05384150bf2081c1a188250496143cb74424b81c60d0c190805a822f01240238fa281c7029c6cc80d506860ea40fd40a78686002c010813904961054071800b0042098c05395752db6178c0b18343022e02ea125c00b0042098c053957501c610541a196db0bf6014208bc7431316550c48287cf2572039caa5802c81c70c8c44d40a7a7fe105410385a925e2029c071804f07e25bc412c824b0512045a12cc343082a081c1f893ff0b525bc4978825504b1098e329813f827e0d0c369822304bf4f3489f413f8686143a08bc41507e2076409f9801040e045c00d83d50b5e52f209fc41507e216a42db813f2979096620a82212f7e17ec9e6850f090e096212dc50f2211096637582372281095e19581290d690936057986702fd077605d8139073600b204fc1dd045a1bec381925280e30f7cac3406ba29a01ac138915680d744440388049049a44cc13290e704ae1224252809f12fa448c13581a920fe4a5c9fc90cf00d6459434a835128e600c212bd111049a44cc13290e70cf2095c25e84b92282448c32593572e16230c83f92f5072e24047e8425784ca439c888897d04d641fcb8690ce849b19dc13590cf0c9a453424c869f0c9a01c433b88c126d245348c8907f038e0444132882321cd08f644c81ec84770ddc3868ddd0e9a0004474882b2729000e0018756846f000cc2e423580060ec2119c0030f9508a60018d428447000c1ab421780065bda108c00315ed083e0018c4483fb000c5f641fb800635da0fac003150907b6001859083cf000c2c741e58006165a0f0c0031951077e0018ce083af000c69541c98006346a0e1c0031a79069e0018d7c8333000c61841978006356a0c8c0031b2906360018c8c8317000c6af418980062d7a0c1c003184906060018c0882ff000c5fd417d80062caa0bdc0031a9905ce0018c5682db000c67f416180062c4a0aac00319d9054e0018d0e82a3000c58f414f8006318a0a6c00317b5052e0018c7c828f000c5d2414580062ed20a1c003171905060018cc08277000c65a413980062d0209bc0031ac504d60018c388263000c6c241278006335207ec003192101ee519831f01fa04d409383b9063e131412786a900f609ec019809d003204c209ac31f01fa143451981351bce0b2c13796e8826b03f4519831f024e0ee409a8347046e4c7a09ac0fd14660c7c28684c528f20b2c99888a503fa3592098c24f27aa106401c933c81fb000cc1b85a701fa0ec418f84c5273201e4038807b2bc61dc4c5d80412109049e14487fb258d04762ee92a50125043603b848482030c9497e817b0c2e121c1e18101045e61c4936877308fd040600192fd090e105cc28832502020434042809d0dd6016c18a90ef21fa1b7c61c8bcb1a1e35c406e98191f050436080985125fa105c24383fb064a1bac0018cc900060c5487790fd0dbe30e45e58d0f01ba606440681f5039d040600e802108a2051400583352b821f8c30e40fd803a114419a881481a7000c8858f6320e2073c0d983b0819b1774b4c40cb80062ef2062d701041102de0df82f4816309bc3bd40ab83aa0f8203ec07d1639008e4ed80230061024e010800b015617c42ee809301620c32049c021001602ac2ee93f5003a024c727808909e614346738c111aae043447888f924ea1f44b3495c50cf635446a38c6900061ca424481a901821b2c9f688590b4a115c18d870b0c121a7c08f88c50b2a08ca055c00301123552049c0210156002a044c021001602242ee801d012602aeb0380fd2c09024e00e8021001602242f885dd27ea14340588093015502c600e802100160764bab81ed2bca2c1c23283bf0fe619a2055cbd52dda307a049c3df0802024c15792b68127100418b883b10ba4a0440896ed2b3635ca044c01d0042002c0448f0100be024c05b9756812702c40524089803a008400580c51b620224055960f0125031600e80210016032c06297568197000c0588bdb18722fec61883170e520402062c0031aaa0f7c05bc0030e420d5c05280cb0f1102c606580ad80064aa468340a1922e065c05088b70946488a050c4af30bd02260018cd080bf000c8e3401f800635b200ec021001600743898487003d014e1fb869704420b1a00fc5a32d1e1efc01780e903210076010800b0fc6014c2ee93f5042e007400f808880a7000c010800b00a61d6429840538006))) (q (ReplayFast.packedGroup 6 0xdc4065800b157a0c74008807b02990716065813900860b5418e822482fb04a416a407186b202340e2403d86321b1c1fe84b710c21f4438283db10ba4a043c4883300e216742cd885b0caa0d24140880b007a214432b832f0456205c3a386dd0d5d00ce3d996ca803310441279273061a1dc4019801882a305440e4817c86270c4c1a843c3890e07821e0d12b22360a7c89e43b3876e23b21cdd0f70aae43ca19dc09d2e521df40e780eb0a7505767d198ad02b907260a881c907360552159c5f1311909167b3825b1ec9053e09d831b01870404061413b863a010a02ac24f00a90086010800a80530c74014813b062a32ba09dd5cb005201540808099863a0c5409d4055862a0c6c107402980aa5b2c18e80430f66015418e804302020c6c18497ef02e64b841dc8245029e0cac0f982b30bb20f8cb47800b01fa0264aa180293032240a02ac125012e3a2c18481d106760154b7480f90a190ec63148482874b1dc40c541e58a5250cc97681e48563447c1d29148806b00d415891fb0abe4822158c55905610eb61ac886887573d8c88581b320e1070e2ee802103850146015805081ff03fc48480a486ef49c41bb4065a29e019484043a7874e0d741b9913a874f44740ed911a874b00dc89e43a1a2a644a41b9915a872b45242ad907a8723189c5d7438d809a11ac160c5db05810e262f882bf07420a8a1c2c3c924210df6244845e83cf12240f341e5891207921bcc48908f10dde2448476803f129c00f4373894a007a1b4c4f9003d0d96282801e86c3128c00f435d8942007a1adc4ad003d0d662c2801e86af127400f434b8936007a182c499003d0be624b801e85eb125400f42e58926007a15ec491003d0a7e247801e84b7123400f42578916007a0f4c4b1003d076e255801e835f029c052419988360a7a01cc419007106261f68364828b0f8c12b406780ce0bd2071c3bf01c5050e2ec88dc820b17748cf804911a902b62f785d903d206bc15e4089889e4f92015c02b119e10a43d881050eb256d4a9f92b305ca21e4040932b121e1dd201bc49f003d00ae0158305006e0d2c0828199279a143ca4f91090db2093201bc02b069602b418e8105060a02244bb8143042e10b442e9281028a19840fd402b820a02b429f834b13e605442fb87590a3615bc015869103b65b2c3c08189006e0a843b993cd0a1e1adc9019061240e480429c867525ce47ca0c4c51b0ade1a441bd81890542150cb0d4189ae425292056c34b015a108c08296052c1e05449e6825a815b0d2c082830503120664a4f86d9063a066412680ad085d093611a831d02a20e7c03d93ef03bf55940b6419981d2018c3d7418986960414182808902860c740c48401015a10b20c4c189049a06620a8c1df02a102b642e92810159041608280ae84ef007c13b850905f10cb639985d685a3504428d843c820b17dc3ac87b1128625cc168877d0d520d5c307832d072204121abc7590f621df4354850c86a355cc98d42d18eb21ec44dc83c1076e1df41b2826f05a10d2e18280428047008c71a40c58322031408b4343822206743b093d2851704443db86a90696071c1a197c1051660521a5c34b0a061edc075877c86971edc3bf4343814e08b400781a085cb17c41724303ace2002a046c08d003d08b62ee95d0813f027c1168303045a1bdc37e91e481071a6404185f126010aa629782a8868301cc8db93df033d0cf69929527039e20f2168c1d1034a08d2163c28f02d227c213ec83104f9028605084d3003d06f60de90fb227e1c0c8aa41bd837a1bf437f90f4837b43e4380913c82c306ec0de90572a4a3dda095c1290256314a0a8c151073205820c5c4d1058e007a09bc15503160b4409b43378952007a198c455003d099e169806282931d84859877d04ce259a01dd7eb15a1007e00f95670f6e00ec69f40a382922dfa01dc3311ade00ec051801e807732e419b803b1752393c00f403b867a00ec8c68c1a8077007c19b83410016246442d92792d4e00ea1a0c8cf003d0cf619b87bb003d0cde1988d6e866b49ec104433191a2359214dc39d08060f7c706829a865b16ac98b42a9912e2e1a0b8c897176202f463c41659f5e3ea42ac8fb08147250c68f840502ca3592032c559226900ee4a18d1e802317642f6840103aa0f7c13185b1085a0aa4711961d10b6217435f9279042620040fb8f0b02e205bc051803b00221cb43d28065050e13543f6882f0e1e0d2c1984165862616c2090c165065a048428c87c0853720a44988a1105361c6438686ab0e821caa113c5ef044d06be0d78826828f50a403c91868287051c0aa83dd0285051e1ec83e3028d018e03180a485ab02bc01642b3829a029c5b540378a3617dc3ac82b30ef615bc01b854c853f0a7c1c6802e85a3262c0e442cd862208d2163c2c705a20b3416a8f92865305a40b58c0481a7034c43f8d28862f54f40ad431182b60692187d6692e96240a186c2fd11f60c02181d1df0de6478217cc6d30446481217ac67f29210bb644b84df017a2e7211dc68304750bae0dd910685cb21bc30942e185c242d48fd81b11f250b8617090a903663e02170c1b5037a3d5a16fc8970259077e1ce839f03bd0b761cf87e930da069a16dcd49017e2e8216cc3dd1de61f920a2c99b02890b5616884951f3d0b4616382cd0956124c7ca42cd895e) (q (ReplayFast.packedGroup 6 0xca00dc0110036000c030401b803650a4019401b835202bc008801902a2014400581631cc20444958801b026e37a442f813305f601c200dc051003206a44f795750036461a019c061002302bc028800b03520044065817d05aa016c18d83150066015410883ef1b8e109c8c686bd100621040eb81451316087cb8a812680ab015402d831b062a0dc400c806f090e053202dc0510022015402d800b014a02bc0d4817d20820064486906f02d602ea02dd6cb0f66065400882d5019601440058427157a1ffc93a81bf064a03f202ac0af00220b540be80cb00a2002c0d481f302d2015404781950bb23caa02ac05b2d961ecc208801105aa032c1f1817d06120c6c02a84370e7217641f7830f01f9023e83780892081016e00896cb00a2002c16a80cb02d217b43d982290ff9004605796cb00a2002c0d480a7001e016c11981a1011e41bc18d83150f66084483880110785023e02880a700b65b2c00582d50302262c09a40518692014405380cb231a07ea028c0a500a200ac1a4841100b6032c0be808f032a10dc1f782231b8d023e0f982d301ba1bac11b929280ab1044184843707720fbc02a838e80b7003c4e1405180a202bc0ea81a9081e17bcaec80bb0226016c0ee802d02ce0cac406880f24f25e0c422885b0db20e0c31e82410086065420982ff04fe023a008d6710521003e008800f015503d637580e9051e0b0c08883411ee102ae055800b0022024c11a952b0166572418480f5014e0684191819501fe1bac14782c281ff03740819740815708b40084093833200460d781952bb202bc053832500220b4cb65830901261ecc80080fd0156054a07ac0a7010a05ec07a802102720234080819b032a069409d8111089e02bc0ae81af03420dc406e80fe833703d401080a7138606840bd80f50042069a080c17b01ea008409c808502c606c41d540ffa7a60e5ca3f80811ffa4d7c80240f582f602141f880a701ea040407f81a925c25d7c0d2813b03360834057824716fd03fe07a817b010a03fc09c410181ea05ec05389c30366088c3698011201903d60bd80a701ea040412c40f5810a08d4046850f01ea06cc9bb80e9301e551c19096e9273211f41d285748367143c0428c730a1e0c849e68063200d03d628780f500220c8c9e683ae81eb08d404296e930d60b9c0ce939901e9069e09d813881eb021469181b301e905ee0bd823503331edc0e1417b845a05ea07acff501ea41ba0bdc00f0352029c0d0813a82db1ef4724413b810a0eac0d882ae81ff511c0104093814e03a2008c2670329000e057802b0016024c065800302f60c7410b866102da00440c14093827602bc04981390056002c02181e302fe0f7c1cf802b01fd00462b38abd002105ee8c6817a832f199423840758f0a0f441e983bf053201d20c6c5211c6106161ad82e5006e3e1a0b9c7b707da1cd419990b30efe09b41b341558d520cea098c89718ee02f45d74113a68602ea073c02b001502660c1801903ad01be0fe801903c1017e0378376803b575c00e4019803217ecc1d805f0032000c04c804306da552c07385fb039a1d6c38b97210db2093413b40998032461c00c805f000617ec20d834d00be006400193bd0132552c07385fb0836010c1938717046a515c1a2823f2e3a0a74877839f02e5039eb8d801980c2006402f89f30016029c065918d020204e416a84270ffe49d403d806b828206fc098401980c201ac00c96ca80d7018405380cb157a083c07e805f13e606342f58061014e032c2ec9593015e240c0b988012a3601ac11a40e18196199c16a406bad96017c0c281132c124a640a781cf03964e0411b806b21f9017e07380e106a202bc0cc85fb02aa010c1b6831d00be00ac38b823500161b64ab28223034e14d40b6415586a202640cc80af01c208d4015800b080e1b640aa8197073e0f7c0ef419786a202bc0708199046a00ac0058155013210bc42e9281032e266c0b6419786a2026405780e1033208d4015800b02aa10bc42e9281133621c40d34155832e21c40aa419986a20182070c41b030a080cb078351015e024c0c282550016053c07040e58bd60392070c0e101be06140cc825d05e243cc837855921ed06660c2824b033100661698195003109569de825502be072a1a8c0a701cf032c073986705a90d260158060865f14f4a8241358f6604d218cc5dd078e0efc1ba8430821f17742fa810e82fb05f4065419f9d425fac0cf41599f763fa40da8fdc8147009400a851b052a05641fa80a2861b0edcaa8430b88c238b2122c2451ed6447415e912c848b091400f834b22310bce1d9901685d70bac90a8f890696483a175c2eb003e0af491642eb9f22096c7cc404b8c1a012a174cc1502ce3462158cd792d1a307a140c08127a60692112d04705d644b20f1d78b07be49e442d978e81db1b1c07641c5aeb60bca09fcb6b0d9204fa095c12b16d502c67b583051ecd02b620183dd015901f61d0860d074e0ac201ac3c1006a447c12b912e806b0d7417a91188007010c18e80cb0056002c05782250eb607141b88abd231a004400191872d9206140f180d500fa1b64120803507fe050201ac0cb0bb20f74216961d10b6217441b880105d25f3418583530069000e06585d907ba000c02d817f085a587416c885d0e42047c0e880b1107108960e286310056) (ReplayFast.packedGroup 6 0x2bea5a800281574fdc00140a7a76a000a052c5f1000502662ed8002812717cc001408f8bea000a045c7b1000501ee30a800280eb184400140718c1e000a037c60d000501ae305800280c717740014037806e47c2029c0532256096c88d405385ca00dc88c404ba256076c897403b85ca0c1489e401d8f6e000a003c03b078e001c0078a6c800f000c1e387830f0a16dc2d786130b820f4c2de804b007620c421881ef009e001c031806b003a0c7c06382352e3a01bc04a800500a60ae49e14053800602142d785b707a617042de861300961e04029823480df09e4020811100fe0882035c00300c616dc2d7861307a617042de804b078e1e0c3c2803b106210c40f780072de65bc419382e730d64c64035806f114e047411a819d008101be00183c7263216dc1e985c10b7a16bc309804b0f0a0f443c18781079a027425e84c304ca2dfc183854725ae1b943b6823919d20674030406b800616dc2d7861307a617042de804b0076001c1e695d706ce01d411a876d033a0104aab84bd00c1018e00185b70b5e184c1e985c10b7a012c3c18785007610c400383cd04fa027425e84c3012a018cb79806f16fe01ac1b3406f8b6e16bc2de854700d71db42b7800b0b6a19aa031c0030b820f4c2de85b70b5e184c11a8085007610c40f7804f0096001c1e883c70f020b24063835f12f20c6415c93c305de014eaab800b00a603d201dc003007616dc1e985c10b7a16bc309804b00c61e0c3c28831000e16bc2de809d1396073c03585470ef6118c34283a280d714ec34c82a080c7000c01d85b707a617042de85af0c26012c00387850f060f343db883100c6073c0e88163022201ac04080eb0ef601bc1968459139501be3c1800707a20f1c0af94d30e6e013c167862904ea4c04a2396052d6203e4184878101de045c0c885ef081e07141768dbe80d707440e78111003614ec02b836702bd018e00185b707a617042de85af0c26012c04e803b800616dc1e985c10b7a16bc309804b000e0f3401d806b097a038c1b3804900de4d3c2b8806280df001c1e6873506cd01ae11a816d1b4100ee1e985bd0b6e16bc11a800707a201ac0378df70076056ca3e82cf026236fa037ce5f03723682035c0030b820f4c2de85b70b5e184c11a804b0f0612f4261806b2fd201bc03894d31cbe285c6fb8e6d11de0d546814071800616dc1e985c10b7a16bc309804b097a08d400383d1078e0b3cbf596c126324f9cbb982b3033d01be3698e69103204fc0948df680d7000c11a85b70b5e001c1e883d3078e16f401d815b2f820124a3e80250222063416783750016014c14281171b91018e3b680618046002a029c1691c3500f61108012806700f4129824f00a600cc030806b0ed618ec2a783f700c609847ce406b80060fdc2ee81d90f0217cc08d82e280c7000c00e823506fe093c0d0804080c3000c1bf803d049e007402981a107ee004c11a86b32e2a09840204053800600f4128802b00a6093c00e83f706fe1774c118003003a010411a4053800617c41298251063e08c41fb828906fe17740ec82610fb65c540298521263e1accc4582ee806700cc00980030be200f4128824f003a0fdc1bf85dd04421484c1185728067000c1bf803d049e00740d08251063e0fdc144806b046a06ac03180610d5200ca035c03d04a20fdc13482610ef61f6cb8a8663018e1b3431d800529a500ce47a803280c7181c748972080c3150400d4043aafe000a01ec00300c2018c2f8804300f600741fb837f0bba07bc21886130192010498893c306f61dc401e406380060dfc03d801d0342002c021823500c6000c00e823506fe01ec0d084870016010c0b58169119a2fc41cf83aa80c704ec7ac80f106b10186001801d0469010e18f804280ab442c8388559220d010e00183f705120dfc2ee81ef2e9a0bf4210800300aa0dfc1fb85dd03de5d34180805b00aa01ec021800b203e008a02dc07716390156001807b008600742ee85f100a2012414a857108824fd2028c00307ee55fa021c003003a0fdc1bf85dd1d0e5dca01ec31f04f500ce2ba82e100160d641d682bd070900b62ad909a8037133c19b40198cee017a009d2670005004600a8013008e0862002c219008e0d7c0674003802204e400280cb157a030c0014005829e000cb658093014e1ecc536841301d2018c37582372049000e02180af005a5b2c21287b90006006405d84250692004411a80210196002c1ee83992fbe2174940880110b6210c1fe832b03a64a74b318abd0bb25f3478582130fda1c9439386bf025e048c05a801b02ea03dc3968005050e1d14155401b825e1c9c392832b07ba0ff40e987ed114208543a28672802300440f98032802300440218011015e5b2c02a8de910ba4a0416a801b0f72000c00c803d30da075a01ed6cb00221ee40018de910c21f4418e80510016197402d873904465b2436c93cd0e0d006e057801100aa37a442e928100a2002c00d816b1336026200dc0af002201546f4885d00a2002c16a81212502216c93a831d0036018404c818303ea01ac0a083fd0cba0b1439c873d2d921b6407082dd007a177c0a583f703e202cc9e68de910c21f443f3831d0e0e1c243e9810b0d7e191c06c808b04850186057801100aa37a40bc885c80b70c7c287977c80ab06a40e4839f003205fa019c0110006)))) (q (q (ReplayFast.packedGroup 6 0xdc43548225027e00648a4805f0e060e2c132804c80330dc42ab8031071600640dd935f21b100668268019207d04fe53f913a825701ac08a823480bf4384b9a805e82470294047862080930294047844f01620914c088048819f08d4067806b0229033e04780a5019e02c411a800b06b23dac14682f92259033e0678235034a01c411a828d00d61aa42819728822b0294047915302c2445a067c0a5011e16a42279525099a009601280ce821b0c7420181771a4903ce0b49084813f027c069886d0c4d025604d8095005d039e08a815c8197032c25e807a817b421488b81ad20ad011e02a8234802f005c0238104815305a40b58bcf017a2d4204fc8cd05d1019e0338c1e80ef20f4a3240618da6034408b82851f7501361cd8030804f009c0e7403580ee442a013c09d006a009ca4d40358a1a027c0308771009a00d2030c13f00c1027e04e80270016526c02bd153227215648424055814e015c02a406d8a1a029a02ac1cf03a2029c0a2850c809302a40a94037875600dc0d493e7009203cc036855300aa110403b406da0e2027c26384bd221a441c036867701cd03ce83883ab006e15fc04f84c7098612f48869105220e01b433b837910ea231c9ab40e786f221cc99381e680ef41c402a855b253e1a2403b409f80e2442203bc641006100de1d58359035200dc04f800a806f0eac034850d075606a401b807728ca4f9a02ec6d3040e01747da40af882235aa003c3bf000d00b69ca802d237502867f99027037640c204bc1e725da0df2025c0970142073c04088f48077012c01d81728097012c89640ab880635cc3a98d2e80e313fc038817b09e6029a038c4f3084a0c741ef80ab00c6047411a80af183e1004bc7885b10ba49e493a928127c6002c0528071011635e415895c50a361bccb968d7281570f7c18e8baf015e307c055978f10ba200478580f304c6039a057c42509e604d40bd83df063a13cc6bc8403306a216c42e9275015e4a044008baf2f9a598c08f86f30f2e17ac00581011ae65f6cbd28234815713fc18e8193175e307c6bc85d90bde388c74486f30f2d0136026806908da18a4055810d0016048c0a8836512fa3cd2067c50b019e02ea02ec6c70255003e0ba81290416003c0db805d014a146cb4683df10b6294202ec2b501ba04a4105840f063a59c4651814102ae00845bc891907ba216c072927900ba1ce4b52854102c6008a0a0d18f127249e464a885b2a9605e45bc400f82ea04a4105817d051e1b7c0078b79231a0a9a007c3f1001e0504181955f194505f6375801d22d105d615d8c2880e302940384173a2920bd489d41158a3604520afc17502be05ca0bac15f24a905ce92c86f923d1057e0af86f10dfe47aa0afd2570dea478a0a9cf6d22920d2c897407d80fa2efa071c50b0da502c62279364815302c40f483572259021e043846900d211ac3148de50315027e05280990b15025e175818505d6025c7c582571f25025e17582f906c24842013c027013a025c236846b0762054a03ec6df16f1009e0138057813a1432013c09d0aa601ec01380e304de09a43b8877306ca487c8f990c7237208ec90e4027813a0d9404e80a500ea015c03d80ab004e01f4138826f218e196489f90f506161dccbf24091803a1df2033c0dd1979009e04e8069012e015c01381a906d2019c138826f04d2431c88d833101220a5c18682cb1bc25facc2d96c1015205d440e82fd02be4c9c884809f205646fc832834f192e0b5c8e8409f8aa607b2048c09d004e015c034836900ce09c4137911b0662431c2a981a901a2112c0ff823d1bc1019e04e836900d20244033809f294a05f204fc09d00d20da403380912472485c12d94a5245d019e04e836900d2015c01380672d82112c139837324361bc490c4067813a0da4034809f218e05fc033941302e605f412d922e80cf06041b9827324864704033902c830348f422591bf2056019e0688067052e42ea0bfd21b24321bc490b409f84d6027a0bec173060a0dcc907417b89fe351a0bcc3dd2f1d04ce5ce97d9176d015e0bc80ab00ae04cc05081c7068e048c05285710142164c241413380f61dc40998123014a15bc0408123014a01ec3b8964d0add05e603d81790ee602ac0e8819701c7038c04e807c82f305e41b5822f0da505e60e880a500f6048c0bc8771253e15ba0bcc0ab01c607440cb807d03a2072c0558197099215b43bd97051e41015e02b933482eb0344054926c806f05d40bc82e5006d05e68f9825b23f105d68fd920104ae47d20b9c173242a484417a922282e705cc916829f247105ce12b835d2465054e0b6851b038e054a001c1730005043e087800280fb01f4001416db156000a0aece310005054e160800282a30e34001414f9fb2000a0a6c2b30005052e21980028107020c00141458516000a0a0c22d000504160828002827f0e2400141398a96000a013c027000504de18b8002826b4acc00141338546000a098c3c5000504be47080028253269c001412784be000a092c66d0005048e15f8002819b03340014121824a000a08ec11d0005046eaed80028227238c001410b86fe000a081ce2f00050406367800281fb250c00140f99d16000a07bc6d7000503d63fa800281e35a5400140e3a7ea000a070d53d00050366ad580028197559c00140c3aaba000a05dd19f0005) (q (ReplayFast.packedGroup 6 0x4a1c2f592690e7603543cb867b02121b6c023875d001220bc28c872c805b200411a83dd2fb6349402680aa804f009c2018390804f000c5cf4019800600b45cf805b005a2d6400c8027063a0f7c0b183352b4100b602d8019111600b4104927910b62464035c0031111016e00c805b00d646346bc406b977e016c00cc019000608d40358b59173e103c1c8406b80062af48c68d4718ee307c18e892f015a089c7088cbd1cba04341248cf8803308d400c8d79231a2efa00cc08b005603f400581a100310156000805480cf0e5c4904061a2a601bc89d405f8002189c1fd82ad0c724a1a02ec00300ba353c5db85d905b1017618a80030dbe103402e8b9d07be4c6c1eb831310b6166434e9275026662843c9405d881a1b7c18a85d907d65f343ff8805101249d43e888fd0f261c243c587390d3a627a02dc08b026a05542864033a55a00ca02bc6b70dc901566d1952704090136340829b10ba17ac080800a8093061c013404783a603ea00cc5530031011603188d6807716f405140358116070200fc06301c5005e0f2801e8023004400b40318e2a0cba003c0071cb1008602a811c803b026410d4019a10a034c0b58169231a2d42001c001003a038400e982d000200c4001801d0206015401d80d501e20e04033801900421b4c4734021804202440188055000601b401d80d501e20dbc37593b7003a03ac4409773006a1dfc1928883230a057a00cc001006200ec06a80f1003a040c0338021012201541b786eb006a011c05f807d003100ee0008021012200c49db8035003a1dfc03680470006040c02a80eb110212fc01d8415024e10fcb8e832500ba0b7c82b403b81d60dbc1c0856b0dd6028403e82a7017e3ebc7d38fb31f5a50247d84031808e00c401ac001003a0084048877f00da011c001810300aa05140ad883d09b603d41b183b527721f8413c8195064a026cc0a96af0002051407a801d0206015401a800b260600ec0b280a9210900ee00080f5003a040c06e832900c100d606580e680431aa4036400380aa08d4000801d00061d8404892eb05a2008400e80030ec202441388269015d00860008055003a040c00181490621000e0018001003a040c6c880d0800700746c880010042000c023801d0206002c369803502b203cc08b4035850a03cc0054031803a02f2010c001008e104400e810300aa03c409781270876002c166813707de139c02e82a910e205c2001c04700060694018801d007601540d1800301fa021426684c3098e364497580352e52046419c838b029e0084184819504d6062400086eb003a040c02a819f008e002c022812d054e41a2022c6eb112e3fbc07f828e8063000400e803b026200c403992eb0d525ca498184ee807701540588030806b0c8c12782f28063011c0d2800380020154227801d02060224001934e80433644859982e803341a492781bb2419000600c806b0002008408a804680430004053806b22a600040238021036a00da010c06b210900660538001803202940008021011e2d6400c808f1822029400585e3063a0f7401884032b420394330885b10ba218c39f873b24ea1e5c36d81d300320294005808f0bc616a42d985d901f6050c41f8517185100c6049808f185e006600c8031014a0004010800b011e178caec8caf16f200d41ee800f24f90066049808f0062082c052800100421bac074801900fa403a00cc0310032023c04982830bc6082c0fc927910b6246200cc093011e082c37580e9003100c60498031007610046ab403b812600c46ab803b012600c43308d7880770294000802101262efc018c031063a103c00085e3306a216c93c802d03ed00d628b840f03aa246433083dd0ba6216c42e927d1b6a3a2493c88531002036c06b95c503ee22e436d816f0172242a018c0a5000200845cf800b2ce2345455e8fe718d100b60b1802680330a9480740018062000400c8083046a029404785a90b6600d4a4d8689097a19042a49525072602940478093005900d600c8235014a023c14080408063006411a80a50d164a7c98080810081000600c8001006200ec0008035003208d405281a5067a20f49809303009900d600c8235014a023c066813d12260104018c0a50091000601d8019010608d4052808f01260004066813d12260104a4d929f0d1212f43208393005b01c404f9076800300ec00c8083046a0294005808f0002113c0d08081122603aca93934f268e4c040d283b70c661a8425e97b11c2609acb8f81bc8003010419f8083014a023ca4d929f0d1212f432094ab006219c41ca93e7006a0d8cc0a937711d6193440d88c311824cbc376822b00020114016403b846a016c0ad93e700760064052808100ad016e11a85a900be142c0f5805b024606aa02dc05f00860eec1db85a903d6142c01d801901060294047929f00b65d341838327305d017e01d8019014a0e1c02bd3010c6a20b201dc019014a00ec1c3930126064c94026c6a10ef500ee00c8235014a00ec0d58049a9364a7c34484bd0c821dea01dc019014a03acb90952680330064052800b007601c479a403b80320294005806b00ad00660958049011e033c052844f046a002c03d804d0ee61cd40c5803b27ca0062026c0a5011e16cc09c952500e20a32024c08f019e02942278235001601249a7812b034a006604780a50342) (ReplayFast.packedGroup 5 0xb1c1418ff50872003a00bc00100c601d42868021046a003400940118022004e25e804080231b4ca2e800b00461ce400880c502d2045a008d1312296156483e400d8002018c03a850d000a0084001800d097a01cc00880170222549401e8095029a03b4369803b0025005e002800d002200840018051008602ec00f83b90c4200e40768013864e16d487d401180e6008400880632ee64c44012400d8002008403180750a1a001406c800d00261b4c0b182350d52006c0d28e912e421ce41a180c505ce01e407740138002018c03a850d00260144088803d00fe1aa413c82b7307900560ec8032801b02040068051022200f2006c0010da60204075806300ea143425d8021046a001406c81d900e2001c00181a50ef60444ab093d308f615a42e2889300ae003400a804f2de63d3c07783b9064e064452a8116801b008401787f305260a840224005804208d4000800d00c601c400180051a8e1b1400b80d51b5e03e405984ed195d005e1d48caf021631a418d95a901824b0c47c400580c6003406c807111a20f7c18e95a110b6218493a87e7000a004c064814b021602cc06380b7002e041a002c001063a0f7cad0885d2502100c03880ed0da6043c1de858d054e35cc07c886701be08640028066802f002c06a821c801b018c06c80031aae35e4b768627190e042c25a400980060064004800d1aae01c400180d9025200aca148147002e01840058029046a00742bf82da801b002400c800d063a2efc00bc135011600ac07e81252852051c8c39103235214340aa9574801b002400c8017063a003200ec08b006a5fac7eb400d83520f740388003001a009c089832700be204c2ec842d0f3221749f58d00801b000403891030116011c07c886701aa037c3d385d9157a1ae40c78c7f0166003468040178032002400e83dd00e208d40618029013a00b488190f71ec2022c02380f9024203543d382010bb22af4b0e842d18fe005c42e93b300b243c2023c6eb00be0a9c87e402d805200b40aa86090116047c02f805d198500b6014802781f2035417b87a702362af418f8c7e803b01c401382350092015400e802d01320184286806900a500b6000850d00e9009e03881a90a1a00b2004c02700120c74035402d8002023407b813f00ee3da2004c0270032000c0048888803b000411a850d009203dc043804a80130f74ad0885d1002100c0e9885b042649d40bb80710bb25f3408f8009005a072c0c3800b0bd649a4aa1873b0f2e19ec36d8047003a20bc28b8d2e801300041ee95a110ba4a04b31929d0c9e200478580b50172176443087e70806074c42d821324ea05dcb07841b0016))) (q (ReplayFast.packedGroup 2 0x19dc000806300ea131c83d84c320e6192c010907926ee5d3493f8fb9020a586401f852502da00c42bc8065012d003e0038021046a000c0b38d150e3e3492005cff520ea41cc83d80db292d001e000800d004208d403180750a1a001406c8071000e000c008801501d21bac00b945d0016008c39c82c3051e) (q (ReplayFast.packedGroup 1 0x24003800d004208d4002800300163044602839d006e442a005c0010012008411a800d02764f9c03180750a1a00140078f5320ea131c261907b0016) (ReplayFast.packedGroup 0 0x20024031802100ea143411a800d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38279 : (runProg 6 (evenMask 217) (s38279,get4 s38279 0) p38279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h62 h64 h72 h80 h84 h92 h102 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R (R (R Z7071 u16 16) u80 80) u92 92),(R u1 Z3 1)⟩,⟨Z769,(R (R Z4439 u39 39) u103 103),(R (R Z7705 u92 92) u108 108),Z769⟩,⟨(R u29 Z1556 29),Z5248,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),Z6186,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z129 65),Z3672,(R (R Z7304 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),(R Z4599 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),(R (R Z5481 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z6356,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3881,(R (R Z7432 u16 16) u80 80),(R u8 Z372 8)⟩,⟨Z1197,(R Z4970 u102 102),Z1197,Z1197⟩,⟨(R u56 Z2047 56),(R Z5624 u102 102),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2856 56),Z6556,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z542,Z4195,(R Z7513 u92 92),Z542⟩,⟨Z1380,Z5114,Z1380,Z1380⟩,⟨Z2247,(R Z5802 u102 102),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6830 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7096 u92 92),(R u65 Z26 65)⟩,⟨Z900,(R Z4478 u102 102),(R Z7747 u64 64),Z900⟩,⟨(R u93 Z1594 93),(R Z5278 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),Z6244,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z194,Z3738,(R Z7332 u92 92),Z194⟩,⟨Z1111,(R (R Z4647 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1830,(R Z5523 u102 102),Z1830,Z1830⟩,⟨(R u124 Z2662 124),Z6412,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z462,Z4070,(R (R Z7448 u16 16) u80 80),Z462⟩,⟨Z1229,Z5001,Z1229,Z1229⟩,⟨(R u109 Z2122 109),Z5667,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z6614,Z2946,Z2946⟩⟩,⟨⟨Z561,(R (R Z4224 u39 39) u103 103),(R Z7547 u108 108),Z561⟩,⟨(R (R Z1437 u20 20) u60 60),Z5141,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2303 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3245,(R Z6867 u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R (R Z7190 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z936,(R Z4519 u102 102),Z7803,Z936⟩,⟨(R (R Z1658 u80 80) u92 92),Z5424,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2519 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3793,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u8 Z263 8)⟩,⟨Z1139,Z4906,Z1139,Z1139⟩,⟨Z1856,(R Z5554 u102 102),Z1856,Z1856⟩,⟨Z2744,Z6464,Z2744,Z2744⟩⟩,⟨⟨Z495,Z4099,(R (R Z7464 u16 16) u80 80),Z495⟩,⟨Z1309,(R (R Z5031 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2180,Z5710,Z2180,Z2180⟩,⟨Z3017,Z6680,Z3017,Z3017⟩⟩,⟨⟨(R Z587 u16 16),(R Z4335 u102 102),Z7606,(R Z587 u16 16)⟩,⟨(R u93 Z1489 93),Z5172,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6052,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R (R Z6934 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R Z7240 u92 92),(R u1 Z91 1)⟩,⟨(R u84 Z1018 84),(R Z4556 u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1737,Z5447,Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,Z3850,(R (R (R Z7416 u16 16) u80 80) u108 108),Z343⟩,⟨Z1165,(R (R Z4929 u39 39) u103 103),Z1165,Z1165⟩,⟨Z1937,Z5593,Z1937,Z1937⟩,⟨Z2828,(R Z6516 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z511,Z4152,(R (R Z7481 u16 16) u80 80),Z511⟩,⟨Z1352,Z5072,Z1352,Z1352⟩,⟨Z2210,Z5742,Z2210,Z2210⟩,⟨(R u124 Z3035 124),(R (R Z6781 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z671,(R (R Z4390 u39 39) u103 103),Z7674,Z671⟩,⟨(R u29 Z1505 29),Z5223,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6126 u92 92),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3375,(R Z7009 u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3458,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u1 Z10 1)⟩,⟨(R Z774 u80 80),Z4447,(R (R Z7716 u92 92) u108 108),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),Z5253,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6200,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z148 8),Z3679,(R Z7309 u92 92),(R u8 Z148 8)⟩,⟨(R u93 Z1070 93),(R Z4618 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5489,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6366,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3885,(R (R (R Z7436 u16 16) u80 80) u92 92),(R (R u8 Z378 8) u16 16)⟩,⟨Z1201,Z4978,Z1201,Z1201⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R Z5631 u39 39) u103 103),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6572,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z546,Z4204,(R Z7519 u92 92),Z546⟩,⟨Z1402,(R (R Z5119 u39 39) u103 103),Z1402,Z1402⟩,⟨Z2255,(R (R Z5822 u39 39) u103 103),Z2255,Z2255⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6840,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7136 u64 64),(R u65 Z30 65)⟩,⟨(R Z906 u20 20),Z4486,(R (R Z7753 u64 64) u108 108),(R Z906 u20 20)⟩,⟨(R Z1628 u64 64),(R (R Z5285 u39 39) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2506 113),Z6256,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R Z7344 u92 92),(R u65 Z226 65)⟩,⟨Z1118,Z4654,Z1118,Z1118⟩,⟨Z1834,Z5527,Z1834,Z1834⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6424 u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z471,Z4078,(R (R (R Z7452 u16 16) u64 64) u80 80),Z471⟩,⟨Z1254,Z5005,Z1254,Z1254⟩,⟨Z2150,(R Z5674 u102 102),Z2150,Z2150⟩,⟨(R u62 Z2965 62),(R Z6630 u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z565,Z4231,Z7559,Z565⟩,⟨(R u29 Z1470 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z5988 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3259,Z6885,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R (R Z7194 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),Z4526,(R Z7811 u64 64),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5431,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3800,(R (R (R Z7404 u16 16) u80 80) u108 108),Z290⟩,⟨Z1143,Z4910,Z1143,Z1143⟩,⟨(R Z1865 u108 108),(R (R Z5561 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2750 56),Z6473,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z499,Z4118,(R (R (R Z7468 u16 16) u80 80) u108 108),Z499⟩,⟨Z1316,Z5050,Z1316,Z1316⟩,⟨(R Z2184 u108 108),(R Z5718 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3021 u60 60),Z6704,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4342,(R Z7638 u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1493 93),Z5182,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z6084,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,(R (R Z6938 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R Z7289 u64 64),(R u1 Z101 1)⟩,⟨(R u84 Z1025 84),Z4564,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1759 u102 102),(R (R Z5456 u39 39) u103 103),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2556 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3857,(R (R Z7420 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1171,Z4936,Z1171,Z1171⟩,⟨Z1946,Z5601,Z1946,Z1946⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6526 u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z519,(R (R Z4158 u39 39) u103 103),(R (R (R Z7485 u16 16) u64 64) u80 80),Z519⟩,⟨(R Z1356 u92 92),(R Z5093 u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2230,(R Z5760 u102 102),Z2230,Z2230⟩,⟨Z3045,(R (R Z6785 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z718 u80 80),Z4401,(R Z7681 u64 64),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5228,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2386 45),(R Z6144 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3397,(R Z7017 u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R (R Z7079 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4452,(R Z7734 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6216,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z175 84),Z3718,Z7314,(R u84 Z175 84)⟩,⟨(R u93 Z1083 93),(R (R Z4623 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z5502,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6386,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4050,(R (R (R Z7440 u16 16) u80 80) u92 92),(R u65 Z434 65)⟩,⟨(R u8 Z1209 8),(R (R Z4983 u39 39) u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5653,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2916 u61 61),Z6584,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z551,Z4211,Z7528,Z551⟩,⟨(R Z1409 u92 92),Z5127,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2265 u60 60),Z5838,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3211,Z6848,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3527,(R Z7154 u108 108),Z35⟩,⟨(R u84 Z921 84),Z4494,(R Z7775 u64 64),(R u84 Z921 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5293,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6272,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3763,(R Z7355 u108 108),Z244⟩,⟨Z1124,Z4672,Z1124,Z1124⟩,⟨Z1838,Z5535,Z1838,Z1838⟩,⟨(R u113 Z2708 113),Z6440,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,(R Z4086 u102 102),(R (R Z7456 u16 16) u80 80),Z478⟩,⟨Z1278,Z5014,Z1278,Z1278⟩,⟨Z2157,(R (R Z5681 u39 39) u103 103),Z2157,Z2157⟩,⟨(R u124 Z2986 124),(R Z6644 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z573,Z4251,(R Z7577 u64 64),Z573⟩,⟨(R u29 Z1475 29),(R Z5158 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z6008,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3296 124),(R Z6894 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R (R Z7198 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z968 84),Z4533,(R (R Z7831 u64 64) u108 108),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5435 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3827,(R (R Z7408 u16 16) u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨Z1147,Z4916,Z1147,Z1147⟩,⟨(R Z1869 u108 108),Z5572,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6484,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z503,Z4123,(R (R (R Z7472 u16 16) u80 80) u108 108),Z503⟩,⟨Z1322,Z5061,Z1322,Z1322⟩,⟨(R Z2188 u108 108),(R (R Z5725 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3026 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4352,(R Z7660 u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1497 93),Z5211,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6104,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3335,(R (R Z6942 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R (R (R Z7296 u16 16) u80 80) u92 92),(R u65 Z115 65)⟩,⟨(R u84 Z1034 84),Z4586,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1763 u102 102),Z5463,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2575,(R (R Z6342 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z356 8),Z3873,(R (R Z7424 u16 16) u80 80),(R u8 Z356 8)⟩,⟨Z1180,(R Z4957 u102 102),Z1180,Z1180⟩,⟨Z1950,Z5610,Z1950,Z1950⟩,⟨(R u56 Z2841 56),Z6534,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z530,Z4163,Z7492,Z530⟩,⟨Z1360,Z5101,Z1360,Z1360⟩,⟨(R Z2237 u108 108),Z5782,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z6789 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z722,Z4420,(R Z7688 u92 92),Z722⟩,⟨(R u93 Z1529 93),Z5235,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6170,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3417,(R (R Z7038 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7084 u92 92),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4470,Z7743,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5267,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z182,Z3726,Z7320,Z182⟩,⟨Z1101,(R (R Z4630 u39 39) u103 103),Z1101,Z1101⟩,⟨Z1826,Z5515,Z1826,Z1826⟩,⟨(R u113 Z2617 113),(R Z6400 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4056,(R (R Z7444 u16 16) u80 80),(R u65 Z447 65)⟩,⟨(R u56 Z1216 56),Z4992,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2096 45),Z5657,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2933 113),(R Z6600 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,(R Z4219 u102 102),Z7533,Z557⟩,⟨Z1414,Z5137,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z5960,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3237 u61 61),(R Z6856 u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3538,(R (R Z7173 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z926,Z4512,(R Z7797 u108 108),Z926⟩,⟨(R Z1654 u92 92),Z5306,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2514 113),Z6288,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3769,(R Z7376 u64 64),(R u8 Z258 8)⟩,⟨Z1134,Z4692,Z1134,Z1134⟩,⟨Z1848,(R (R Z5543 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2720 113),Z6456,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,(R (R Z4092 u39 39) u103 103),(R (R (R Z7460 u16 16) u64 64) u80 80),Z488⟩,⟨(R u93 Z1292 93),(R Z5024 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z5693,Z2170,Z2170⟩,⟨Z2999,Z6660,Z2999,Z2999⟩⟩,⟨⟨Z580,Z4322,Z7589,Z580⟩,⟨(R u93 Z1485 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6024,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z6917 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R Z7204 u92 92),(R u65 Z71 65)⟩,⟨Z979,Z4550,(R Z7845 u64 64),Z979⟩,⟨Z1733,Z5442,Z1733,Z1733⟩,⟨(R u49 Z2532 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3842,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u8 Z303 8)⟩,⟨Z1155,Z4924,Z1155,Z1155⟩,⟨(R (R Z1920 u102 102) u103 103),Z5588,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2787,(R Z6502 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z507,Z4138,(R (R Z7477 u16 16) u80 80),Z507⟩,⟨Z1330,(R (R Z5065 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2198,Z5732,Z2198,Z2198⟩,⟨(R u124 Z3031 124),(R Z6772 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4378,Z7665,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z5216,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6112 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3352,Z6950,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u65 Z125 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R (R Z4592 u39 39) u102 102) u103 103),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1789,(R Z5474 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3877,(R (R Z7428 u16 16) u80 80),(R u8 Z363 8)⟩,⟨Z1190,Z4965,Z1190,Z1190⟩,⟨(R u8 Z2043 8),(R (R (R Z5617 u39 39) u102 102) u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u56 Z2847 56),(R Z6544 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z536,Z4172,(R Z7500 u64 64),Z536⟩,⟨Z1370,(R (R Z5107 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2241,(R (R (R Z5795 u39 39) u102 102) u103 103),Z2241,Z2241⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6805 u64 64),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4431,(R Z7697 u92 92),(R Z748 u16 16)⟩,⟨(R Z1552 u126 126),Z5241,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2421 109),Z6180,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3430,(R Z7067 u64 64),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R (R Z7072 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z771 u80 80),Z4442,(R Z7706 u92 92),(R Z771 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5249 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6188,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z130 65),Z3674,(R (R Z7305 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u29 Z1050 29),(R Z4600 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1814 u103 103),(R (R Z5482 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),(R Z6358 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3882,(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R u8 Z374 8) u16 16)⟩,⟨Z1198,(R (R Z4971 u39 39) u103 103),Z1198,Z1198⟩,⟨(R u8 Z2048 8),(R (R Z5625 u39 39) u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u56 Z2859 56),Z6560,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z543,Z4198,(R (R Z7515 u92 92) u108 108),Z543⟩,⟨Z1381,Z5115,Z1381,Z1381⟩,⟨Z2249,(R Z5806 u102 102),Z2249,Z2249⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6837 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R Z7107 u92 92),(R u65 Z27 65)⟩,⟨Z901,(R Z4479 u102 102),(R Z7748 u108 108),Z901⟩,⟨(R u93 Z1595 93),(R Z5279 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2497 49),Z6248,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,Z7335,(R u1 Z195 1)⟩,⟨Z1114,(R (R Z4648 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1831,(R (R Z5524 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6414,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z465,Z4071,(R (R Z7449 u16 16) u80 80),Z465⟩,⟨(R u84 Z1232 84),Z5002,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2133,Z5671,Z2133,Z2133⟩,⟨(R u62 Z2952 62),Z6616,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z562,Z4226,(R Z7550 u108 108),Z562⟩,⟨(R (R Z1438 u20 20) u60 60),Z5142,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2305 45),Z5976,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3246,(R (R Z6868 u64 64) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R (R (R Z7191 u16 16) u80 80) u92 92),(R u1 Z44 1)⟩,⟨Z953,(R (R Z4522 u39 39) u103 103),Z7804,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5425,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6301 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z267,Z3794,(R (R Z7401 u16 16) u80 80),Z267⟩,⟨Z1140,Z4907,Z1140,Z1140⟩,⟨Z1857,(R Z5558 u102 102),Z1857,Z1857⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6466 u108 108),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z496,Z4101,(R (R Z7465 u16 16) u80 80),Z496⟩,⟨Z1310,(R (R Z5035 u39 39) u103 103),Z1310,Z1310⟩,⟨Z2181,Z5712,Z2181,Z2181⟩,⟨Z3018,Z6692,Z3018,Z3018⟩⟩,⟨⟨(R Z588 u16 16),(R Z4336 u102 102),(R (R Z7617 u64 64) u108 108),(R Z588 u16 16)⟩,⟨(R u93 Z1490 93),Z5173,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z6074 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,(R (R (R Z6935 u16 16) u80 80) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R Z7246 u92 92),(R u1 Z92 1)⟩,⟨(R u84 Z1019 84),(R (R Z4559 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1752,Z5449,Z1752,Z1752⟩,⟨(R u113 Z2553 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3852,(R (R Z7417 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1167,Z4930,Z1167,Z1167⟩,⟨Z1940,Z5598,Z1940,Z1940⟩,⟨Z2831,(R Z6520 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z512,(R Z4154 u102 102),(R (R (R Z7482 u16 16) u64 64) u80 80),Z512⟩,⟨Z1353,Z5088,Z1353,Z1353⟩,⟨Z2211,Z5746,Z2211,Z2211⟩,⟨Z3038,(R (R (R Z6782 u16 16) u80 80) u92 92),Z3038,Z3038⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4392 u39 39) u103 103),(R Z7677 u64 64),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),Z5224,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6130,Z2382,Z2382⟩,⟨Z3392,Z7010,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3460,(R (R Z7076 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z776,Z4449,(R (R Z7722 u64 64) u92 92),Z776⟩,⟨(R u29 Z1567 29),Z5257,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,Z6202,Z2469,Z2469⟩⟩,⟨⟨(R u8 Z152 8),Z3707,Z7310,(R u8 Z152 8)⟩,⟨(R u93 Z1076 93),(R Z4619 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z5493,Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z6368,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3886,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R (R u8 Z379 8) u16 16)⟩,⟨Z1203,Z4979,Z1203,Z1203⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5632,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6574 u108 108),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z547,Z4206,(R Z7520 u92 92),Z547⟩,⟨Z1406,Z5121,Z1406,Z1406⟩,⟨Z2257,(R (R Z5823 u39 39) u103 103),Z2257,Z2257⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6841 u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R Z7145 u108 108),(R u65 Z31 65)⟩,⟨(R Z907 u20 20),Z4487,(R Z7767 u64 64),(R Z907 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5286 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6260,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R (R Z7346 u92 92) u108 108),(R u65 Z227 65)⟩,⟨Z1119,Z4656,Z1119,Z1119⟩,⟨Z1835,Z5531,Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,Z4079,(R (R Z7453 u16 16) u80 80),Z472⟩,⟨(R u29 Z1255 29),Z5007,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,(R Z5675 u102 102),Z2151,Z2151⟩,⟨(R Z2970 u60 60),(R Z6632 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z567,Z4232,(R Z7560 u64 64),Z567⟩,⟨(R u29 Z1471 29),Z5152,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),Z5992,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,(R (R Z6886 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4527,(R Z7814 u64 64),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3806,(R (R Z7405 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1144,(R Z4912 u102 102),Z1144,Z1144⟩,⟨(R Z1866 u108 108),(R (R Z5565 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2754 62),Z6476,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z500,Z4119,(R (R (R Z7469 u16 16) u80 80) u108 108),Z500⟩,⟨Z1317,Z5058,Z1317,Z1317⟩,⟨(R Z2185 u108 108),(R Z5719 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3022 u60 60),(R Z6708 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4346,(R Z7641 u92 92),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1494 93),Z5186,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z6092,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R (R Z7293 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u84 Z1027 84),Z4566,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1760 u102 102),Z5457,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2557 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3861,(R (R Z7421 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1172,Z4952,Z1172,Z1172⟩,⟨Z1947,Z5602,Z1947,Z1947⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6528 u92 92),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z522,(R (R Z4159 u39 39) u103 103),(R (R Z7486 u16 16) u80 80),Z522⟩,⟨(R Z1357 u92 92),(R (R Z5094 u39 39) u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2233,(R (R Z5762 u39 39) u103 103),Z2233,Z2233⟩,⟨Z3051,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R Z719 u80 80),Z4402,(R Z7684 u64 64),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5229,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2394 45),Z6148,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3401,(R (R Z7021 u64 64) u108 108),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R (R Z7080 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4466,(R Z7740 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),Z5261,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6220,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z176,Z3719,Z7317,Z176⟩,⟨(R u93 Z1088 93),(R (R Z4626 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1823,(R Z5512 u102 102),Z1823,Z1823⟩,⟨(R u113 Z2614 113),Z6388,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4051,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u65 Z440 65)⟩,⟨(R u56 Z1210 56),Z4986,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5654 u102 102),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u113 Z2921 113),Z6588,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z4212,Z7529,Z554⟩,⟨(R Z1410 u92 92),(R Z5129 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2266 u60 60),Z5842,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6849 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,(R (R Z7157 u64 64) u108 108),(R u1 Z36 1)⟩,⟨(R u84 Z922 84),Z4496,(R Z7776 u108 108),(R u84 Z922 84)⟩,⟨Z1641,Z5297,Z1641,Z1641⟩,⟨(R u113 Z2511 113),Z6276,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3764,(R Z7361 u64 64),Z247⟩,⟨Z1131,Z4676,Z1131,Z1131⟩,⟨Z1840,Z5536,Z1840,Z1840⟩,⟨(R u113 Z2713 113),Z6444,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z481,(R Z4087 u102 102),(R (R Z7457 u16 16) u80 80),Z481⟩,⟨(R u93 Z1281 93),(R (R (R Z5021 u39 39) u102 102) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,(R (R Z5682 u39 39) u103 103),Z2158,Z2158⟩,⟨(R u124 Z2987 124),(R Z6648 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z574,Z4252,(R Z7585 u92 92),Z574⟩,⟨(R u29 Z1477 29),(R Z5159 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z6012,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3297 124),Z6895,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R (R Z7199 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z969 84),Z4534,Z7833,(R u84 Z969 84)⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3829,(R (R Z7409 u16 16) u80 80),(R (R Z299 u72 72) u102 102)⟩,⟨Z1148,Z4920,Z1148,Z1148⟩,⟨(R Z1870 u108 108),Z5576,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6488,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z504,Z4124,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z504⟩,⟨Z1323,Z5062,Z1323,Z1323⟩,⟨Z2189,(R (R Z5726 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u124 Z3028 124),(R (R Z6764 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4366,Z7661,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R Z5213 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z6106,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3337,(R (R Z6943 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R (R Z7297 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4587,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1765,Z5468,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3874,(R (R Z7425 u16 16) u80 80),(R u8 Z357 8)⟩,⟨Z1181,(R (R Z4958 u39 39) u103 103),Z1181,Z1181⟩,⟨Z2030,Z5611,Z2030,Z2030⟩,⟨(R u56 Z2843 56),Z6536,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z531,Z4166,Z7496,Z531⟩,⟨Z1362,Z5103,Z1362,Z1362⟩,⟨(R Z2238 u108 108),(R (R (R Z5789 u39 39) u102 102) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3089 124),(R (R Z6790 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z724,Z4422,(R Z7689 u92 92),Z724⟩,⟨(R u93 Z1531 93),Z5236,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6172,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3418,Z7049,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z7085,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4474,Z7744,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5268 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3729,Z7322,(R u84 Z183 84)⟩,⟨Z1102,(R (R Z4631 u39 39) u103 103),Z1102,Z1102⟩,⟨Z1827,Z5516,Z1827,Z1827⟩,⟨Z2626,Z6404,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z452 65),Z4062,(R (R Z7445 u16 16) u80 80),(R u65 Z452 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z4993 u102 102),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u109 Z2110 109),Z5658,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),(R Z6602 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,(R Z4220 u102 102),Z7534,Z558⟩,⟨Z1416,Z5138,Z1416,Z1416⟩,⟨(R u45 Z2299 45),Z5964,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3242,Z6857,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R Z7177 u92 92),(R u1 Z40 1)⟩,⟨Z927,Z4514,(R Z7798 u108 108),Z927⟩,⟨(R (R Z1655 u80 80) u92 92),Z5419,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2515 113),(R Z6292 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3771,(R (R Z7382 u64 64) u108 108),(R u8 Z259 8)⟩,⟨Z1135,Z4706,Z1135,Z1135⟩,⟨Z1850,Z5546,Z1850,Z1850⟩,⟨Z2731,Z6458,Z2731,Z2731⟩⟩,⟨⟨Z489,Z4094,(R (R (R Z7461 u16 16) u80 80) u108 108),Z489⟩,⟨(R u93 Z1293 93),(R Z5028 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z5697,Z2171,Z2171⟩,⟨Z3011,Z6664,Z3011,Z3011⟩⟩,⟨⟨Z581,Z4326,(R Z7590 u108 108),Z581⟩,⟨(R u93 Z1486 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6036,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z6927,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7213,Z88⟩,⟨Z980,Z4551,Z980,Z980⟩,⟨Z1734,Z5443,Z1734,Z1734⟩,⟨(R u113 Z2549 113),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3843,(R (R Z7413 u16 16) u80 80),(R u8 Z305 8)⟩,⟨Z1158,Z4925,Z1158,Z1158⟩,⟨Z1927,(R Z5589 u102 102),Z1927,Z1927⟩,⟨(R u56 Z2789 56),(R Z6504 u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z508,Z4142,(R (R (R Z7478 u16 16) u64 64) u80 80),Z508⟩,⟨Z1341,Z5066,Z1341,Z1341⟩,⟨Z2199,Z5733,Z2199,Z2199⟩,⟨(R u124 Z3032 124),(R Z6778 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4384,(R Z7666 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z5217,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z6114,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3355,Z6974,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R (R Z7301 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z4594 u102 102),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1799,(R Z5475 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z6350,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3878,(R (R Z7429 u16 16) u80 80),(R u8 Z365 8)⟩,⟨Z1193,Z4966,Z1193,Z1193⟩,⟨(R u56 Z2044 56),(R Z5618 u102 102),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2850 56),Z6546,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z537,Z4186,Z7507,Z537⟩,⟨Z1374,Z5108,Z1374,Z1374⟩,⟨Z2243,(R Z5796 u102 102),Z2243,Z2243⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6807 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z750,(R Z4434 u102 102),(R (R Z7698 u92 92) u108 108),Z750⟩,⟨Z1553,Z5242,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z6182,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3433,(R (R Z7068 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3455,(R (R Z7073 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z772 u80 80),Z4443,(R Z7707 u92 92),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6190 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z141,Z3675,(R (R (R Z7306 u16 16) u64 64) u80 80),Z141⟩,⟨(R u29 Z1057 29),(R Z4601 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1815,(R (R Z5483 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u49 Z2591 49),(R Z6360 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z376 8),Z3883,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u8 Z376 8)⟩,⟨Z1199,Z4973,Z1199,Z1199⟩,⟨(R u56 (R u8 Z2049 8) 56),(R (R Z5626 u39 39) u103 103),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R (R u56 Z2862 56) u64 64),Z6564,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z544,Z4202,(R Z7516 u92 92),Z544⟩,⟨Z1382,Z5116,Z1382,Z1382⟩,⟨Z2251,(R Z5810 u102 102),Z2251,Z2251⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6838 u64 64) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,Z7114,(R u65 Z28 65)⟩,⟨(R Z904 u20 20),(R (R Z4482 u39 39) u103 103),(R Z7749 u108 108),(R Z904 u20 20)⟩,⟨Z1606,(R Z5280 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2502 49),(R Z6250 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3741,Z7341,(R u1 Z207 1)⟩,⟨Z1116,Z4650,Z1116,Z1116⟩,⟨Z1832,Z5525,Z1832,Z1832⟩,⟨(R u124 Z2668 124),Z6416,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z466,Z4074,(R (R Z7450 u16 16) u80 80),Z466⟩,⟨(R u84 Z1238 84),(R Z5003 u102 102),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2136,(R (R (R Z5672 u39 39) u102 102) u103 103),Z2136,Z2136⟩,⟨(R u62 Z2953 62),Z6624,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z563,Z4227,(R (R Z7551 u64 64) u108 108),Z563⟩,⟨(R (R Z1439 u20 20) u60 60),Z5143,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2306 45),Z5980,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3254,(R Z6882 u64 64),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R (R Z7192 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z954,(R (R Z4523 u39 39) u103 103),(R Z7807 u64 64),Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5426,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R (R Z6302 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z272,Z3797,(R (R Z7402 u16 16) u80 80),Z272⟩,⟨Z1141,Z4908,Z1141,Z1141⟩,⟨Z1860,(R (R Z5559 u39 39) u103 103),Z1860,Z1860⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6468 u108 108),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z497,Z4103,(R (R Z7466 u16 16) u80 80),Z497⟩,⟨Z1311,Z5041,Z1311,Z1311⟩,⟨Z2182,Z5716,Z2182,Z2182⟩,⟨Z3019,Z6696,Z3019,Z3019⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4338 u39 39) u103 103),(R Z7634 u92 92),(R Z590 u16 16)⟩,⟨(R u93 Z1491 93),Z5177,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z6076 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,(R (R Z6936 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R Z7265 u108 108),(R u1 Z99 1)⟩,⟨(R u84 Z1021 84),(R (R Z4560 u39 39) u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1753,Z5453,Z1753,Z1753⟩,⟨(R u113 Z2554 113),(R (R Z6329 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3854,(R (R Z7418 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1169,Z4931,Z1169,Z1169⟩,⟨Z1943,(R Z5599 u102 102),Z1943,Z1943⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6522 u92 92),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z516,(R Z4155 u102 102),(R (R Z7483 u16 16) u80 80),Z516⟩,⟨(R Z1354 u92 92),Z5089,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2212,(R (R (R Z5753 u39 39) u102 102) u103 103),Z2212,Z2212⟩,⟨Z3043,(R (R Z6783 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R Z695 u16 16),Z4394,Z7678,(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5226 u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2383 45),Z6134,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3393,Z7011,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3462,(R (R Z7077 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z830,Z4450,(R (R Z7729 u64 64) u92 92),Z830⟩,⟨(R u29 Z1568 29),Z5258,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2475,(R Z6208 u108 108),Z2475,Z2475⟩⟩,⟨⟨(R u8 Z159 8),Z3710,Z7311,(R u8 Z159 8)⟩,⟨(R u93 Z1077 93),(R Z4620 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1820,Z5494,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R Z6376 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3919,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u1 Z408 1)⟩,⟨(R u8 Z1204 8),Z4980,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),Z5642,(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u49 Z2895 49),(R Z6576 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z548,Z4207,(R (R Z7521 u64 64) u92 92),Z548⟩,⟨(R Z1407 u92 92),Z5122,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2260,(R (R Z5827 u39 39) u103 103),Z2260,Z2260⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6842,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,Z7146,(R u65 Z32 65)⟩,⟨Z908,Z4490,(R Z7769 u108 108),Z908⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5287 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6264,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7348 u92 92),(R u65 Z232 65)⟩,⟨Z1121,Z4670,Z1121,Z1121⟩,⟨Z1836,(R Z5533 u102 102),Z1836,Z1836⟩,⟨(R u49 Z2688 49),Z6432,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z475,Z4083,(R (R (R Z7454 u16 16) u80 80) u108 108),Z475⟩,⟨(R u29 Z1260 29),Z5011,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2152,(R Z5679 u102 102),Z2152,Z2152⟩,⟨(R u124 Z2975 124),(R Z6636 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z568,Z4234,(R Z7567 u92 92),Z568⟩,⟨(R u29 Z1473 29),Z5156,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z5996,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,Z6891,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3582,(R (R Z7196 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z960 u20 20),Z4530,(R Z7816 u64 64),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5433,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3823,(R (R Z7406 u16 16) u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨Z1145,(R (R Z4913 u39 39) u103 103),Z1145,Z1145⟩,⟨Z1867,Z5567,Z1867,Z1867⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6480,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z501,Z4120,(R (R (R Z7470 u16 16) u80 80) u108 108),Z501⟩,⟨Z1318,Z5059,Z1318,Z1318⟩,⟨(R Z2186 u108 108),(R Z5720 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3023 u60 60),(R (R Z6716 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4347,(R (R Z7642 u64 64) u92 92),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1495 93),Z5208,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6096,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3331,(R (R Z6940 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R (R Z7294 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u84 Z1028 84),Z4568,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1761 u102 102),Z5458,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2558 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3866,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z352 u103 103)⟩,⟨Z1173,Z4954,Z1173,Z1173⟩,⟨Z1948,Z5603,Z1948,Z1948⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6530 u64 64) u92 92),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z524,(R (R Z4160 u39 39) u103 103),(R (R (R Z7488 u16 16) u64 64) u80 80),Z524⟩,⟨Z1358,Z5095,Z1358,Z1358⟩,⟨Z2235,(R (R Z5763 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u124 Z3079 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4404,(R Z7686 u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),Z5230,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6154,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3403,(R Z7030 u64 64),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4467,(R Z7741 u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),Z5262,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6224,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z177 84),Z3722,Z7318,(R u84 Z177 84)⟩,⟨Z1091,(R (R Z4627 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1824,(R (R Z5513 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6392,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4054,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u65 Z441 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4990,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2083,(R (R Z5655 u39 39) u103 103),Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z6592,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,Z4215,(R Z7530 u64 64),Z555⟩,⟨(R Z1411 u92 92),(R (R Z5130 u39 39) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2267 u60 60),Z5846,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6850,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R Z7166 u64 64),(R u1 Z37 1)⟩,⟨(R u84 Z923 84),Z4510,(R (R Z7781 u64 64) u108 108),(R u84 Z923 84)⟩,⟨Z1647,Z5298,Z1647,Z1647⟩,⟨(R u113 Z2512 113),Z6280,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3765,(R Z7363 u108 108),(R u8 Z249 8)⟩,⟨Z1132,Z4690,Z1132,Z1132⟩,⟨Z1845,Z5537,Z1845,Z1845⟩,⟨(R u113 Z2714 113),(R Z6452 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z483,(R (R Z4090 u39 39) u103 103),(R (R Z7458 u16 16) u80 80),Z483⟩,⟨(R u93 Z1286 93),(R Z5022 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,(R (R Z5686 u39 39) u103 103),Z2159,Z2159⟩,⟨(R u124 Z2988 124),(R (R Z6652 u64 64) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z575,Z4314,(R Z7586 u92 92),Z575⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5160 u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2319 109),Z6016,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3300,(R (R Z6902 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R (R Z7200 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z970 84),Z4535,(R Z7836 u64 64),(R u84 Z970 84)⟩,⟨Z1723,Z5437,Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3830,(R (R (R Z7410 u16 16) u64 64) u80 80),Z300⟩,⟨Z1149,Z4922,Z1149,Z1149⟩,⟨(R Z1894 u39 39),Z5580,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6496 u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z505,Z4130,(R (R Z7474 u16 16) u80 80),Z505⟩,⟨Z1327,Z5063,Z1327,Z1327⟩,⟨Z2193,(R (R Z5727 u39 39) u103 103),Z2193,Z2193⟩,⟨(R u124 Z3029 124),Z6766,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4370,Z7662,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6108,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3339,(R (R Z6944 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R (R Z7298 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4588,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1786 u39 39),Z5472,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2577 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3875,(R (R Z7426 u16 16) u80 80),(R u8 Z359 8)⟩,⟨Z1183,Z4960,Z1183,Z1183⟩,⟨Z2041,Z5612,Z2041,Z2041⟩,⟨(R u56 Z2844 56),Z6538,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z532,Z4167,Z7498,Z532⟩,⟨Z1368,Z5104,Z1368,Z1368⟩,⟨(R Z2239 u108 108),(R (R (R Z5790 u39 39) u102 102) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4426,(R (R Z7690 u92 92) u108 108),(R Z745 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5238 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3422,(R (R Z7053 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,Z7086,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4475,Z7745,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),Z5272,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2493 49),Z6238,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3733,Z7323,(R u84 Z187 84)⟩,⟨Z1107,(R (R Z4632 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨Z2628,(R Z6406 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z455,Z4063,(R (R (R Z7446 u16 16) u80 80) u108 108),Z455⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4996,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u109 Z2116 109),Z5662,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),(R Z6604 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z559,(R (R Z4222 u39 39) u103 103),(R Z7538 u64 64),Z559⟩,⟨Z1419,(R Z5139 u102 102),Z1419,Z1419⟩,⟨(R u45 Z2301 45),Z5968,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3243,(R Z6862 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,(R (R Z7188 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z929,Z4515,(R Z7799 u108 108),Z929⟩,⟨(R Z1656 u80 80),(R Z5422 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2516 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3773,(R (R Z7398 u16 16) u80 80),(R u8 Z261 8)⟩,⟨Z1136,Z4708,Z1136,Z1136⟩,⟨Z1851,(R (R (R Z5551 u39 39) u102 102) u103 103),Z1851,Z1851⟩,⟨Z2734,Z6460,Z2734,Z2734⟩⟩,⟨⟨Z491,Z4095,(R (R Z7462 u16 16) u80 80),Z491⟩,⟨Z1304,(R (R Z5029 u39 39) u103 103),Z1304,Z1304⟩,⟨Z2172,Z5701,Z2172,Z2172⟩,⟨Z3015,Z6668,Z3015,Z3015⟩⟩,⟨⟨Z585,Z4327,(R Z7596 u64 64),Z585⟩,⟨(R u93 Z1487 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,(R (R Z6932 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7216 u92 92),(R u1 Z89 1)⟩,⟨Z988,Z4552,Z988,Z988⟩,⟨Z1735,(R Z5445 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3847,(R (R Z7414 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z1160,Z4926,Z1160,Z1160⟩,⟨Z1934,(R (R Z5590 u39 39) u103 103),Z1934,Z1934⟩,⟨(R u56 Z2791 56),(R (R Z6508 u92 92) u108 108),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z509,Z4146,(R (R Z7479 u16 16) u80 80),Z509⟩,⟨Z1343,Z5067,Z1343,Z1343⟩,⟨Z2205,Z5737,Z2205,Z2205⟩,⟨(R u124 Z3033 124),(R (R Z6779 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4386 u102 102),(R (R Z7672 u64 64) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z5221,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z6116,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3357,(R Z6987 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R (R Z7302 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z4595 u102 102),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1800,(R Z5476 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z6352,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3879,(R (R Z7430 u16 16) u80 80),(R u8 Z366 8)⟩,⟨Z1195,Z4967,Z1195,Z1195⟩,⟨(R u8 Z2045 8),(R Z5619 u102 102),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u56 Z2852 56),Z6548,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z539,Z4188,(R Z7511 u64 64),Z539⟩,⟨Z1375,Z5109,Z1375,Z1375⟩,⟨Z2244,(R Z5797 u102 102),Z2244,Z2244⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z6809,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z767,(R Z4435 u102 102),(R Z7703 u92 92),Z767⟩,⟨(R u29 Z1554 29),Z5246,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6184,Z2435,Z2435⟩,⟨Z3434,(R (R Z7069 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R (R Z7074 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z773 u80 80),Z4446,(R Z7710 u92 92),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z5252,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6192 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u8 Z146 8),Z3677,Z7307,(R u8 Z146 8)⟩,⟨Z1065,(R Z4604 u102 102),Z1065,Z1065⟩,⟨(R Z1817 u103 103),(R (R Z5487 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6364,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3884,(R (R (R Z7435 u16 16) u80 80) u92 92),(R (R u8 Z377 8) u16 16)⟩,⟨Z1200,Z4974,Z1200,Z1200⟩,⟨(R u56 (R u8 Z2050 8) 56),(R (R Z5627 u39 39) u103 103),(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6568 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z545,Z4203,(R Z7517 u92 92),Z545⟩,⟨Z1383,(R Z5118 u102 102),Z1383,Z1383⟩,⟨Z2253,(R (R Z5818 u39 39) u103 103),Z2253,Z2253⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6839,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R Z7124 u92 92),(R u65 Z29 65)⟩,⟨(R Z905 u20 20),(R (R Z4483 u39 39) u103 103),(R Z7752 u108 108),(R Z905 u20 20)⟩,⟨(R Z1627 u16 16),(R Z5284 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),(R Z6252 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R Z7342 u64 64),(R u65 Z221 65)⟩,⟨Z1117,Z4651,Z1117,Z1117⟩,⟨Z1833,Z5526,Z1833,Z1833⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6420,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z469,Z4075,(R (R Z7451 u16 16) u80 80),Z469⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5004 u39 39) u103 103),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2146,(R Z5673 u102 102),Z2146,Z2146⟩,⟨(R u62 Z2964 62),(R Z6628 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z564,Z4230,Z7558,Z564⟩,⟨(R u29 Z1468 29),Z5147,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5984,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3258,Z6884,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R (R Z7193 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),(R (R Z4524 u39 39) u103 103),Z7808,(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6304 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3799,(R (R Z7403 u16 16) u80 80),Z281⟩,⟨Z1142,Z4909,Z1142,Z1142⟩,⟨Z1863,(R (R Z5560 u39 39) u103 103),Z1863,Z1863⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6472,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z498,Z4104,(R (R (R Z7467 u16 16) u64 64) u80 80),Z498⟩,⟨Z1315,Z5046,Z1315,Z1315⟩,⟨(R Z2183 u108 108),(R (R (R Z5717 u39 39) u102 102) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3020 u60 60),(R Z6697 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z593,Z4341,(R (R Z7636 u92 92) u108 108),Z593⟩,⟨(R u93 Z1492 93),Z5178,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨Z3326,(R (R Z6937 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z7271 u64 64),(R u1 Z100 1)⟩,⟨(R u84 Z1022 84),Z4562,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1754,(R Z5455 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3855,(R (R Z7419 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1170,Z4932,Z1170,Z1170⟩,⟨Z1945,(R (R Z5600 u39 39) u103 103),Z1945,Z1945⟩,⟨(R Z2835 u120 120),(R Z6524 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z518,(R Z4156 u102 102),(R (R Z7484 u16 16) u80 80),Z518⟩,⟨(R Z1355 u92 92),Z5091,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2215,(R Z5756 u102 102),Z2215,Z2215⟩,⟨Z3044,(R (R Z6784 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z714,Z4398,Z7679,Z714⟩,⟨(R u29 Z1508 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),(R Z6142 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3395,(R Z7015 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3463,(R (R Z7078 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4451,Z7733,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5259 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2482 u108 108),Z6212,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3716,(R Z7313 u108 108),(R Z165 u20 20)⟩,⟨(R u93 Z1082 93),(R (R Z4622 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5498,Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6384,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z429,Z3923,(R (R (R Z7439 u16 16) u80 80) u92 92),Z429⟩,⟨(R u56 Z1205 56),(R Z4982 u102 102),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),Z5646,(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u49 Z2913 49),Z6580,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z550,Z4210,(R Z7524 u108 108),Z550⟩,⟨(R Z1408 u92 92),Z5126,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2263 u60 60),(R (R Z5831 u39 39) u103 103),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6847 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R Z7151 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z920 84),Z4491,Z7770,(R u84 Z920 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5291 u39 39) u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6268 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z7351 u92 92),(R u65 Z233 65)⟩,⟨Z1122,Z4671,Z1122,Z1122⟩,⟨Z1837,(R (R Z5534 u39 39) u103 103),Z1837,Z1837⟩,⟨(R Z2705 u61 61),Z6436,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z476,Z4084,(R (R Z7455 u16 16) u80 80),Z476⟩,⟨(R u29 Z1267 29),(R (R Z5013 u39 39) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2156,(R (R Z5680 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u124 Z2976 124),(R Z6640 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z569,Z4250,Z7576,Z569⟩,⟨(R u29 Z1474 29),(R (R (R Z5157 u39 39) u102 102) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R Z6004 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,Z6892,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R (R Z7197 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z967 84),Z4531,(R (R Z7829 u64 64) u108 108),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5434 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3826,(R (R Z7407 u16 16) u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨Z1146,Z4915,Z1146,Z1146⟩,⟨(R Z1868 u108 108),Z5571,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6481,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z502,Z4122,(R (R (R Z7471 u16 16) u80 80) u108 108),Z502⟩,⟨Z1321,Z5060,Z1321,Z1321⟩,⟨Z2187,(R Z5724 u102 102),Z2187,Z2187⟩,⟨(R Z3024 u60 60),(R (R Z6733 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4350,(R Z7651 u64 64),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1496 93),Z5210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z6102,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3333,(R (R Z6941 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R (R Z7295 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z1031 84),Z4572,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1762,Z5459,Z1762,Z1762⟩,⟨Z2574,(R (R Z6341 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z354 8),Z3868,(R (R (R Z7423 u16 16) u80 80) u92 92),(R u8 Z354 8)⟩,⟨Z1177,Z4955,Z1177,Z1177⟩,⟨Z1949,Z5607,Z1949,Z1949⟩,⟨(R Z2839 u103 103),(R (R Z6532 u64 64) u92 92),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z525,Z4162,(R Z7490 u92 92),Z525⟩,⟨(R Z1359 u92 92),Z5096,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2236 u108 108),(R (R Z5767 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4418,(R Z7687 u64 64),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),Z5234,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z6156,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3413,(R Z7033 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7082,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4468,Z7742,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),Z5263,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6228,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z181 84),Z3724,(R Z7319 u64 64),(R u84 Z181 84)⟩,⟨Z1095,(R (R Z4628 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1825,Z5514,Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z6396,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4055,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u65 Z446 65)⟩,⟨(R u8 Z1215 8),Z4991,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 Z2084 45),Z5656,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),Z6596,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,(R Z4218 u102 102),(R Z7532 u108 108),Z556⟩,⟨Z1412,Z5133,Z1412,Z1412⟩,⟨(R Z2268 u60 60),Z5856,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6855 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,(R Z7169 u64 64),(R u1 Z38 1)⟩,⟨(R u84 Z924 84),Z4511,(R Z7795 u64 64),(R u84 Z924 84)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5302,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2513 113),Z6284,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3767,(R Z7369 u64 64),(R u8 Z250 8)⟩,⟨Z1133,Z4691,Z1133,Z1133⟩,⟨Z1847,Z5541,Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z6454,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z486,(R (R Z4091 u39 39) u103 103),(R (R Z7459 u16 16) u80 80),Z486⟩,⟨(R u93 Z1287 93),(R Z5023 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,Z5688,Z2161,Z2161⟩,⟨(R Z2997 u126 126),Z6656,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z579,Z4318,(R (R Z7587 u64 64) u92 92),Z579⟩,⟨(R u93 Z1484 93),(R Z5164 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6020,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3309 124),Z6912,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z971 84),Z4536,(R Z7839 u64 64),(R u84 Z971 84)⟩,⟨Z1729,Z5438,Z1729,Z1729⟩,⟨(R u49 Z2531 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3841,(R (R Z7411 u16 16) u80 80),(R u8 Z302 8)⟩,⟨Z1154,Z4923,Z1154,Z1154⟩,⟨(R u109 Z1917 109),Z5587,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z6500 u92 92),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z506,Z4134,(R (R Z7475 u16 16) u80 80),Z506⟩,⟨Z1328,(R Z5064 u102 102),Z1328,Z1328⟩,⟨Z2197,(R (R Z5731 u39 39) u103 103),Z2197,Z2197⟩,⟨(R u124 Z3030 124),Z6770,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4374,Z7663,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1500,Z5215,Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3351,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R (R Z7299 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u84 Z1038 84),(R (R (R Z4591 u39 39) u102 102) u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1788 u39 39),(R (R (R Z5473 u39 39) u102 102) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3876,(R (R (R Z7427 u16 16) u80 80) u108 108),(R u8 Z360 8)⟩,⟨Z1184,Z4961,Z1184,Z1184⟩,⟨(R u56 Z2042 56),Z5616,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2846 56),(R Z6542 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z535,Z4170,Z7499,Z535⟩,⟨Z1369,(R Z5106 u102 102),Z1369,Z1369⟩,⟨(R Z2240 u108 108),(R (R (R Z5791 u39 39) u102 102) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4430,(R (R Z7696 u64 64) u92 92),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3427,(R Z7057 u92 92),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7088 u108 108),(R u65 Z25 65)⟩,⟨Z883,Z4476,Z7746,Z883⟩,⟨(R u93 Z1593 93),(R (R (R Z5277 u39 39) u102 102) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),Z6240,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3735,(R Z7325 u108 108),(R Z189 u72 72)⟩,⟨Z1108,(R (R Z4646 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1829,Z5522,Z1829,Z1829⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6408 u92 92),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z459,Z4066,(R (R Z7447 u16 16) u80 80),Z459⟩,⟨(R u84 Z1228 84),Z4997,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2121 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z6612,Z2942,Z2942⟩⟩,⟨⟨Z560,(R (R Z4223 u39 39) u103 103),(R Z7546 u108 108),Z560⟩,⟨Z1425,(R (R Z5140 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u45 Z2302 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3244,(R Z6863 u108 108),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,(R (R Z7189 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z934,(R Z4518 u102 102),(R (R Z7802 u64 64) u108 108),Z934⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z5423 u39 39) u103 103),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2517 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3774,(R (R Z7399 u16 16) u80 80),(R u8 Z262 8)⟩,⟨Z1137,Z4904,Z1137,Z1137⟩,⟨Z1854,(R Z5553 u102 102),Z1854,Z1854⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6462,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z492,Z4098,(R (R Z7463 u16 16) u80 80),Z492⟩,⟨Z1307,(R (R Z5030 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2179,(R (R Z5709 u39 39) u103 103),Z2179,Z2179⟩,⟨Z3016,Z6676,Z3016,Z3016⟩⟩,⟨⟨(R Z586 u16 16),(R Z4334 u102 102),(R Z7605 u108 108),(R Z586 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,(R (R Z6933 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,Z7233,(R u1 Z90 1)⟩,⟨(R u84 Z1016 84),(R Z4555 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1736,(R (R Z5446 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z3848,(R (R Z7415 u16 16) u80 80),Z340⟩,⟨Z1161,(R Z4928 u102 102),Z1161,Z1161⟩,⟨Z1936,Z5592,Z1936,Z1936⟩,⟨(R u56 Z2796 56),(R Z6512 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z510,Z4151,(R (R Z7480 u16 16) u80 80),Z510⟩,⟨Z1350,Z5068,Z1350,Z1350⟩,⟨Z2209,Z5738,Z2209,Z2209⟩,⟨(R u124 Z3034 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4387 u102 102),Z7673,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5222,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2362 109),Z6120,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3359,(R Z6994 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R (R Z7303 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1042,(R Z4596 u102 102),Z1042,Z1042⟩,⟨(R Z1812 u103 103),(R Z5480 u102 102),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),Z6354,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3880,(R (R Z7431 u16 16) u80 80),(R u8 Z369 8)⟩,⟨Z1196,Z4968,Z1196,Z1196⟩,⟨(R u56 (R u8 Z2046 8) 56),(R Z5620 u102 102),(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R u56 Z2853 56),Z6552,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z541,Z4194,(R Z7512 u92 92),Z541⟩,⟨Z1378,Z5110,Z1378,Z1378⟩,⟨Z2246,(R Z5801 u102 102),Z2246,Z2246⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6817 u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z768,(R (R Z4438 u39 39) u103 103),(R (R Z7704 u64 64) u92 92),Z768⟩,⟨(R u29 Z1555 29),Z5247,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),Z6185,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3451,(R (R Z7070 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38279 ok38279)
