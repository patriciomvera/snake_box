import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s18380 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963377180726) (lf 57349) (lf 57349)) (node (lf 61026049777679) (lf 8781587005880947834894) (lf 61026049777679) (lf 61026049777679)) (lf 1761481) (lf 3490079)) (node (node (lf 900799099506311300) (lf 747682759690207244) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106115288719541) (lf 135255768875116) (lf 106115288719541) (lf 106115288719541)) (lf 1990887) (lf 3211639)) (node (node (lf 792713258540826760) (lf 15570526312) (lf 792713258540826760) (lf 792713258540826760)) (lf 869299194305118384) (lf 17114718443) (lf 86871619387416)) (node (node (lf 31337759301653) (lf 1130533264412213352) (lf 31337759301653) (lf 31337759301653)) (lf 1495254455284219972) (lf 2023609) (lf 100066161770526))) (node (node (node (lf 4630618117) (lf 7379517380278345973806) (lf 4630618117) (lf 4630618117)) (node (lf 11879702673) (lf 107762206408726) (lf 11879702673) (lf 11879702673)) (lf 1810635) (lf 3424565)) (node (node (lf 86321394720901) (lf 698139315632504846) (lf 86321394720901) (lf 86321394720901)) (node (lf 2056381) (lf 8560181070686570725444) (lf 2056381) (lf 2056381)) (lf 15906676933) (lf 3441023)) (node (node (lf 29139004465171) (lf 1044925283906158628) (lf 29139004465171) (lf 29139004465171)) (lf 12027736550504451858438) (lf 17248936113) (lf 100065759117336)) (node (node (lf 1302683) (lf 8559955857719852957704) (lf 1302683) (lf 1302683)) (lf 1071971074081079438) (lf 9445881521099734106334) (lf 7084360459103108497438))) (node (node (node (lf 1543577607) (lf 1130480481410842632) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025198314593337364) (lf 130853024677926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123160135106716) (lf 3293511)) (node (node (lf 96217938927759) (lf 747682760227078164) (lf 96217938927759) (lf 96217938927759)) (lf 499741) (lf 6912794663) (lf 7822122127965194256400)) (node (node (lf 117108525670533) (lf 936845489918836784) (lf 117108525670533) (lf 117108525670533)) (lf 44535120437257) (lf 16577896691) (lf 9371846792941266337816)) (node (node (lf 855771350710796430) (lf 7305793433487435923464) (lf 855771350710796430) (lf 855771350710796430)) (lf 5839167571) (lf 3219847) (lf 105564793733166))) (node (node (node (lf 11208417415) (lf 1130531058946473992) (lf 11208417415) (lf 11208417415)) (node (lf 65424633258007) (lf 108864805060676) (lf 65424633258007) (lf 65424633258007)) (lf 1826975) (lf 3162467)) (node (node (lf 26939175837705) (lf 936833944711200790) (lf 26939175837705) (lf 26939175837705)) (lf 12953575599) (lf 197919140249672) (lf 95667175669776)) (node (node (lf 100615985504407) (lf 1130537660042870852) (lf 100615985504407) (lf 100615985504407)) (lf 128107132035269) (lf 69826975031351) (lf 105563585773596)) (node (node (lf 10847144912193109417990) (lf 114358605185036) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 134704470204565) (lf 3326223) (lf 116561655005256)))) (node (node (node (node (lf 1204357) (lf 109964048269376) (lf 1204357) (lf 1204357)) (node (lf 105015240155279) (lf 101165002326036) (lf 105015240155279) (lf 105015240155279)) (lf 15101239449) (lf 3227941)) (node (node (lf 1138699) (lf 891797947766325260) (lf 1138699) (lf 1138699)) (node (lf 12416639129) (lf 135256305746036) (lf 12416639129) (lf 12416639129)) (lf 7852597349) (lf 3449251)) (node (node (lf 936845489248256136) (lf 15973179502) (lf 936845489248256136) (lf 936845489248256136)) (lf 1153027620231119024) (lf 1958119) (lf 7084261376612771282968)) (node (node (lf 84122774184073) (lf 140754334580840) (lf 84122774184073) (lf 84122774184073)) (lf 14966988999) (lf 2007225) (lf 139648580960286))) (node (node (node (lf 9463472261) (lf 9371810776238875213870) (lf 9463472261) (lf 9463472261)) (node (lf 11289920813158069854226) (lf 7674674279463350894614) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1827019) (lf 3359035)) (node (node (lf 85771370446980) (lf 738675560569667598) (lf 85771370446980) (lf 85771370446980)) (node (lf 2056383) (lf 1153049061244076102) (lf 2056383) (lf 2056383)) (lf 15369543845) (lf 83572547584016)) (node (node (lf 46731190509573) (lf 882796796832153638) (lf 46731190509573) (lf 46731190509573)) (lf 13490512007) (lf 17248919761) (lf 139648178307096)) (node (node (lf 1279038238836817932) (lf 8559964864919107715080) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1712209) (lf 9408965512754617893054) (lf 9371810767442782191646))) (node (node (node (lf 2617368583) (lf 1130485978969063432) (lf 2617368583) (lf 2617368583)) (node (lf 134702322458773) (lf 107763951239216) (lf 134702322458773) (lf 134702322458773)) (lf 6510338079) (lf 3195219)) (node (node (lf 11745222795) (lf 1130517865612050452) (lf 11745222795) (lf 11745222795)) (lf 1564735) (lf 15638257831) (lf 7379409277394614468624)) (node (node (lf 7822230218758660702340) (lf 882806692436803640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12101424440460528091144) (lf 2007157) (lf 7895918118056491204636)) (node (node (lf 8191210140077751713934) (lf 8560181037701221892104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 16309215443) (lf 3416479) (lf 139649654702126))) (node (node (node (lf 40133315338247) (lf 1130537656016338952) (lf 40133315338247) (lf 40133315338247)) (node (lf 7010591510958326464662) (lf 17181474884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 23623114846) (lf 3178857)) (node (node (lf 10035244958226898321416) (lf 11007123492) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12819292319) (lf 1908937) (lf 109960827043856)) (node (node (lf 118208171532435) (lf 1044943975603830854) (lf 118208171532435) (lf 118208171532435)) (lf 128106595131529) (lf 16577880247) (lf 139648446742556)) (node (node (lf 126456052433063) (lf 17181016076) (lf 126456052433063) (lf 126456052433063)) (lf 12618104422856248672278) (lf 3195157) (lf 139652339056726)))) (node (node (node (node (lf 80273610948740) (lf 116561655005256) (lf 80273610948740) (lf 80273610948740)) (node (lf 8781442908838841073806) (lf 135249863294996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 15101141145) (lf 3211559)) (node (node (lf 11476770955) (lf 1130531059214909452) (lf 11476770955) (lf 11476770955)) (node (lf 12953526425) (lf 8781587019075087368230) (lf 12953526425) (lf 12953526425)) (lf 7315693637) (lf 3391869)) (node (node (lf 5570224147) (lf 16846340214) (lf 5570224147) (lf 5570224147)) (lf 11953940565910847266820) (lf 1958063) (lf 95667712540696)) (node (node (lf 12416393367) (lf 140754334629998) (lf 12416393367) (lf 12416393367)) (lf 16040730767) (lf 1153056760913526968) (lf 105563719991326))) (node (node (node (lf 10000375941) (lf 9371810779537410097204) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 1153035863883120662) (lf 12282388627) (lf 12282388627)) (lf 2056403) (lf 3408193)) (node (node (lf 25840603766799) (lf 891797947900542990) (lf 25840603766799) (lf 25840603766799)) (lf 1400987) (lf 7986815079) (lf 7084234350616960499728)) (node (node (lf 99516071190675) (lf 1044926383417786406) (lf 99516071190675) (lf 99516071190675)) (lf 1646665) (lf 17248886961) (lf 7084360455804573614104)) (node (node (lf 846763051944411276) (lf 108860778528776) (lf 846763051944411276) (lf 846763051944411276)) (lf 53331750363153) (lf 17249067233) (lf 1490998))) (node (node (node (lf 4765048839) (lf 1130494775062216712) (lf 4765048839) (lf 4765048839)) (node (lf 9002839869819446395028) (lf 129754184122416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101321431) (lf 3391835)) (node (node (lf 6420178585566483398790) (lf 1071941933398343700) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8523358271) (lf 16577781927) (lf 98965710602256)) (node (node (lf 30238650343447) (lf 891820488761327684) (lf 30238650343447) (lf 30238650343447)) (lf 128106595147973) (lf 16443662517) (lf 100066027552796)) (node (node (lf 125906229436549) (lf 1153049057083326472) (lf 125906229436549) (lf 125906229436549)) (lf 64327135158293) (lf 3178761) (lf 116560312827956))) (node (node (node (lf 9740205143286557491204) (lf 698136016963354636) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651826838) (lf 17181491270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305041) (lf 3342697)) (node (node (lf 97316511015053) (lf 12349300792) (lf 97316511015053) (lf 97316511015053)) (lf 17114325151) (lf 1941613) (lf 7379508356586416799760)) (node (node (lf 6715326495144419672198) (lf 1044949473161969744) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1663051) (lf 16577781943) (lf 7895990175650529263644)) (node (node (lf 1400875) (lf 96766553096206) (lf 1400875) (lf 1400875)) (lf 118211661586583) (lf 3424537) (lf 116559910174766)))) (node (node (node (node (lf 2483101701) (lf 139652204838996) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622097) (lf 8560172037099036901396) (lf 35737416622097) (lf 35737416622097)) (lf 778323) (lf 3211569)) (node (node (lf 1946263563) (lf 1130537656284774412) (lf 1946263563) (lf 1946263563)) (node (lf 1564861) (lf 7674728341350577111096) (lf 1564861) (lf 1564861)) (lf 6778560549) (lf 3539325)) (node (node (lf 14161207443) (lf 828752501791981604) (lf 14161207443) (lf 14161207443)) (lf 1026937276696404100) (lf 16040960209) (lf 116558433779736)) (node (node (lf 828746454143238280) (lf 81372987424776) (lf 828746454143238280) (lf 828746454143238280)) (lf 16040648847) (lf 25502318652) (lf 139648580960286))) (node (node (node (lf 13221666949) (lf 7822320312737077985344) (lf 13221666949) (lf 13221666949)) (node (lf 31339638464533) (lf 135250937036836) (lf 31339638464533) (lf 31339638464533)) (lf 9224371956932425629850) (lf 3178821)) (node (node (lf 87420906365067) (lf 1130534357884059662) (lf 87420906365067) (lf 87420906365067)) (lf 4362575901) (lf 7449927751) (lf 6420169578360718196752)) (node (node (lf 86321931657349) (lf 1107976778201088038) (lf 86321931657349) (lf 86321931657349)) (lf 57729796874311) (lf 1153052362061512880) (lf 7379562404179991855128)) (node (node (lf 8117414155484147122316) (lf 17180983304) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 15101206673) (lf 17248821441) (lf 1753174))) (node (node (node (lf 13355786375) (lf 891797947497889800) (lf 13355786375) (lf 13355786375)) (node (lf 31339772796951) (lf 107764488110136) (lf 31339772796951) (lf 31339772796951)) (lf 1827031) (lf 3473761)) (node (node (lf 44531361898509) (lf 747682760361295894) (lf 44531361898509) (lf 44531361898509)) (lf 4228243487) (lf 197919140266084) (lf 116557896908816)) (node (node (lf 84023517546404981246148614) (lf 1130533261996294212) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 15638012103) (lf 2023543) (lf 117658213859356)) (node (node (lf 1368103) (lf 82472767504396) (lf 1368103) (lf 1368103)) (lf 14295916741) (lf 3326217) (lf 109964048269376))) (node (node (node (lf 110510650499207) (lf 1130485979237498892) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339772813337) (lf 17181573200) (lf 31339772813337) (lf 31339772813337)) (lf 843877) (lf 3285391)) (node (node (lf 97316510998665) (lf 13288824902) (lf 97316510998665) (lf 97316510998665)) (lf 1441187619047702584) (lf 1957999) (lf 7822320286348798918672)) (node (node (lf 7896026205551489900678) (lf 1098992668690514000) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 7315529797) (lf 2023669) (lf 9371810766343270563868)) (node (node (lf 26941189349391) (lf 17181032462) (lf 26941189349391) (lf 26941189349391)) (lf 1761493) (lf 3490077) (lf 105565196386356))))) (node (node (node (node (node (lf 1161938600137375748) (lf 116560447045686) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 105015240155303) (lf 82473304375316) (lf 105015240155303) (lf 105015240155303)) (lf 1761433) (lf 3522847)) (node (node (lf 900803497552822404) (lf 792718755963994124) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101717107974297) (lf 17181802604) (lf 101717107974297) (lf 101717107974297)) (lf 1990891) (lf 3228023)) (node (node (lf 936828446616682632) (lf 16846225512) (lf 936828446616682632) (lf 936828446616682632)) (lf 9445602264933595545776) (lf 1958123) (lf 86871619387416)) (node (node (lf 31337759301641) (lf 1071984265065775208) (lf 31337759301641) (lf 31337759301641)) (lf 1495239061718728716) (lf 17248985321) (lf 105563719991326))) (node (node (node (lf 2483200005) (lf 7896026214343152943150) (lf 2483200005) (lf 2483200005)) (node (lf 12953460881) (lf 114359276273686) (lf 12953460881) (lf 12953460881)) (lf 2056413) (lf 3359031)) (node (node (lf 702640716170477700) (lf 698140415144149006) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1564851) (lf 8560226106682844512324) (lf 1564851) (lf 1564851)) (lf 15906676901) (lf 3506559)) (node (node (lf 29139004497941) (lf 1071946881670430756) (lf 29139004497941) (lf 29139004497941)) (lf 1468229559387742214) (lf 16040730801) (lf 105563317338136)) (node (node (lf 1269907) (lf 82472499068936) (lf 1269907) (lf 1269907)) (lf 1071978771065159822) (lf 9445881521099734106302) (lf 7084369466302363254814))) (node (node (node (lf 2617319431) (lf 698136016694919176) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 135251071254566) (lf 99517816152213) (lf 99517816152213)) (lf 1826911) (lf 3342663)) (node (node (lf 10671497359) (lf 882790749048438804) (lf 10671497359) (lf 10671497359)) (lf 12953559221) (lf 16040927463) (lf 9371648630159615164432)) (node (node (lf 117110136348821) (lf 1044931880975925296) (lf 117110136348821) (lf 117110136348821)) (lf 57729259970569) (lf 16443662547) (lf 86871887822876)) (node (node (lf 999886538786652302) (lf 7674728314962298044424) (lf 999886538786652302) (lf 999886538786652302)) (lf 12470512451469814947858) (lf 3227907) (lf 109962840309806))) (node (node (node (lf 13355901063) (lf 1130533257969762312) (lf 13355901063) (lf 13355901063)) (node (lf 65424633159703) (lf 114362363281476) (lf 65424633159703) (lf 65424633159703)) (lf 17114587295) (lf 3195235)) (node (node (lf 44531361882121) (lf 1130517865746268182) (lf 44531361882121) (lf 44531361882121)) (lf 12953575583) (lf 1908967) (lf 98965710602256)) (node (node (lf 118208171548823) (lf 1130538759554515012) (lf 118208171548823) (lf 118208171548823)) (lf 114912455598217) (lf 13798700558169410289718) (lf 109961632350236)) (node (node (lf 100617059360903) (lf 127552744914956) (lf 100617059360903) (lf 100617059360903)) (lf 9003002017000365523092) (lf 3440913) (lf 123158724870216)))) (node (node (node (node (lf 1138823) (lf 116561118134336) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 107762072190996) (lf 131403384938639) (lf 131403384938639)) (lf 1745097) (lf 3260709)) (node (node (lf 1006739467) (lf 936833944040112140) (lf 1006739467) (lf 1006739467)) (node (lf 106115288703129) (lf 17181884534) (lf 106115288703129) (lf 106115288703129)) (lf 7047258181) (lf 3187075)) (node (node (lf 936845489248239752) (lf 16846274670) (lf 936845489248239752) (lf 936845489248239752)) (lf 1153027620096901296) (lf 16040911023) (lf 7379409281792660979736)) (node (node (lf 101715094462613) (lf 1130537662727225452) (lf 101715094462613) (lf 101715094462613)) (lf 16040730823) (lf 2105577) (lf 95668115193886))) (node (node (node (lf 10000343173) (lf 7822320302841473335342) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 7674728322658879438870) (lf 12282405043) (lf 12282405043)) (lf 2056415) (lf 3522875)) (node (node (lf 85771571798148) (lf 747682759824424974) (lf 85771571798148) (lf 85771571798148)) (node (lf 1466539) (lf 1153049061915164752) (lf 1466539) (lf 1466539)) (lf 9003074085041038983332) (lf 83572547584016)) (node (node (lf 46732801187861) (lf 891803996086911014) (lf 46732801187861) (lf 46732801187861)) (lf 15503909063) (lf 17248919729) (lf 7084333434206809341976)) (node (node (lf 1279055281468424212) (lf 96766150443016) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 6510223433) (lf 2105599) (lf 9371909846634584522782))) (node (node (node (lf 4764852231) (lf 10402988040) (lf 4764852231) (lf 4764852231)) (node (lf 6936804533563976614036) (lf 108863462883376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8523604055) (lf 3424597)) (node (node (lf 10671480967) (lf 1044920335634071572) (lf 10671480967) (lf 10671480967)) (lf 4362592311) (lf 16040911047) (lf 9371657637358869921808)) (node (node (lf 7822230220957885309060) (lf 891813891691561016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12101532530700077006856) (lf 7852679253) (lf 9371657643955939688476)) (node (node (lf 1351717) (lf 1153030365385375752) (lf 1351717) (lf 1351717)) (lf 14430134419) (lf 3449251) (lf 100067638165556))) (node (node (node (lf 40133852274697) (lf 1130538755527983112) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651925158) (lf 114362497499206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 193520556818512) (lf 3211625)) (node (node (lf 10035389090457605750796) (lf 16845668388) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 17114325175) (lf 7449976939) (lf 116557896908816)) (node (node (lf 100615985488007) (lf 1071965573368102982) (lf 100615985488007) (lf 100615985488007)) (lf 14027399305) (lf 17114783975) (lf 6715398554930970476572)) (node (node (lf 126455515504774) (lf 7674584201973245181964) (lf 126455515504774) (lf 126455515504774)) (lf 14430134423) (lf 3277077) (lf 98967723868206)))) (node (node (node (node (lf 1089541) (lf 117661166649416) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651726) (lf 7674674278363839266836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1843353) (lf 3309863)) (node (node (lf 13624254603) (lf 1130533258238197772) (lf 13624254603) (lf 13624254603)) (node (lf 864792845495992472) (lf 1153035864956862502) (lf 864792845495992472) (lf 864792845495992472)) (lf 7315693605) (lf 3416479)) (node (node (lf 10134659219) (lf 2097307) (lf 10134659219) (lf 10134659219)) (lf 125358554284229) (lf 17114718383) (lf 98966247473176)) (node (node (lf 10268876937) (lf 76974940848136) (lf 10268876937) (lf 10268876937)) (lf 13624729743) (lf 2089211) (lf 109961766567966))) (node (node (node (lf 11074117765) (lf 7896071254737473241142) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 1153049058022850582) (lf 16308953267) (lf 16308953267)) (lf 1728667) (lf 3506497)) (node (node (lf 25840603750411) (lf 936833944174329870) (lf 25840603750411) (lf 25840603750411)) (lf 2056363) (lf 7047274567) (lf 7822104113566684741648)) (node (node (lf 99516339626131) (lf 1071947981182058534) (lf 99516339626131) (lf 99516339626131)) (lf 44535120453701) (lf 15638077617) (lf 9371756720948718764056)) (node (node (lf 990878240020267148) (lf 114358336749576) (lf 990878240020267148) (lf 990878240020267148)) (lf 1712329) (lf 17249067201) (lf 1572928))) (node (node (node (lf 9597689991) (lf 1130500272620437512) (lf 9597689991) (lf 9597689991)) (node (lf 9002857884217955877012) (lf 130853695766576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1843423) (lf 3318163)) (node (node (lf 1187857) (lf 10403102742) (lf 1187857) (lf 1187857)) (lf 4228309039) (lf 15503777959) (lf 100065222246416)) (node (node (lf 47830836387863) (lf 936856485035114564) (lf 47830836387863) (lf 47830836387863)) (lf 110514274869385) (lf 16443547861) (lf 105563585773596)) (node (node (lf 12080947332) (lf 78074720927756) (lf 12080947332) (lf 12080947332)) (lf 64327135043605) (lf 3211529) (lf 123157382692916))) (node (node (node (lf 9740205143287027277830) (lf 698139315498287116) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 9076653868811560468630) (lf 127557308317776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17248821469) (lf 3162479)) (node (node (lf 114908697059469) (lf 16845832248) (lf 114908697059469) (lf 114908697059469)) (lf 1581121) (lf 893035) (lf 7822230214356251344912)) (node (node (lf 7895918115861830975622) (lf 1130531063778312272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1925323) (lf 16577650871) (lf 9371729701549977747484)) (node (node (lf 11745452171) (lf 114358739402766) (lf 11745452171) (lf 11745452171)) (lf 135804116066455) (lf 3375389) (lf 117659421818926)))) (node (node (node (node (lf 4630585349) (lf 139652339056726) (lf 4630585349) (lf 4630585349)) (node (lf 167129056133136) (lf 7674737328758622568468) (lf 167129056133136) (lf 167129056133136)) (lf 1558297153620230170) (lf 3244337)) (node (node (lf 1946296333) (lf 1107970729880502284) (lf 1946296333) (lf 1946296333)) (node (lf 1548467) (lf 8560172056890246201400) (lf 1548467) (lf 1548467)) (lf 15638241477) (lf 3359103)) (node (node (lf 7748434236364146507923) (lf 882795697320525860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 125358554259588) (lf 17248936169) (lf 139648178307096)) (node (node (lf 237595) (lf 7231790284410349322248) (lf 237595) (lf 237595)) (lf 16040845455) (lf 25502253116) (lf 7379481342685233922078))) (node (node (node (lf 13221798021) (lf 9371900858127027437632) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864357) (lf 17181212708) (lf 64325255864357) (lf 64325255864357)) (lf 15101305045) (lf 3195205)) (node (node (lf 9731956875) (lf 140754333843470) (lf 9731956875) (lf 9731956875)) (lf 532541) (lf 7449927719) (lf 6641530507245635469328)) (node (node (lf 99516339658901) (lf 140754334040102) (lf 99516339658901) (lf 99516339658901)) (lf 44535120453641) (lf 7986913395) (lf 7822284261949826400280)) (node (node (lf 10551960965571011592206) (lf 7231952413996934955016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1712273) (lf 3162371) (lf 1835104))) (node (node (node (lf 10134610055) (lf 936833943771676680) (lf 10134610055) (lf 10134610055)) (node (lf 31339772698647) (lf 114361557975096) (lf 31339772698647) (lf 31339772698647)) (lf 17114587351) (lf 3490145)) (node (node (lf 26939175854089) (lf 1130504671606538262) (lf 26939175854089) (lf 26939175854089)) (lf 8523341871) (lf 1621353597059760200) (lf 117657408552976)) (node (node (lf 87421443301523) (lf 1071964473856475204) (lf 87421443301523) (lf 87421443301523)) (lf 13490512009) (lf 69826975260759) (lf 95667980976156)) (node (node (lf 1324087980348203014) (lf 90169349013516) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 14832804037) (lf 3195149) (lf 117660629778496))) (node (node (node (lf 84122371432581) (lf 10403020812) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737953558553) (lf 130857453863016) (lf 35737953558553) (lf 35737953558553)) (lf 1594336947366314084) (lf 3309935)) (node (node (lf 114908697043081) (lf 16845946950) (lf 114908697043081) (lf 114908697043081)) (lf 1441187619047702576) (lf 69826438324271) (lf 9371846788543219826704)) (node (node (lf 7896026205551422750854) (lf 1130537660848177232) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 5436383245) (lf 16577896633) (lf 9371909845535072895004)) (node (node (lf 26941189316623) (lf 7674593210272011567118) (lf 26941189316623) (lf 26941189316623)) (lf 14430150809) (lf 3359007) (lf 116560312827956))))) (node (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (node (lf 97318524477583) (lf 7674521155976508391444) (lf 97318524477583) (lf 97318524477583)) (lf 15101239497) (lf 3178789)) (node (node (lf 900803498022609030) (lf 828747552983023628) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12416639157) (lf 135255903092846) (lf 12416639157) (lf 12416639157)) (lf 133056612319460) (lf 3252619)) (node (node (lf 7674638247921714299016) (lf 15838961772) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1153027620231151800) (lf 16040943791) (lf 6420178589958019465240)) (node (node (lf 31337759285257) (lf 1130534363923857512) (lf 31337759285257) (lf 31337759285257)) (lf 14027415751) (lf 2105589) (lf 109961766567966))) (node (node (node (lf 4630683653) (lf 9371765740242601426990) (lf 4630683653) (lf 4630683653)) (node (lf 105564995960976) (lf 135249997512726) (lf 105564995960976) (lf 105564995960976)) (lf 1810587) (lf 3178809)) (node (node (lf 79174300680324) (lf 1130485979371716622) (lf 79174300680324) (lf 79174300680324)) (node (lf 1564843) (lf 8560226107782356140102) (lf 1564843) (lf 1564843)) (lf 16443547845) (lf 3539327)) (node (node (lf 46731190542357) (lf 140748495478820) (lf 46731190542357) (lf 46731190542357)) (lf 14430052551) (lf 17248919785) (lf 109961363914776)) (node (node (lf 1269899) (lf 7231799291609604079624) (lf 1269899) (lf 1269899)) (lf 1071978771065127054) (lf 9445881521099733975230) (lf 7379562407478526738462))) (node (node (node (lf 4764803079) (lf 1130481580922486792) (lf 4764803079) (lf 4764803079)) (node (lf 101716973625493) (lf 17181229094) (lf 101716973625493) (lf 101716973625493)) (lf 6510338135) (lf 3457353)) (node (node (lf 11745239183) (lf 891797948303196180) (lf 11745239183) (lf 11745239183)) (lf 12953559197) (lf 16577798375) (lf 86871082516496)) (node (node (lf 7822122132367603810436) (lf 1071953478740197424) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 57729796874249) (lf 16577880275) (lf 86871887822876)) (node (node (lf 999903581552459926) (lf 8560172030501967134728) (lf 999903581552459926) (lf 999903581552459926)) (lf 14430150867) (lf 3260675) (lf 117659421818926))) (node (node (node (lf 13356032135) (lf 1071941932593037320) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 127556503011396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843297) (lf 3309923)) (node (node (lf 44533509398541) (lf 1071941933532561430) (lf 44533509398541) (lf 44533509398541)) (lf 17114341567) (lf 15638257865) (lf 100065222246416)) (node (node (lf 118209782161559) (lf 140754334285892) (lf 118209782161559) (lf 118209782161559)) (lf 15638012101) (lf 17114783987) (lf 116558702215196)) (node (node (lf 127005875364007) (lf 129751768203276) (lf 127005875364007) (lf 127005875364007)) (lf 1761367) (lf 3457297) (lf 139651399532616)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (node (lf 7010555477762724118670) (lf 114359142055956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1745049) (lf 3309861)) (node (node (lf 5033287691) (lf 1130517865075179532) (lf 5033287691) (lf 5033287691)) (node (lf 12953526453) (lf 7674638259462424887334) (lf 12953526453) (lf 12953526453)) (lf 7047258149) (lf 3219847)) (node (node (lf 1543675923) (lf 16846323828) (lf 1543675923) (lf 1543675923)) (lf 1613893) (lf 2089199) (lf 9371657641756916432920)) (node (node (lf 10268893333) (lf 140754334613612) (lf 10268893333) (lf 10268893333)) (lf 14027382927) (lf 2105529) (lf 98966650126366))) (node (node (node (lf 11074084997) (lf 7379517383576880857140) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 8560172038198548529174) (lf 12148170899) (lf 12148170899)) (lf 1826971) (lf 3350935)) (node (node (lf 1171471) (lf 792718756098211854) (lf 1171471) (lf 1171471)) (lf 1466523) (lf 1892455) (lf 6641512492847125954576)) (node (node (lf 83417800140907063963435012) (lf 936839992360697894) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 14430036103) (lf 15906513073) (lf 7379481339386699038744)) (node (node (lf 1279055281468424204) (lf 101164197019656) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 5436416017) (lf 17249067233) (lf 1425454))) (node (node (node (lf 2617434119) (lf 16845438984) (lf 2617434119) (lf 2617434119)) (node (lf 9002857885867424759972) (lf 114361021104176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6376054815) (lf 3424599)) (node (node (lf 11745222791) (lf 1130531059751780372) (lf 11745222791) (lf 11745222791)) (lf 4362592303) (lf 16040911015) (lf 1179664)) (node (node (lf 1237015) (lf 936849887965347896) (lf 1237015) (lf 1237015)) (lf 114912455614661) (lf 7852433461) (lf 1277980)) (node (node (lf 160535408844804) (lf 8560226073697495678984) (lf 160535408844804) (lf 160535408844804)) (lf 1089988771796639890) (lf 3514795) (lf 105565196386356))) (node (node (node (lf 9739988966106397196292) (lf 140747891343368) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9076653869361651925142) (lf 127556637229126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 23623114832) (lf 3260777)) (node (node (lf 10035389090457605750792) (lf 11141341222) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12819226783) (lf 16040960235) (lf 139647641436176)) (node (node (lf 118208171532423) (lf 1098987171132375110) (lf 118208171532423) (lf 118208171532423)) (lf 15638012041) (lf 17114783959) (lf 7084333436405832597532)) (node (node (lf 126456052375686) (lf 82472901722126) (lf 126456052375686) (lf 126456052375686)) (lf 16577650887) (lf 3162391) (lf 100067235512366)))) (node (node (node (node (lf 872488965) (lf 139651399532616) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715618958) (lf 7305793440084505690132) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1646745) (lf 3326247)) (node (node (lf 7453250302387237781643) (lf 1071941932861472780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516157) (lf 8781587024572645507120) (lf 516157) (lf 516157)) (lf 7852564549) (lf 3441021)) (node (node (lf 14161191059) (lf 2097403) (lf 14161191059) (lf 14161191059)) (lf 116561655931012) (lf 16040960233) (lf 100065759117336)) (node (node (lf 12416393365) (lf 7674476113383164837896) (lf 12416393365) (lf 12416393365)) (lf 16040681615) (lf 2056435) (lf 116558836432926))) (node (node (node (lf 13221601413) (lf 9371810780636921724982) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 96768029491236) (lf 1482805) (lf 1482805)) (lf 2056395) (lf 3522881)) (node (node (lf 25840603750407) (lf 1044920335231418382) (lf 25840603750407) (lf 25840603750407)) (lf 9224227824150015983770) (lf 7047274535) (lf 85771570872336)) (node (node (lf 117108525670547) (lf 1098969578946330662) (lf 117108525670547) (lf 117108525670547)) (lf 57729259987013) (lf 17248690353) (lf 7084369463003828371480)) (node (node (lf 990895282651873428) (lf 127552476479496) (lf 990895282651873428) (lf 990895282651873428)) (lf 14027399313) (lf 2105569) (lf 1638472))) (node (node (node (lf 10134560903) (lf 1130504670667014152) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424645268) (lf 135251742343216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 17114603743) (lf 3375457)) (node (node (lf 9346855575561) (lf 16845553686) (lf 9346855575561) (lf 9346855575561)) (lf 4228309023) (lf 9076870068535266164902) (lf 105562780467216)) (node (node (lf 47832447000599) (lf 1044942876092203076) (lf 47832447000599) (lf 47832447000599)) (lf 14027399367) (lf 16443547829) (lf 109961632350236)) (node (node (lf 15302172804) (lf 7674485122781442850828) (lf 15302172804) (lf 15302172804)) (lf 1531270608053633044) (lf 3227913) (lf 105565330604086))) (node (node (node (lf 9740205143287027277828) (lf 1130484879725854732) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1515577) (lf 129756331606096) (lf 1515577) (lf 1515577)) (lf 17248821457) (lf 3244399)) (node (node (lf 97316511015049) (lf 13154607172) (lf 97316511015049) (lf 97316511015049)) (lf 11806208975238779568176) (lf 893029) (lf 7822239221555506102288)) (node (node (lf 7896026205551489900690) (lf 1130533262801600592) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1663115) (lf 140204310192311) (lf 7084369465202851627036)) (node (node (lf 15772016811) (lf 130851414065166) (lf 15772016811) (lf 15772016811)) (lf 9076798001593970114710) (lf 3391773) (lf 139649654702126)))) (node (node (node (node (lf 1409392645) (lf 7084360467899201519662) (lf 1409392645) (lf 1409392645)) (node (lf 106114751783057) (lf 8560226080294565445652) (lf 106114751783057) (lf 106114751783057)) (lf 1827037) (lf 3309873)) (node (node (lf 9887580933094851559428) (lf 140747891376140) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1548459) (lf 8560226100085774745656) (lf 1548459) (lf 1548459)) (lf 15638241445) (lf 3383707)) (node (node (lf 1220629) (lf 891802896575283236) (lf 1220629) (lf 1220629)) (lf 1630279) (lf 16040927441) (lf 95667712540696)) (node (node (lf 253979) (lf 7305577260705321746440) (lf 253979) (lf 253979)) (lf 1071978771065159878) (lf 1720444884563509310) (lf 7895990176750040891422))) (node (node (node (lf 1105927) (lf 9371909865326282195008) (lf 1105927) (lf 1105927)) (node (lf 64325255864341) (lf 96768163708966) (lf 64325255864341) (lf 64325255864341)) (lf 15101304989) (lf 3162439)) (node (node (lf 87420906365063) (lf 698140415546802196) (lf 87420906365063) (lf 87420906365063)) (lf 4094074909) (lf 7986798663) (lf 6715317483540607893520)) (node (node (lf 117110136316053) (lf 882802294390292528) (lf 117110136316053) (lf 117110136316053)) (lf 57729259986953) (lf 7852679219) (lf 7896071238244798824472)) (node (node (lf 10551960982613777399830) (lf 7674674271766769500168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14027399313) (lf 3187075) (lf 2080894))) (node (node (node (lf 11208351879) (lf 1130517864806744072) (lf 11208351879) (lf 11208351879)) (node (lf 65424767508519) (lf 127555697705016) (lf 65424767508519) (lf 65424767508519)) (lf 14967038111) (lf 3514795)) (node (node (lf 44531361898505) (lf 882790749182656534) (lf 44531361898505) (lf 44531361898505)) (lf 8523341855) (lf 1621353597059760200) (lf 123154966773776)) (node (node (lf 118207768879251) (lf 1130534361507938372) (lf 118207768879251) (lf 118207768879251)) (lf 128106595147913) (lf 69826975260727) (lf 98966515908636)) (node (node (lf 1324114368627269638) (lf 91268860657676) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 16443416773) (lf 3244301) (lf 123158187999296))) (node (node (node (lf 684626317392527492) (lf 16845471756) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 35737953542169) (lf 135255500439656) (lf 35737953542169) (lf 35737953542169)) (lf 1892581) (lf 3342703)) (node (node (lf 114910844559501) (lf 13959913552) (lf 114910844559501) (lf 114910844559501)) (lf 1441187619047669808) (lf 69826438291503) (lf 85772107743256)) (node (node (lf 1253401) (lf 1107999867945271376) (lf 1253401) (lf 1253401)) (lf 7315529741) (lf 2105591) (lf 1294366)) (node (node (lf 61026184060967) (lf 1153012773601722382) (lf 61026184060967) (lf 61026184060967)) (lf 15101255881) (lf 3408159) (lf 139650057355316))))) (node (node (node (node (node (lf 1138821) (lf 139650191573046) (lf 1138821) (lf 1138821)) (node (lf 131403519221927) (lf 96766955749396) (lf 131403519221927) (lf 131403519221927)) (lf 1843413) (lf 3195173)) (node (node (lf 900803498022609028) (lf 882790748511567884) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12953526455) (lf 17181818990) (lf 12953526455) (lf 12953526455)) (lf 7315726437) (lf 3277175)) (node (node (lf 936845489248256140) (lf 16846258284) (lf 936845489248256140) (lf 936845489248256140)) (lf 1153027620231151792) (lf 17114718439) (lf 6715326495137909162008)) (node (node (lf 1261038683667218440) (lf 1130537662458789992) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 14027415695) (lf 2007273) (lf 116558836432926))) (node (node (node (lf 4630814725) (lf 7896071250339426730030) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 17181098006) (lf 3691421747) (lf 3691421747)) (lf 1827027) (lf 3211577)) (node (node (lf 85771571798154) (lf 10403037198) (lf 85771571798154) (lf 85771571798154)) (node (lf 1564827) (lf 1153035867104346182) (lf 1564827) (lf 1564827)) (lf 16443547813) (lf 5756068777307456864272)) (node (node (lf 46732801155093) (lf 792724804284579878) (lf 46732801155093) (lf 46732801155093)) (lf 15503794375) (lf 15906709713) (lf 117657945423896)) (node (node (lf 1286173) (lf 7674521149379438624776) (lf 1286173) (lf 1286173)) (lf 1071978770662473870) (lf 9445881521099197104318) (lf 7896071241543333707806))) (node (node (node (lf 1543626759) (lf 1130484879457419272) (lf 1543626759) (lf 1543626759)) (node (lf 103915996881045) (lf 101166881374256) (lf 103915996881045) (lf 103915996881045)) (lf 8523620447) (lf 3391821)) (node (node (lf 10671480971) (lf 936833944576983060) (lf 10671480971) (lf 10671480971)) (lf 12685058205) (lf 15638257863) (lf 86871082516496)) (node (node (lf 7822230220957885309074) (lf 140754334122032) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12101532530700077023300) (lf 9224480056519836713138) (lf 7084261378811794538524)) (node (node (lf 999903581552459918) (lf 7674737322161552801800) (lf 999903581552459918) (lf 999903581552459918)) (lf 16309199059) (lf 3293443) (lf 123156980039726))) (node (node (node (lf 1122313) (lf 1130534357481406472) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 135253084520516) (lf 101717107859607) (lf 101717107859607)) (lf 193520556818512) (lf 3342691)) (node (node (lf 44533509398537) (lf 140754333909014) (lf 44533509398537) (lf 44533509398537)) (lf 12819292335) (lf 1908965) (lf 105562780467216)) (node (node (lf 100615985488019) (lf 936857584546742342) (lf 100615985488019) (lf 100615985488019)) (lf 13490495625) (lf 16577880279) (lf 117658213859356)) (node (node (lf 100067236438150) (lf 135249326424076) (lf 100067236438150) (lf 100067236438150)) (lf 65426780905495) (lf 3522833) (lf 117661971955796)))) (node (node (node (node (lf 1204363) (lf 139650862661696) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651750) (lf 127553281785876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1843401) (lf 3162407)) (node (node (lf 9597722763) (lf 1044920335097200652) (lf 9597722763) (lf 9597722763)) (node (lf 12416622745) (lf 1153018272770555942) (lf 12416622745) (lf 12416622745)) (lf 7852630117) (lf 3375485)) (node (node (lf 3422740499) (lf 16510050422) (lf 3422740499) (lf 3422740499)) (lf 5704851525) (lf 17114718383) (lf 1245208)) (node (node (lf 10268893321) (lf 1099009161364930670) (lf 10268893321) (lf 10268893321)) (lf 14966988943) (lf 1908921) (lf 100066161770526))) (node (node (node (lf 13221568645) (lf 7379562419573154644020) (lf 13221568645) (lf 13221568645)) (node (lf 16308936883) (lf 8560226081394077073430) (lf 16308936883) (lf 16308936883)) (lf 1728715) (lf 3375425)) (node (node (lf 25839664226311) (lf 882790748645785614) (lf 25839664226311) (lf 25839664226311)) (lf 2056371) (lf 7449944167) (lf 6715299469142098378768)) (node (node (lf 83418980840614172431630340) (lf 1130517866820010022) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1035945575462789254) (lf 17248886993) (lf 9371729699350954491928)) (node (node (lf 103914386137229) (lf 107761266884616) (lf 103914386137229) (lf 103914386137229)) (lf 6510223377) (lf 17249067201) (lf 1474612))) (node (node (node (lf 4764917767) (lf 738675560167014408) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424759956) (lf 127555160834096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8523603999) (lf 3490135)) (node (node (lf 11745353871) (lf 1130533258775068692) (lf 11745353871) (lf 11745353871)) (lf 4362592287) (lf 16577781959) (lf 95667175669776)) (node (node (lf 17044108140563) (lf 1130517868027969592) (lf 17044108140563) (lf 17044108140563)) (lf 13490512069) (lf 16443662549) (lf 98966515908636)) (node (node (lf 1315106070263537668) (lf 1153035862943596552) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 1744981) (lf 3547567) (lf 109963242962996))) (node (node (node (lf 9740205138888510980100) (lf 140754333794312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076626847213796245654) (lf 135253218738246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321425) (lf 3309929)) (node (node (lf 79724190736521) (lf 11812429872) (lf 79724190736521) (lf 79724190736521)) (lf 17114325167) (lf 9224444023324234301610) (lf 6715425569931664982032)) (node (node (lf 118209782210711) (lf 140750777180230) (lf 118209782210711) (lf 118209782210711)) (lf 8560226109437932765320) (lf 17114783927) (lf 7822203199355556839452)) (node (node (lf 1035927981531652230) (lf 91268994875406) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14430036119) (lf 3211543) (lf 105564793733166)))) (node (node (node (node (lf 1409359877) (lf 117661971955796) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 7674728321559367811092) (lf 1450033) (lf 1450033)) (lf 1008923978503880856) (lf 3178801)) (node (node (lf 1155085) (lf 1098963530625744908) (lf 1155085) (lf 1155085)) (node (lf 11584834534455200006170) (lf 1153052358302613552) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7852564517) (lf 3506557)) (node (node (lf 12013723795) (lf 747687708499165220) (lf 12013723795) (lf 12013723795)) (lf 125357748953220) (lf 17248936173) (lf 105563317338136)) (node (node (lf 12416393353) (lf 78074452492296) (lf 12416393353) (lf 12416393353)) (lf 14966907023) (lf 2056427) (lf 117658348077086))) (node (node (node (lf 11074183301) (lf 9371909859828724056118) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864371) (lf 114360215797796) (lf 64325255864371) (lf 64325255864371)) (lf 1663131) (lf 3547567)) (node (node (lf 9961448974183116652550) (lf 1071941932995690510) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 4362575925) (lf 7986864231) (lf 85771570872336)) (node (node (lf 117110136283283) (lf 1130537658029604902) (lf 117110136283283) (lf 117110136283283)) (lf 40136939708425) (lf 1071986469257216176) (lf 9371765728147973521432)) (node (node (lf 990895282651873420) (lf 135249057988616) (lf 990895282651873420) (lf 990895282651873420)) (lf 1843409) (lf 2105537) (lf 1736788))) (node (node (node (lf 11208302727) (lf 882790748243132424) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 17181311024) (lf 1499191) (lf 1499191)) (lf 15101321375) (lf 3408225)) (node (node (lf 26939175854093) (lf 738675561106538518) (lf 26939175854093) (lf 26939175854093)) (lf 8523341879) (lf 1621353597059760200) (lf 109960827043856)) (node (node (lf 47832447049751) (lf 1130531062973005892) (lf 47832447049751) (lf 47832447049751)) (lf 114912455614601) (lf 16443416757) (lf 116558702215196)) (node (node (lf 125356406513796) (lf 81373255860236) (lf 125356406513796) (lf 125356406513796)) (lf 1531287650685304852) (lf 3293449) (lf 117659958689846))) (node (node (node (lf 84122371432583) (lf 698140415009931276) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737953558581) (lf 135253889826896) (lf 35737953558581) (lf 35737953558581)) (lf 1153045214564942032) (lf 3260783)) (node (node (lf 114908697059465) (lf 16845930564) (lf 114908697059465) (lf 114908697059465)) (lf 11806208975238779568176) (lf 15906717924) (lf 9371810759746200797200)) (node (node (lf 7896026202252887867526) (lf 1071971070926241872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 7315480589) (lf 9372058511608756486326) (lf 7896071240443822080028)) (node (node (lf 1433647) (lf 135249460641806) (lf 1433647) (lf 1433647)) (lf 15101255893) (lf 3440925) (lf 100067638165556)))) (node (node (node (node (lf 2483134469) (lf 7084369475098456277038) (lf 2483134469) (lf 2483134469)) (node (lf 12953460911) (lf 101165136543766) (lf 12953460911) (lf 12953460911)) (lf 1810643) (lf 3195187)) (node (node (lf 86321394720907) (lf 140754333827084) (lf 86321394720907) (lf 86321394720907)) (node (lf 1548443) (lf 7674737355146901635140) (lf 1548443) (lf 1548443)) (lf 16443613413) (lf 3408255)) (node (node (lf 15944596496403) (lf 1130512369127571492) (lf 15944596496403) (lf 15944596496403)) (lf 1468229558448218118) (lf 17248936145) (lf 98966247473176)) (node (node (lf 1286299) (lf 7674512142180183867400) (lf 1286299) (lf 1286299)) (lf 999913480043151502) (lf 1720444884026638398) (lf 9371729702649489375262))) (node (node (node (lf 1006706695) (lf 698134917183275016) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 114360350015526) (lf 64324987297813) (lf 64324987297813)) (lf 14832803997) (lf 3211591)) (node (node (lf 9731956871) (lf 738675560972320788) (lf 9731956871) (lf 9731956871)) (lf 499765) (lf 7986798631) (lf 7379400270195359711248)) (node (node (lf 99516339626117) (lf 891809493645049904) (lf 99516339626117) (lf 99516339626117)) (lf 57729796874309) (lf 7986896979) (lf 9371810764144247308312)) (node (node (lf 10551960982613777399822) (lf 8560117987306438590472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 15101206673) (lf 3195139) (lf 98967723868206))) (node (node (node (lf 13355835527) (lf 1044920334828765192) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508503) (lf 135252279214136) (lf 65424767508503) (lf 65424767508503)) (lf 2089183) (lf 3539297)) (node (node (lf 44533509398543) (lf 891797948437413910) (lf 44533509398543) (lf 44533509398543)) (lf 12953575607) (lf 197919140266056) (lf 139647641436176)) (node (node (lf 87421443301511) (lf 1098986071620747332) (lf 87421443301511) (lf 87421443301511)) (lf 14027399365) (lf 69826975162455) (lf 100066027552796)) (node (node (lf 1324114369164140550) (lf 96766418878476) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 14295802005) (lf 3244303) (lf 139650862661696))) (node (node (node (lf 7379382255801213173892) (lf 738675560435449868) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1405154423445291032) (lf 17181769832) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1990885) (lf 3482023)) (node (node (lf 114910844559497) (lf 16846028880) (lf 114910844559497) (lf 114910844559497)) (lf 1441187618913452080) (lf 1648378493627318318) (lf 6641530511643681980440)) (node (node (lf 13745439023113) (lf 140754334384208) (lf 13745439023113) (lf 13745439023113)) (lf 7315431437) (lf 2023657) (lf 95668115193886)) (node (node (lf 61026184060943) (lf 1153018271159943182) (lf 61026184060943) (lf 61026184060943)) (lf 1843415) (lf 3440927) (lf 105565330604086))))))
set_option maxRecDepth 524288 in
private def p18380 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199423d441b8ca2106a1e1c649078508a630f82288007171400145c38b86000a2ddc5bb0005171e2e380028c2f067c30b448180c6120212ac19704a90f1e2ca83c6973f124c59c45a18b261682597c051165d2c060308b0095d3018c574411b8346046a2a3c5950a8d16962c985a48b4f164c2d341b1833e06c20d9c19f036506e60cf81b889df165c27741c38342070a0e4c1a1039107060d081c0973b0b042cc451388be144a1f9c4cf07e515d617585748157164c0554ad980ca2b625cdc15b00212e6602b820503d52e5e21083a2972b144429b4b9381ea18925c8c41d08420e7a5c7c4a116c518563168614971b064c0158b88963f07f458f4b8b805e0d9c5aa45bd896616f25c4c057010501ce0398b87963a1372566c42f07e90bd656682f48c7b12cc31e4b8581aa01ba5c1c4b3063d2e06064801096ff099c56a4b7d896a19c2049c09308712cf624584af09b517662ec8b3d09b52c1e59e85d88a27144c5834b7b964e01b257ec06315f92de61cb843887e7018c1f9832e8cef1a1c33c867696ef0b44586c44716191a1625b84eb074b158c12e868087430e8421483a48ceb1a1433a4b758c1e086a5b3c19316cd2dce27f86150c5a19f21b2c49b06c918a6062808486cb0f7c1b242978d3a18a414b4b71832600ac03f4b6f8312020a5b3c02b0105185e21f81b28c1f185c30745ed8d1617b25b1c035062d2c0e086815895fb131c1ac8b028cc7098c1908b6716c61902262c4c506b22bf225fc4790d110976346866308f501d600780a880e712fc12e400180e6000403a4af580360c420c5c18b15e92db6260868896d717d42fe4b6983ea0ad21b2c03906c92d9e26081de86cb0d9418c4b298306096c59480728ce307ec0ee4625832e02121b6c6710c2908f612d823d0c4a0db25b2c3df02892d8e329861296c3121c26e4b5f89ba2d7658a866896b707f40ee4b1986a62c625acc4a507ba2c6a4f5c26306d919c6316867109b10f9e00c801513d50c8625e83e706412d5e5a280450cde01c42ebc6530bad2d560c7827180aa020a137c26f054609c25a9c02901de2cda2efc6850bbd12062408b0296a300240028170969f00140b9436d896a01340ef425586da0212128c2550536094256ac06515a92d361db8b4b88a611da2d0c45f0a1a168256dc2ef15b505e600580a482eb05e4006817495ff15bc57f4b498066074a5a3c2cf08920c2a5a2c4b309b9071e14f829908ae071a5a1c0c700212d061738268967f044c0b94b3d8c5a19c259dc4dd0b7b16f43344b39803e073259bc08f01492cd626881ee8c570a5c31b862a95bb0bb456e41b7833e06da599c08f01452cc60d2819f01450f1e1e385468d130114344425d84ba077a31ec5d10b7b16f431e831e965f130418f4b0f831e2c3a596c03902892cae26684849653077c593cabd0ba10fae08c83eb07992c96229839e9647133402b81ea964301bc303c6070d1a174a30dc6850c352c7e26d81dd163b2af433446178d16185a344c31f00de18f434585d08c971a243254b1b86ce2c6601783188d23000c302868b0b75172634885c9162f195c2344b158d1618f2589c05300b20e7a2a1c5950a8610e2588c239091a008c0e7462584fe183c345862488c7044c0a240ab88c60bc42d340a7814e001c0554ac385d22b0a185c30b08d115d62c9845b0aea169257bc19d05aa05440de45ff859a2bda1f4c46b06170bec184c65b0cba18ca0e2c1a10389052e1f485cb0bfd051e0a380090295021e185829906110216043800501092c3e02a80848b8300e418a45bf800617042df45658b2615942d284270a8d2c362358b0b8b3e2c2634d86548be31a242f84b0785de16a2579c49b0625292e25784de93db011407180e113da29ac525853514e1288e24681cc93db038c020803f15e6288c1c689ec95e703840718043007e00f45798a4d13e628fc1028b0589a607aa579c043007e2bcc01e84d315d12c0e1f7832e9603099c0f64aff85d6168a57ec3ed065d2b960008ae495f708ac1354af98072052257bc2bb05f52bd608981768b53164c2d44af3871a27ba578c03b002122e6250831a8ce72bc426e45e98d1a17a21f8c68b0ce50e261c2838907e210e245bc8b9116e10e2578caed0cd52bbe254803b062d2bb6346860695d709dc3894ae987de0d541974ae7802202560d2809495cb122c26e860395a20c422fdc38d0716084a2e7c60308d6173c32f4141828217ea571c4f904252b86067821282831a7432a4135828204d40084adf949a27c41c68a4a95bb11840d080cf038d2b6e2c9845f0a26169a56cc4d303dd2b5e16283068bbb1a142ee45eb8cf217aa31dc68d0c752b5626981ec95a717d432b464f956e195a326c65d0c9d172e2e5864c8b47164c2d14ad18c761a3433546218c421a2434a42ff85fe1a5a567c28b0bf12b3631885f58d2617d2565c3c107d106ae0cd81aa95932adc3184ac7858e04ec0da4ac5836e06cc1638148958706840b081c49583129418c4abf8c0a2af6345860e85ef1a9417b86358b9e18d2330c5bd0cc211ea55dc11300212ae60d081c6956f1a4c3484ab58c5e2ace34e85fa8c031a8c32e86008d371a7434d45f985860c022e6c69b0d3a18ba17fc5cd0bf106d60cf81b485fb0bfc14a82fc9563066c15c81aa955f067422482cf03792ab613d82cb05f9) (ReplayFast.packedGroup 6 0x22040ff81eb10e2132466280d0995f21ec653802f197a24240d281a119862e7c304861b06fe32c46648caf115d33260ff80d70435330e017837f123532f648481a503462bc4653802d09d6330c443883f092232f444081eb09a61324444888f066e011459d4cc386fe330a663c4c9198b0eec29b4cc390ae0384660892903d6134c264895112aa011419e848718161ed436683bd12a533060fe87ac8c1f07f425d80430436183c0ee4cbf87da09b265ec1fd0976010c5b9cb7303b932ee1dd80d0997332e40ff81fb126532e621b842d084a10cc45581fd116d32de49481fb115d32d6593806e99670b3c17c4cb199620df41bc88869963222c1bf8952995f03dc0684cad89661a22655caed195319ac26c4ca7834606940084ca580e230ec022887119470e344444ca182a606ea64fc16902da00420cdc4470336106a64ec1f30425326e174845d02de071264cc445088e20f264bc2e902c2070264ac45d02c6070a649c45d02c60712648c2e902d60702075c46d01d6179e2f3865e991f06fc646c14108d12b3634d8ab305ba31fc0df84f9015a0e9a552c459159a0e9a551c44708921ea24e6caa3139a0cdc5524c8b817e0cb41d04c678ade0bac22f85a48adb10742108c6688b7116419683a6842b15b422d85a484230854152821098f70b1c63d4c89818a14441108212990f16ac2b685a08a2715b42894c858a1e0bbc2d34c73852231ca641c05d03cd320656a83a08d2b0fcc331826a87af0f5c34a4c7f85ba113c2cf4c7d86ea025263dc13b036131e625181d498bb047462e4acf85c22b3a2a2c54507992b8e0568ae298b310f462c4c77851a0c1263ac06103cd31ce1628304959f08745674c6b887a31aa638c3bb0211319e1dd8c6698df16ac2878afe98cf144406283a287af192c1eb45c786ea319a2e2c5c70b8931b6168859c98d716d45a64c538b6e314a634c2bf0a9a1662633c0bb01293196115824e98c715640a6826e84830afc120859883d313340f44c618276093a62fc32b090931762a4824e98b716dc148808698b30ee45a54c51887a314262bc69718ab18b42334c53851a021a628c5b91699313e16f82870609188609181aa848318841204c4d828606d2625c5610b39312601680828c9b19343514c4780722e8a622c03703a5310e0a6855904d9310600281ea987f10f40db4c3d89322ce25d6c35d175930ee01f80db00d930e60c28bf30c0e000255dc05b15752c8659c80e1164130de00c85d3186b2bb45114c33803203845908c2093db01c44f68000986312d45e94bbd87a62ef25b1c4a906be2d8a105c05d041530be2eb866f185b12d426e4c2b8066075218cc4a9063130a624b823f00da181c0e74c278212029a612c4a900760752124c037094e09240eb4c23806a0c525ddc34f1775196e00b81850cb530862468b38983f12a401d831a983b01bc5f2c5d717c9306e30d821a983312cc19e8019182f12346044c15803601c2609c439022a0f32608c48d095e19cc59c4b85802a00fc5c24c0f822609140a44c0d87de0d3c331431980760c62605c015095e038c604c5d900dd301e1a68b62980b0f7c2e04b3b895e2cea1b0c49b06c22d8a560c03915812de61c98b7896b712ec5ad4c03848a075a600c23b18012fde25d801501aa2fda600c497039d2ffe11c87ce97fb12e400a80e30d112fee115826c97f312ec0ee4bf7840201bc59381dc97eb0ce426d4bf3804a08e40e74bf1809a096c0ef4bef97ae19aa5f6c22b05ce09b25f5c47d03a905760ae811a97d307ec3e14be7893a07525f2c66f08f12f8e5e1860497c3062403e4bdf80aa02025eec4a903ad2f6e01681d297b300bc0404bd795da073a5eac35701012f4e24684dc963b12d45d3467f896a2c72321c4c100a207f4321420b841619fa5e8c2e904d92f3e16f8302979b11a420d865695f3044c57c4427884e10bc1d14bcb885a10dc1cf4bc983fe13fa1f0c3e106350c1e1718306978f0a740db4b1d963a2df25e2c66917872c545974b5f89660c7c2458b5e97832cbc2458b150cd22d125dfc48909b92ef624a831097770f7c18c45c38b8602da2efc02f0bbd2ee62148476976f0ba40e04bb5845a046a5d9c02901012b9e02b80808bbf126c18b45c38bbe170a270c2071645137e0e1842715cd11e6270847909bd2ec622b81c2975f19a426b4ac187c22b025d6c0590cb92b9e0e081c305460a94214811b15cd247e48e891f08712eae23081c2963b2c745d34603974e122c012860296fb01245be4ba9896a07725d3c48b09b52e96265832e8d17012c34546438c862cba5d1c4a1062d2e86089867496af109c217839e963f0dd40084ac5813e004234ec5b9010d1a4e22b8ab88d1b10f40d9468b965e13040fd86438c8618540ee4687840e19fe26681ea8cf311841788ab8800717ac001467582e605dc174866788c22ae2332c67509fd198e269832e8cbb131c197465b867a2d5a329c19f1589194625a8b1e80e712d40394649807e2df231bc0510cc506fe0ce81be835b066c0d641a9833606a20dec19d037906ee0ce81ba8bcf18dc2f3462d8cba196a2f0c62d0bc1171e32985c68c83194c32046458cfe19122f2c67f0bc9106e349841a8c8f1a4c32346238d3a188a30fc6790d0d0f0e34683c284531a3411445db8d1a176a2ddc68b0b7511ee333847a8b8b)) (q (ReplayFast.packedGroup 6 0x27615882a7071a084c04e45bf87761ae204ec0e1002a18642ed8aed184222a4045803f03fe02743f581210b7d186607080150ba618640b88cc90436228c6068cb891af10dc21684250866247c46b896a91cb22c441f8865109e235e257848d19563082458c5dd11de0ac40d182a7034a2bc446b883f10ca215c19a8859071a210c10980d71161235e0d281a315e223bc15882a706860cf4443895b12a203841c68213115e22c60ff83bb0d9d227624888dc8bbb23bc4258099113a232c2ee801511ae23946568437085a1094219891f18663044021803f12d624ac10588b091d32544492891a91cb005446581a3034a2bc44728cad12a1239600a837b12ce12cc022897891af0264477884b113a177447288e9113a0264477884b0bba25bc46588e5034606945788011006e2e7c4ad88c311ae292a241c48309ed235e00a866f0bae27b40b8817d0922235a5cfc015194a19bc2eb8b9f06f627b40b8817d09222382652cb3d06f625da4b7c8cb17ca25ba5cfc1a3034a2bc40088037118e0dec46148d78346069446b88e115e20dec46e496f802a27b45c2806f02fa0104248896e91cb00546108c331822183401f80410bae27b40be849111ca25be1cc88a28bbb232c4b78b9f10fe00645f285dd00de05f40208c18973f25bc0d181a509462bc40088887002600dc4398b9f0bba05c40be8c19892221da5cfc5d30bae18ec3378bbd167a2e9c44b8895096212d4276889b11021504595496f83460694444896f096601145788887003625e66658ba69197039c070888a913b212c477889d1196038443d48cb8132146421b842d084a10cc465896f12f2247c608896a92f30054656496f90fe2224492c0451831232e04c85190346069457888cb110e2254444801b167a011466548cb834a068c578892512b625ac25988ca924b00540d281a315e212bc465868912a1232e00a8ba70cde175c037804511f1227642583bb071a0d5447786d70ff7036c07088708cf710dc216839c8c3b0144328460f873204122fdc38b12a11776652800113da039c4454491834606841f7817287e312841af83168397068c15382ad034205cc0bd819104d502664778099120905c6020817f00d9026665381710132212c0e5802f06fe23d2133c8f9066a24020e5c013107e00bc016802b110e21fc0e5888f04ce160c44e426790e621fc443829f084a0ab4219889704a60f8c1f841cb8922288c576866b06f2222c1c58889023f0cd45a2409990f605c4653801301c202640e58267023e17541c888b48bab0114243833d0966302208fc04501c2004c04585d506fe255401d80391242232c5cf86050c1218342dd85dd0bae027408f806c8bab121c19e84b30bb22e12133c013071603844b485fb0ba6184430c821b03ee175401c88c5072222c45be8c3b125605fc0c284cd03de237c133894a8bf710dc0d1842d084a10cc0d28aed173e247c57885d586fe25420e5c09901c2019c0b88ca70026072c1be8cb112e2259c01d8a371842181430685d707320414459803f0cf630ea0e5c099194e0114070837d196225c401d8c19146d02660708171194e004c14f819f055a17540e584931672181430685d70b0e18742fd8045164201b419b833b12a625e401c8253118e08fc3ae8099023e16ea2fdc493167218342eb860501c2019c00985fb00da19ec08283990c1d19ee009819f0d6e0df46588099007216ec08f88c68bf700fc1be85fa8c3b14740b8460f8b1625ba2fdc8b30732259a2eac1710baa146c49245d582e2068c0d28af10a3a32c21f8c3d3047e1fea0b8c60f03ee329c00981710c3a19ec2ea8493039a18141f885fb10ca00bc4ad45fb83ee0ac415384eb09fe12e4657802f196217ec4a84caf85620a9c41f885901ca17ec42d467b856207dc15382130cf6328c1bf883e994700b4474467b8922004c0e6860507e219ec1bf88948cf70c3427584ff06fe12e46518cb08c3b004c30e883f005e00b4443887f0922086c0e6864195da186230ec21b0c322bb41bf8b9f0bab175401d802f109d175642b802d123505c615882a70c1e083c10981f7194e004c0b88caf09260734302860907e2186c10d82b1054e07dc07380e1111622542fd84eb09fe12e4444417185620a9c307820f042607dc65381a3034a2bc40b880e701c2222c44a8cbb0bf613ac44484b9008a13fc18f86410cf505c601b81a503462bc40fb8013034205c42ea8cbb043618742eb837f00da230c0be817f030a23744a48b5184ce2d4265dc887066e32f22eac5d500dd05c60d281a315e232ec0b880010bab306c2ea4171808201140d281a315e206840be8cc702e605c46668267118a06144a54ccd80820fbc663c87706fe237265dc045197632f2660c38d12ed32f6443888906820e344454cbb86fe25441c68cb0995f004c21b842d084a10cc43f80e1043618742eb837f123600e445f891900da011448f837d071a28da48cc1a3034205f40c2817f1232235c13381708c1f32f44848caf198232ec42780e1198e183c48b4cc7997a32bc65d8cc1109e03846634ccb960e01ba663c1eb198e1b3265dccaf109633044848b9f0c12186c66480e1043607f44768437085a32ec582839c997706940d08cbb114d33162248c8e998333044844cc380862d6a581c3e504ae01040bf8b02998306940d08cc10f5a) (ReplayFast.packedGroup 6 0x2ef45d389350962127c49c85410909183e48d8b1d122d15ee1a6809c87cf0f9c04e4519813a0f9c1a68033006200d40cf81a1014e034c28c85d300de00040228043008205f44a888c5123a24ac46f848b18722d444a5451991d218ec2458cad118a247461c8bbd129616244b644bb81a6222a1f3c013069b067c0d280a8820b004c054409d920a026404e8005007a04141a6805d0a320f9c25d8881125624cc00a8bfd00de24b42eb866f07e222a225dc099069a017428c8905020a0f9c25d805b007a027425a860f002a220c44488770c52225430e8b29091222142bd88968c1f12d404c803d013a01bc2e88abd1752183c0fe8689127d183e25a809d0d1225aa25dc099007a02744a1888f1262260c00a860e87cf026400284bb0c6e0f9c4b44637867a1d52314c88f10ee220444d833d0c6d146628c801510f5146604e8099007a04141a6805d120a146441f80050c520f9c5b68930907f25a44448967002a0d1460e475586620d0c57789508c5312cc19e809d0d1112ee04c800509760cf41f3c3e7067625c225dc96911120d144b3851911ad0f9e19e833707e225521a6c105107e04145e585191209041604c890500be04143aa8628820b02640328105054e017c158820d007a0014482838b069a0f9c4988917124e220425d8928869b0d345d143e7813200f41f389451306248c44a895b09770d0c61943e787ce026401e809d0976184c2eb806f109e08043d6491f92860d0c49e44bb89762d6c0ee88b5840222b2454c93112662cf4494484f916a0d0c45741058132017c04e8067109e250c45489410c520d1408248a99106026402f88ad00ca249c01e88a917ee0e2c4a248a986620d0c577893c8c9f193c2cd484f8132017c032809d00ce213c4548cb9123e041602f83290716041436b491f99720d141c5892d03f622ca427c2a70132017c1588065041a0274033884e92130cc457748f9850a0a3c0ba48e5806631e23fdc0390ff5234607780f50131232e0168c78917f014c5e548a3886e10b4589809884b7163c12741db83f6060c12d8c3b164e076a450c6071621222e0cf80a6863f0cdc18f488781f62eca43fc1a3034a01940084873868a12d460b4871889e06fa42fc61912f2254a42dcab505f1215e0328b0490870d142468c0a8ff7068c0cf8b648eab145c4894629886e10b41d1426786762ff20b2c5270739000e001812e813b0264477887b01ae038445380531095026604c809d02ca099c2edc4a1005e0d8c18b4267813a329c31485db02ca23bc651887b11ea3084304861b06d61ed4133838b071a242466488a68c83099c47a46299202176e3fd81648513306c304416590860594266851103d505960b2809d108623bc0d1819f034a0a2444589710cf62c1400881f7005a28dc610874d0c12026c60d4289813a068c0d285db11de027442181651142329c009802b0cf62c140fb828901ca0dec4aa891b0993086c3208c208513223c443833f033e21fc447889510e612642578603167a19ac576835b039e04ac3aa4165886e027442182b1085a0a9c26481eb03da084c1ce82a7055a2eb41ae86290512059442d484385620a9c4218857041e1eb242bc87110be228a421c87110be210c47e809d11de22fc42b88b111dd22fe45188bf1196245c0fe8922919722844658931125224cc19f8c10919707f41bd895a917f22040fe8894916323b40fe890891470e6447c487191fa02744778871114622841bd8cb6915322d40fd893091470a9c158820d0f5921c647e809d11de026421b81a3085a069444088710746004401788871146145433f888e9147221c28a833f111d217e42188fd013a026442f88a106f623d2450c02f194d217e18e8437085a220443f88a110be223a450c33910cb2f146184843813a06940d185db805a004225fc2b1054e06940d080d10732083a04ec09911de027442185db097e145433d485f8a2a0e7225fc88f10be25c44b488cb008a0cec00a81a3034a0dec4aa8af1124212fc59045db813a240404c85150bb5216e2b9826c8bb723bc42180990bb6216c465842d086e0e8c4328b0490db0a9c15684c515fa09b2432c0c50d99216e292886c8c1f01bc5938b5a8bb7183c4218437056210b415381a50342215c10785db074521660218b7b16b5215e28a80988c1f210c04e88ef111e217c49880e110ae260c30786cc90af010c07081fd16ea2d6a427c1010d9d210e04e87fb120120fe21b842d074d12e625c86888ff7149c04c46b9850a093a1f3c019002a21fa04ec099013a14641f345dd871617741a1833d0bf5177642c833510ad0f9e04c809d09da177430c84a109ed02762ee81a3034a02741f38af10c3318641a1834512a5186642d833f10ad0f9e04e85dd11de06940d083e7107e2194427885b18420394304861b1992086c42181f70bb7042c06843e7834606941a18345067a232c4a9888b07ce25dc51b896718421824306861b0bae086c0fe892d181a0044470803902e2231a04ec5dd066223bc04c88b111ca0d0c19e809d10fe221c44480190942311c189838d10e60f743fd8871112e00fc614817d02fe306204ec29f055a235c04e892312b61284623831311a20f744c78253047e1eba04ec38d013a246c2ed88ae813b0e3414f82ad09420fc401c831307ba094c04e88bf1142176e61086411991))) (q (q (ReplayFast.packedGroup 6 0x220e14c824e9103097c307487f82be2e6a43dc053010121de2d58afe8197032c5a145a788be169a439c2d9037d21b60668b808acb04cc09f80108a930bac11584e90b56159457f856f0a921404595826a90bf133403081ea909f04c40084547845e151a425c24d049e00dc0ea4565845e15442b244ef86e613ba41fc22d002115262aa859084a71524129420f841e20fc109482d836a20b40db483f80ba07b2416c031014920860db81b500622cda055c5ab01551d5607189de8df700d418d46c9801e05da0dcc1430371174e21f85d28d7716ac56d460f8c6a0be22b8c2c70c1d15a60ab844d03790796242856903ca09aa2b4c5690ae21212281c5030a12121235cc22b17a11a9e16381b48a1711641d145058a0a142c242467f866616f20edc04303b519ee25a8b608ce30ce459d466389662fd2324c33f0cfd190619a8b5e8b7f155c2df4497888a2b2a090c49702410c7e022831e8c6f11346504171802e05c2314c2c718c1188615e86208c3b0124338423d830208f22cec44f0b39112e16b844a841b0164106449180c6124230cc0251779183e21f8c4c8c0f00e45dd45fd80c63032190c04f0641177e1718692839311840e441cb894a072a1b4c3690bbd17ee03286628bbb0b8c64945d3836a06dc04781348b7f08ac0a186b88b3b0b742ce45a9858217d455b81ab18ba2e722d1c1250af70b040d5444b8896312a22ac45505d6169212fc44f15661a6c0de825f0b39072617680cf0391150622384688a33054455744c58ade09b225dc44508d112c60b78bb68297052c0de400381160074001449f889a054c0de44378186040a219c461085b030c55c442588d20f9e584859c87c30c24235435d82c20ba413440ab8a1a02aa1acc05d16690d3616081ac861b026c0d642b185ca1f62139c2ef0a1e168a11fc043175108361ab8886839700e41f041a586ba177a0b2c055022606240bb4121847e073a04cc06307de072a034c05b02f5004e090801300b20c3465340138026212c186806902ca069404c8437085a0e7c0628b30834b068421b842d034a0e7c46880d082cb22fc034c30d04e601a448282b1054e176c0b2809900ae014c1068359069a23ba1acc053114d0d3602b864117d223b2139c12106d609cc186c00500520262139c8a3166210dc21680ef073d059607d8b308243004c425406d804e12640e64069920a14540904013920a01b428a801300d219ea009c013034606940b2805f00210596482806d0a2a10dc21683a300d32414293806c802723bc482806d002601a4090c437085a0592034c9050a2a01b2009c005013200d4036890505620a9c00981d90a4e131457e83590a2a083c03488fd068223d2034c2ad054e076413988b1121e234c1318820802701b4482852711da004c0368005013200cc018809700d2241204ec09d0d5a049435d409d8256049c3534069800a10dc14f842d054e0ab42628afd06b214542c785a90746092c43680ad15b2031403480e7118e28dc4be88e1129a08e412f882c80d306840cf86fb0d7e1b24378844f05ba0af40df85fd0bea06b2009c06d000a02640198031013a01a40368005013200cc0188013120a149c1a088c7146e2bf42c7849911c225340b8860717e501a61a089050a4e231c034806b06820cc432e83e5146e131457e849912fa2384086858f129a2fcc12f81058c0a17b40ac409d800a0264018803511860c3404e80e701b6127c4a9409d800a02640198035123600c4461806d00262bf446e80411852161c4af406d80ce2414158819f054e02740828331171e247c480833d068618644a8834d000a004c01880330bba230c48d895b071a084c24688af007e036c0ff85bf061a01b442c85d30ba224a457685ed09a6198c56c81cf15d20f9412b812102b22372186c17d02fe2272082c901013a067c0d2810507ce146404e830d0866109418e887f006a17ec4a94433813a14641f3830d086621fc01a80310066254c49e860f01b6127e1c688ae8867027428c83e7061a127c48281a3034a10cc5788541146e25dc4a0892d091a12c2219c9290866010c49e88af01b612ec03745418942301a25dc93d197212ea24fc19f034a0c42186c09d033e06941868311800a02a2186c31107ce14641868425871624b4021849f07160e6445980db196a1922186c31109160c341f38519013a0ac4153820f084a249c4a0894506aa0e3445a87c2884b10cc65c8425007e12ec25fc0db00dd12ee2e885d7157a19bc5d488a8884b22ac21284b180861942219c067015a12fc21280d301e612bc496804310bd0c4604e84bb0a3221fc04e80310066122c18883e700ce067c21983990716309a24fc38b128110ce15882a70866084c42b4433815a2cf4212c437085a10942198cc1116d0f9e28c809d07ce15ec01a80310066127c25d85410732183c245847906230014335866f0c762bb42eb831100de0004020817d0962124445e44b189622462307c1a11236230c246895b095e136c335866f15da175c588800102e225240be8b5111b915061d48067033e309a258c127039d127e2bd80050a32127c06980e701ba12fc456449f8af600141f38519093e01bc0008043008205f424888d8893f02742bd8033006200d41f385190bae19bc307849f008621ca24fc5d70cde174c31d8905125222a446084ed0996) (ReplayFast.packedGroup 6 0x1b5a0aec3cb02b91d563b082190eb51cde4d58a4f15be03ac19e86e88daf1b1c43886ec8907029c0638a49149a26ac1a086e888830eac1d786d6884b2bbc18985c1094a0942065c0ad183e0934115822d01960e4c4ed83cd888e073e16880cd85760c2a009c013076613a41b785850b1a16dc11a8c2504a200e422082170a56089406780cd019208144938b3310862b2c0e743938f9227743c440e58d96263c37b4013872616dc009832500be02b42d58225019e03241048205107e10542c6857d04d603921cbc7b10f7a1ee4444877c872700242db8013064a017c05685ab044a033c1048205082a16340b988c701cb1cdc3be40d1888e1092009c4150025031e0728754802716dc0638325064e0e5c1c983b3015a1194274853709e2004c1e6858d0afa16142418901053231e459980d104a22b54231826c89070a8c155822b111e083c4f84441917214da068c0d101ca1b321e6c325001216342c28783127a0a842208439079a11fc241478380121104157822f1165031e20a832500be0ecc05685ab120a0d3c2db858d0afa1614493800f011e031c064817310ae271c13787370f05249e163883f0aca093a482c58d124d1cde2248cc508d20b7416a8655106e241439b4ae1857632ca56dc14d13d927c6053872b0f221e0c15d89df149a26ac07189f094a72bbc1284a51814e293c4ef8a4d13560d1407186e89287250c054472b889233144c782d908d2209c39589050ca928f651e877d131e0b643e04a3d998a1df20aec22d02b928d64a080db01be26ca421c6c50daa1ad415c8b4681a3293451a8a4f147a294c4ef88431355001e003800501a10df64be8a4d14a20df44ef45ff8daa17fc36740eb81d62b2e04d874c956b1b5c3e182190fb1210e0218842951f0a8c14c892a909f00c442746fb89421bea520c0db01ae264a4f8cb470d8d03664f880d914822782525c15713d9290606a89b281b3036406e8992946f0164016808093e327cc4e980e3132d25064f88941149927b62248c8d0379271e5268a4906f6277a072c0e513c203844d940e581ca039c4c94755949a1d544d546db938e1eca369c6d30ad21b6a4bec97d0f6527960ff81fb14810bf617e897d92fa1b323c1c6c50f0608643bf49e388920b3c0a0c46b028206fa4eec2d91989276e3ea87db0f06113416a8c8e938f1df44c7c449059e323a4c1c27b0da525f610c87ac876301ac1d8834892f3086438e46c980161b224bbc0c31929154e0618c968a9f153c2a9497185d210ca33cc0c30cf125be16c849e92db0a1c043442d88c20b8c216496b969231140d84139827206c24b4c9df135603544f84967801e003406842f785ee112a4afc2a312392536173894c86070b7c181495b84022a3a2cdc2bb0b35238606588e100210c1e162830684cb09e41324955883a2e5a307c2d10c1d0726559869b039109062a6812704810bfe09582ff18d10c0e143830292a7131c242495185322ae22d2c5af0b49225614e8894878f0b3c17d42338466153c1e3494d95661a6c44382ab039104ae15e812b0355252e16582f883930b740e4456985aa15a24a4c03b17b9251610f82e10605154e2a98484928700cc018824a928303744d544d586561352456c939115a029249fc005028924f61278037049924e60058005014924d622782dd0379097e16e825e926700a4573487185ba21c2498c2c7125124b659b8585124124ae300802d049524a609d891d18f5249e2c2891892470b8410f830082f300a40bc8080923713e405682109157320410841d1827e0744128460f8c1e167a436c1f318f9078e43681e283730b1c0dc814312391806125891b03a9154630088aa83cb08ac2aa855103c90a5e2cb8b6884c3248459941f18d3607c427c8c7e83e30b540ce8ab30d3621c413080ad052e07c410942d782d6059c00841e3842232740f1801084c30b5c227859d04c206f2490c03100660942416c42106ea20b20e7c9dd13c6264c4ed89e113ca006424681cf068a2bb4335867a923f0e8c1d0837318bd05be174816e923b246c615824a910f113c16e8ab30d36221a48dc24b094e093a1fac55907e9223e230888e92330b1c09f8251006606c248bc06302ed2416559863692030934251884a91fb0b4417d48ed85ca23b247ac2e3157117e617185f891df118456148ed8b66169a474c199080605ea0a5c3c1089a052a470c15f1755237e15c88dd824a06aa46cc2e30609159e160830c87930f242b385510a8d235e277848491a30cd44e348c7845609a2129c2c104a5231655988aa80b7071402d8ab8918701f445f802b0361230651e89f10402294a45fc02900f922f620e8421074d22de014807e916b014c03e800701a122ce1e684389113113416e844b02ae2222268c24305690d760b0835d04da13440f5805d038122c6115856f04d522be02a8176915b00240bb41ed80ae07b2300c60118fd2256176889482df15cc0b7826c837310fc0dc48a38a1a21da0f4c1e9114522ae2278af691530df42cd48a780c22a92451cad919060e8244ec2cb04f60be2129c1ab173a0474129489b890e136244bc2bb0b3122562888ae0911f0a8c11680cb157107d60fa84ee8b4f14342d346a585720c32307c60f0d49222e19283a0911318040de48878b3a310c0de41c998fe2b8c438416382c60722442c4f90a6d)) (q (ReplayFast.packedGroup 6 0x16dc1dd85ab0b0a15f42068415080610940528091045609bc57d818d1105029606380ad03d6320c23e822b10960a645fd814d08d21b5c32a83ab156606ec05287a48123031c048400b80260eec0a18221042e16dc2c2857d12aa2b1c20183a110ae0a3c0818097124202a4005837502ba0e8c23e844308c2075412880cb023a2bec23486550cae2acc2fa81a9056a1d0a048c4690caa197c559869b0c6a0ad40488204856b090c15d8b4684871ffc2b4880c840b1e9c3d1844b0f51078e3278468837331c4009415d882a100c19741438b6e004c1dd8109015a030c0628a3c8263002c18840cf82620572063c447089211143d540a58cbe18d4048c2bb1171004e00980c70a4214d421384650b5614ac1d085b7028615f42c285470b1a033c1cf89550a6206e40cf82c70ae206dc353891902660f9c20b8327069e029404884ef090a12ac12182b5044a0b9c1cb41b98026031c29a85b7019e085c0dc41438b6e004c06385210a6a085c06781430373029c06c88428287255456340c78b56004c063851f0b6e033c0a181370a2213e4234865f0c6a1b9c15d8205117105ee05889dc826f111c22486ca818f05ec16385b70b16004c0638537028613c441683a30886145a063c5850b1a05ec16389190ae216dc063857d002611941d483b308da105c32f8635026e06dc0f18421117a116c1f789270dce1aac4368c7d054a2fec4c182fc826f004c23280c702f615c41d9841708b214a41d4858d058e16dc2be858b0b5620b449c800f026e0e9c1f7832b037209ba09bc4590ae21094163882d074e2b54108813712fa293c4d58343149105ee009817b019e16dc0a1858b0a6e13c436384490a2f11a432b8ab70b361b9a0bdc0cf0b6e031c1d4817b0a2d146e167849e8a2f11b432f86350cae17d432a8ab30d561adc36386e715c22abc0c08ab082f7004c28b40c78b6e033c00984150806031c1d089550bf62b1c10881430daa1b3c3628843059e279466240c788061054206858d0b0a16dc2c580cf002616ac1d4842502f611b432a851b045618a406386c705ce221c36f451b845618a428bc0a703c505ee28b8ac7027618a445e8199045a018c0bd451788da195455980a703c61b4c36340c792fa029c52789ab1492078c06344d5816221ca241c5670ed10f9e285832d163d0e7e215843507450e3e031832e8557134c24241f58ffe222440641e392d229044cb80e113a506e60f58ad503ea0b9c15581e5127a078a09bc211026d050e4a08a35132e039c4f94137956a1f0c3f287d9059a111c15d83e881d72d7418f40d5888e0fa2067c013019e04dc06a851f0a2214842db85570b1a03ac5c88b5706e6050c1ef848281d70fe42308ba500c6070a06ac137019e118400985b70aae0fe42c681b9074e0e841cf83a90a6a050c0758bab00c203520dcc58d019e0fe420685570b6e004c23081370bf60e3c1cf83a3075214d406a82c7037216fc48082a3122e07021cfc42f08420dca1c7c0eb00c62eaa1b9ca5307c504f623e832e826f102c06740eb827a04dc33a8baa819f118400980eb0a52145c1d183730b1a161427b84a3019d03ae009846101d623d41becadd0449098662a86a2845f0f9c2354205840a111c2a082d11615081637681e784321fd2075c5b708c2004c10283a90a3e079c55c8bab05d2035456e8c7481ab029c108897d08da197c31a85ff01d6277c06a89aa83cf08141d9858d0a5e147c230801308ca15f42c28261082e2b74258822f15b2229c0f342618c520a8c55c422f858e118426a8bab105a2ba41d342058b6e1634009820504c208bc5ca892c845f11844a8822e84c308142c6846100261194163858515722eac48c82a31252105c64f83ef06ea0e7a117c4e70b06146c425822f0a4908162db858d08c2004c2748b9512fa105455c8941148e0ba435480e593061b52067cab901970a8c14c824c818f0d0c374400f801e0024052401380261484288851f0a3602b42d5858d0196033c2db8571014e031c07240cf8bf2102c22087368197004c29085110a3e145c2d585b70196033c05688c7040a1004395877c8413161449340cb8b6e004c29085110a3e145c06785b70b1a004c29085110a3625f40658441111d08161cd8399072a02b43be84410db5032e16385b700260e64288851f0a3616ac1b784010b0a307c065813f04a1033e053837c8027033c05685ab00260ea41c7838d070e16dc47e4013819e163400980ad0b6e1e0c1308209040a1df42be83f9131e2bec4ed47838b6e1e0a130c58d0026033c2d585b70aae15c413080c7015a0392241c97d09050aae155822b041d033e00985b7019e24141d483b30a6a14bc39bc571015a25f439b49058b6e033c3c1c905044a1e0a496c97d14a11e0e2db8782920b102c0094901801208b409b860091fb1b6c3be4069827618a40cc822b045a01a246bc2b90359231e147892d18f522e617d82cd05a21fd2459c2bb11f91e1625184f68db711244f1846b0caa2b3440740138b6e004c056858d0f0a0ea429a852f0db6223e21280ad019e25f44d58a49149e2b7c41fc0450c811e16009858d084a16dc056883f0b1611044d98a6314e60d0c3ec89e30f0920fe00985b7019e08943c1c97d08822932292c4e309ce160c292884b0556235a36bc9e114c60dfc53a40e581ca111c23486551566) (ReplayFast.packedGroup 6 0x108c21883e3085610d418e839d0b2a129c2814037848a0dec122826900f20de401b83cf006603ac472889109662b9415940eb81d6260203ec98b11ca226201bc03706f21274615807c8643162c4bf407980f2091603988fe80f309a4122807884c312746158892848b00dc5f3407d98f2224a03cc37b06f201e403e832111222104022867f023d01f6130807c80f30de41bd8245006e01cc18e836f0326311403c846300fb0c8443c804f056501e61bd8379006e01e403e803d05660c864728906856719044484079849200dc03c4245848a311203cc2a1084601e4493809f036d09a603988c904d20dec43a426991ca0de446740eb89662b94320407381d609a424484b3006613743348b1500e601145c14073856601cc1b5886e80e70acc1b5826900e615f44b1883f10d5096e3348b1504b50ace03983a90066164c48a84750fca1f8c22384670caa1a6c63685b70fb103ae075890c84b712cc18f40eb80e603aa0cac045002e061403840eb8af22442039c0eb00e612f412d80330b120dac159832510c221a424584d70cd619a431d8b15072e0c844238849055606541cd83cf065d0c9603982b304b60c942c68988864b011425e8033091616f41f642b38b1a2592075c07311ee162425e825b006603ac1598191064a122c1c983cf07360e5443483ed0cd22c541cf43ed8066135a1cfc4bd063d0e5624584bd07a6135c3348b15063e211a1c9c32504b603ac1598589097a00cc2118431065e0aac1f187e0865f122c019847d09462c041978869131624dc57a8ad10cf50cbe245853b09ae19ac31d8395073e218a192c25b01d606441598589097a00cc2118431130e218424a853b064a18e419787e107c60aac25189810cc213ac4c2851f13110cbe1e783d307362332192c4950066186457a88cd079e0e6a075c903006612f424584d70cd22c5419088d480e709a41c984bd00662e9c3348b15064201cc46d82b3063e2152039c915097a00cc5d3866f0bae19a458a8321091601cc19283ed0a5203ac19743ed85662352197c033174e19ac2458863065e161443440eb897a03ac5d34325864a147c485432580662644473893b0a460acc105894710de22ec192801b097d0e4e4b2825b12ae12f401985290a3e25644ae848716c219ac197858512c10cbe275853b04b901ce0288072864b0114027804b108a2294159c02d06d62d52155c037180509a612d890284c703fc042425b893a07562cb859509c61212019c26300662524198831906ca096a019c1d5006623ec426833711ed096e15082af0aae096a131c9030066075447d833d1099075601988fb03aa0cd461288f683ab00cc0ea80530856165c21a85951206127424284c3074d075601683310106065c5b382a1055e24ac0e940338066242447b40cf8ac613ac3328682806716542cb8033090a132c25682ab07260cfc1a1848b019e21744288867071a2114100804903aa214c0f0c36d16f90756296886309d62dca067c02d03a900ce1c9833f06860cc415482af094e00cc42e897b005a01640418b5516ce065c47188c907d2253c11e892e8067129c251848b05520abc1c68033007a018c0328059109221444318869108a12d41c5886709d60804067886b0b0209a419240cf8a76098c23d861503c100ce25180cf005a00cc431837f1081033e23e838d065e21341598435041a020c04a8011019e074a1c9c903093a0e4a192c5950b26133c19243e995aa32fc2fd43e78082060c19343d795a21862155c5970b2a0aaa1cfc4f304b90e6e01b8c0e872f0cd430c439589160d0c57a422f89b62c1c11743938b2e16544a9437380660cae0788b3686530054071806e864f0d0c60a432587da15da188c4c10c3a2afc03643018b6e0a344a2411f8916047a17ec2c503610b56167844907d10b2e3168468856b0b942d2412d88ae0b8c0e2402583020434012812c84c301540158b6e84a30064037422f808601ba104c44704c231b2102c447045d073e006893e83770b7c143830082a3054416a89ec837315ec5b581bc83530c24236415d98d215341eb414385b60342098c285116104861428548821703e44994103858a2362064c023024102fe064886c8177113c566409180c61a52005c58d0015004e06181088017002c290851100260eec2d58109015a030c1ca83990736024203ac447161611a2034c3ef071d002e009800b018602b40a182230b56088410b80690f66073c1c9400b80260eec1d080bf06520c940a1822110ae088c2d58217001601d400983bb07420ca4081809f0142082203ac10300ea25c42198bab05460a64364894280eb161405d892100ea05ca05fc0130776040c4aa8465001602fc2b880a10d4e04cc08540bf80260eec08181430442088c10b800b0b5602fc230843307460a8c14c8375128502fe1d0842712aa04c40ae84590792142c48f83750aaa02fa0aec85708ca105c2ab8373174202ee063857d08d209bc32a8ab30d3602ec06580cc817708143918af7017625bc419410b87420f9c20b40cb85a20b341658824817f248405440bb95ee207c28d8822814b0934560824a812301a41c984690caa2b343be4069888e11243c4400b8b1a024400580130a420eec06180bb08061614085892100d202a2048c00b0a4206e2005c0130286002c07880bf018608842958217051e)))) (q (q (q (ReplayFast.packedGroup 6 0x27dc0bcc01f00db0e345374049803e29bc03489b700b201244f3802900da034c06f8bd514ed01b60fd828900d90126024801f14de30f43028abd06f62d6c07b4069803e29bc00c806914ce076c1a08a77071a05e44fb41db83b629f40348a670032007c537817913ee0e3453b85e1150a0de4188417981b605e20edc06914ce126400c8043003e29bc1a1865100e603de07b8a8480d3010c00f8a6f00d229f425a81db16b62df4542839913ed076e00c8611157a2bb42ff8c21039a0cc44f38b8f150101a600f8a6f06a2126c263804303b627dc1c6839914ee2a140738b5b0c26181c03485d7142205c451241db803e29bc1a884c7003201a451281db0b1e297a0bcc1fb003e29bc0bc81cd150208fc53e85150a4e2a1453b83410bbd08fe25a83430a6208fa0bcc0430c0a183455e85d716b6077c542834101ef0e2c53b405187162a1200fc179003e01444db801906760cdc53b8a6706c20d944f38a1101c2163c4db8a5f030a147442c8a8480a3007c0bc84c100a20da45338027066629dc07b825514be180c3088aed1802161a301cb5b0c3a2a141c889f686d30da40bc401f8c06007c4db46038c52180c53b4629803218560738b6c8c0700640bc8bc30c0a07342938a8082f329f44328a7d09820cc419e8339066a26dc53b8a6701ee05e401780811842014c30289f7157a18720bcca7d13ce2194198833d136e03dc0bc45ff891a2eba2fccb7d13ed007e00f886514f9007e34589f7003e17de5a989e6803f190c5428be3003e0734188c515150103de26080fb01ee279c4fb801f0c3a0c443088a6715da0da45118a7c8b0f161c54445e780b20d4c04045e181ce177e1288b271985176625780e7068a12e46048a6f0082174e5bf8a24836f070c0e0841d036d173e004800502ed16b60168b8883cb0a140f243d785860f5a1abc33f06ad00de015803688470a14211404b8672012a22ac5ad08a9172636488ac83cb0b9c0f245bf88b2247a10ac2e50b5e0852218c43108d116f643881ff18fd129e25388c113ea07f44f7404d809a2d6c54289eb14f50c360ab814a81ab0b4406a42bd857a0c32120c3d907d5089e11382408b4b21c448d8c7e8b3f08040ff8a8c8b2f111c2cf44d588921352256c4f9095a07fc0fe89fc8b2b16d462c426582aa09922c9c5930b2a286c1a08a148b2b0cdc19d8a168b2726744cd8333133d099611382648b07160c4d38a29030a28122c1c583133e060c5094583830205fc4de457b81da179c235457990b606f2127c22b0506093a2bbc15313d915c60618baa85db0bb406081c08a930b1421e8c3f0a9206d22abc4610aab2ae402d85d28a9b111458b4549825a13b42ef4547888e1724634453785a2034227bc48b008630bc19344ed811e00c455d44bf957206de14c81b688ab15bc22a425989da13da114c02309b6180c335812717ad077e01f84be81bb29dc4fb80dd136d043e0878259045217bc0ac40038af6000c1a640f381e62cda038c4b50086123400c853703be151c038827917de30b22a3c48d0bb114de25a8531891a2e1a297cc3704a114a611082108a4b03dc43d44e5805e0d4c18b42af81ba1a22150c3df031a2be20f1c44703c508ee01984e5122a161411d89150b0a00cc15782a109ca09343d74521805e0c5211dc23b11d5147e6558b1087ef09dc4a5423b847623ca0a4c02b00aa044c0bb83f7029108ee11d890c84a3010c128451781f21892281c4b317a513be073892489cb163448a44e381f622da06bc0d70991135e14c81b4899f02845624269943e26b40bf8a0884c309a413044c580122d3a261c28317d90be615b827d05f112f64c78b4703fe01d2253c0ad094d12b64ff895b152d12ae5218a85040227da253c9e5118112761de849c873f111c1cf449f85ba127a251c58b151512762748538892b0ce41a289c089270f04093815c85030b0c140439381820e4a182c581060911ee22480b105b20502231c2bb05a9116e19e89c2886b173c28d421385de084a218c30905f10bc6178821482c30ba40b08bfa8857088c62942138a1e084a140c281179d109e1788c92884708ac17584c488172b2463443ed857622721f1c3bb14f10f5e1718c7687ab2b4c23643d38cae2adc634413185d604c21cfc3af08d50e6e2238c6c872f088c62d40b78cfa178405b41cd892607321cac4af11350e4e1768ab886af0d0c468430185860c02197c2c304560a042d443258bee192c1ea432185a20be2159c2c10bea2adc454834c84d3049c091875684c31f443a781250e25091601f80dd068a01ba117c10d0d2107561a98aee806700cc0ea840b183d0756577803280e712d4073822e80670754019807312b100ce019837b120e239443e41d591ee0de401940eb832e020a01bc05517c100ce47f803700660d543da407d83fa08fa01bc03711f501e61ab80ff146d01ce2cb87848097012c5c1403791ee01e41bc803700e60c8201bc079006e01cc019807d094e03ac259837912f60f4c301407d80f201cc615807c81d70de44b9407d86f20dfc4464079806e01cc019807912ea128c0ea89730966180c1e9897b0b0a25fa03cc037006601e4075824506f601f41e987e104d209844c042698b2e165447284a3112213942424245806e03ac019837b023e0f5c03e40eb8b0a0dec4c688e5113d01e601b811d00e6) (ReplayFast.packedGroup 6 0xec51c802d0b5a130c0e9403b803a290c02b8b671422215c56a85fb07de00ec4f3802901d6297c5f68bfe8077128c53e801714ce30441bd80f68043042c42b80bf040607dc56a825709a62e644fb85fb07ca015c2518a7d171a0fbc5088a25021a011c0108a5f07d206041188159002217bc0168aed162228e2010c10b13ce022c00b8a670042189406985c2803b007451c803b11962a0201dc01d1472005c533837f13ce008c53784a314fa005c5338a37041a03e40778a7714aa19244fb4023802e299c2518bc114f900762518a7d004619ac00e4023894629f400b8a67004e30d200fcb5313ed007600b8b1d14cd00665218a8509562fe200bc01f002e0d9c4db4017802e00641b28a7c8033007c1af801714ee00641ef8c1f1471006600e8a43004629bc259801901c627dc02e803b09de295200ec03d003e0cc4033801d147209441af8a770092037200ec045003a005a022c4b5003e0cc400b8a5f00e228e41248a89177e19a458a8331165e0d3c537403d896a007c19880170bae072c3378bbf151100ee01d8687150900ee0118a6f008a007c00b83df06be29dc3388267090e279c37d8a8080470d3c00fcc05002d007625482aa802f008c537801d00762894027803d003e297c00b8a55094629f450880651512196c11e89b7148600bc2708ae7150a03fc3388a7680cb00740118a6f003e297c2518a7d14222d641ee89b706320cf40ca88a1147100760118a6f003e297c2518a7d14220cc41b389b7008a007201dc03b007b128c53e848d091228e40e68a888077008c537801f14be128c53e8a110cb62e2c4db4023869e05e4011801f14be128c53e8a11091a147a011c01f14be005c52a84a314fa284425984b5095e29bc5218a85069e30942fe85fb09c2081c51c8a2507ca26dc56c8b11008205fc08682570209007e00b8a55094629f401184b3003e29ba011c023184a28e2011c0230b122a22011c01714aa008c52184a314fa284406486050bda00f401d8331067a29bc5bf8ad50bf62c0c512403d94220324576866b09462f4c53e40239422309451c8065004626dc021803d006a279c2c48a890192181430685d706522e1453b89f7178601b201ecc251472128c53e8065091a284401e8a890ce6032201ec4a507ba0c6a011ca110046005c52a802f06ce2d645c981971716020c28b8a8913ee289401e89e70192022c1174065984a28e400b8a55094629f4032803b936e00bc01d4065894629f4021833d068a29bc53b84a314fa284401181d91446181455e81dd07160e34255403b8662065c041826300b229dc19c8a6e803f12d42578a43150a0194343401d8c7a065200bc06914de005c00f8a390076035c4fb84a314fa0d9c2928a770672128c53e801716b22a24244806914de12cc26d801f147212a400b8b1b079e0d9c06b89f700a600ec508866b0bd2075c0418081171608d40be80ef144a279c086801d025d01a600b801f03aa28e200bc01f1472035c4fb84a31422243c48889b7002e01a406d8a6f00fa0cc418c83db07b22de203ec38d136e290c0218a7d14ee039c03785d1157a01f411f40db936e01a452184a314fa284400b833d01b6185453b40db894629f45088017003e28e406d8a810baa038407940db80760fc2034c4a314fa284400b801f147201a454080db14de175407380e114ee03ce5b189e681b7128c53e80f3150a12bc0348a81090e035c4fb8a1104360e3426d8a770cde175c06d40f381ae082c4fb406981ae27dc03484a314fa007c51c80f30bae19bc0b841cd87ba0c620b8caef066211e2079c4a314fa007c51c803b1422036c1f88a7681b7005c1a280e7097205c40008a6f144a06145bf8a5e803f035c4fb84a314fa2844011801f091a290c06d89b7039a2a0425081db0cd62bb46108b1113ce297c01a80f304b229dc2ec8a8483b726dc53e81e103b629ba0f0c9b714fa086c1cc81e0839b26dc00f8a4314fa008c0e68aed0cd6076c537821b17a612bc034421b868a0e3453b41db867a140a06dca7d01b62bb4335821b03b6095453741db950229f41cc81da8437123425085db14ee198c2728a6e81b730842fb40d7894629f46128a39091a035c06d89b706a60d8c5378a7700962d7433140db81ae0cc46128a39094629f4508802301b6077c10d85d7150219bc250825903c32a142578bd281af309451c801f1486128c53e8a110046035c0fb81ff150a07845408b23136e036c10d4255891a12cc26c421b894629f46128a391422008c0e6860d0bae007c5218171124a28942fe8a6e83c3309451c801f1486128c53e8a110046035c0ff8a85099a07dc2508c41062d06961c58a6e81af035c4f38b8f034a2a0453781cd0c122bb430d866b0436037c53b838b03b70e5454241a5896612345c78a81195607320bccaef1471038e19d82ae80d3082c54240498092279c00f8a5501e200d459b4049809226dc1a280e30a5d012600f8a5500a603d41b38bd8803f007c5378069136e012453381a514fa05e44fb8399150a07f40ed80d301de13244f341db8092299c03489b7003e29bc01785e682f301a44db801f14de012453381a514fa05e453b81fb16fa037c5ba417980d226dc00f8a6f0092299c0d28a7d096a12340bc81e113ed012602481db14ed012602489f700d226dc1bd85f6847f0e6454241db8092)) (q (ReplayFast.packedGroup 6 0x2be07d883480e30dc41d1406d887e117403880a1097d01a622e806d00d2028404f805f193e070a034c45d00da02bc0348c9f00be025207dc83b01f620c2057c2c7027e06c203cc97d00f2321c22c83e50e461ffc3f7880f05a6111c1cf8205161a195c32c84b70aba13e427d86470c8a1004404806b0af602b405783f910160c3c085834b063a0c8c1d3863f06e20974243838080f3321c0b4897904321fd43f68079073d05a607f8c87035205a20b8c6ab07da1b920b4c729155a201a04acab9054a025425f412395b207bc28483a0801710040058401044a048a0aec839007e20ba093c33d02d1048e64383f912fa02140ae89ab024e01ac0b4409d813a048a0b7c183133105a63e787e50a8e1f820aec7130e32151c38d415987de2e420a3c2cb0d45050615d813480170214005413d8b560bc204ec147013a0eac50641238d7e1be417f86f0813b027436086b302461bca09cc449028104d616886551102197a099c48f0a760e92025c285009504be16882f8824f1b7c1e686d4806700cc2684125939a0d5c22d8a9e807f049c01f409588420252039c68f0d2e1a64559862d0c6a01ca08fc2b707ed033e25b88970b3614ec067410b861e0ec2082c69b0b3a225c2cd8ae10a76123c12f868480df12dc2cd889707da13cc2a5806e81ff0aec06a407f80fe2f7c02981c280430aec10c802081f709e411340f7850a2fb2079c56715a60e7a077c2e301d716dc639406f80de13fa073c2911245038e16782cd0f39038609281b881bf308c2e0868c81bb0b1c01840db85ca16bc63b408f845616a2018c43d187e06d4018802d85d200b404786928047078c011807481af13a432e40c983ee169c28685a105d62a1c0ff81fd13f20d6452240bf85c202e62db8ad681470a7418140938532221a045c4cf027102262f986550d1e0d34454846a80fb153c2c884e70466121203cc30907d901ce22482bb059e11ac17d80df037d01c622e83c5087e067c0e18ab9097e327c154809280df19dc2b1406d879605a40998bb480d306dc02fc0bd0172004201dc06505d210fc0e08ab902ce10a4267803b00bd019605e8c9080bf04d430b405d858a0b8c2aa405780b204f458c40518b6e0f5a027c14d0ae1001618a8313000a04f2026c125064a237a025c22b02dd01262fa8566808b115c21e847680872acc34d85bc80830e7c56982bc807f31a40ae869708320b2a01ec05f0cb900ee2678bc7012900b622b82d70389009e1ea85a2804b03bc45f402389e22212010c3af01a9006e34d8ab3089e006c0de401f98ae31a200ec14d07e9006e631859c803300440f98beb03d5005e023808b0b8500062518a7d002e299c000833f14ee0cd4537803d09160db42518a7d002e299c0008343136e0cfc53b833514de006451c807914aa00b41c580590662006c1f78a25009a290c26981ed10ae020c2618bda8037128c53e801714ce000419f8a77066a29bc19885fb14860e342fc40198036297c0008331002e299c2518a7d067e29dc19a8a6f007a0d0c4db8027003a063c0c98a251422043458882390c0a182c55e85eb17e2009452181a700420e3452a89f70032011c4f385bb005203ec04480a2803b006c52f80010662005c53384a314fa0cfc53b833514de00f41a189b700b2138c4f3801914aa008407f8a4316e201fc50880091622181455e8bf1144a0fbc1c686748033128c53e801714ce000419f8a77066a29bc1c58a850916006200dc4a314fa005c5338001068626dc19f8a77066a29bc1c58a8500b20cc4245819704c6138c52a89e7189228e400ccb390c12186c66480448003005c533800114aa006453b8379150214ac545401980320d5400b8a67003a26dc251805114f9000600b8a67003a26dc00d84a314fa008c334866f162a175c0ef89f700020e441c68a8514de12bc18f4001803a26dc00b8a670036008c33785d703be27dc00f8a430032128c53e848b14ee0dbc073837b073201bc00089e7150a01042ec8a2514be13b401f4023894611e453e401f802e299c00e89b70036128c53e848b008601cc3288a77150a008c0d2401d8032128c53e801d096600ea00ec019002e299c2518a7d0916136c3348b15003a29dc1bd89e706b629bc025801e80770d6c537401d86d600662518a7d08f2013c5378019002e299c00e89b70036128c53e848b0cde175c02b89e7009229dc12289f707322a14257803b14aa01cc2ec8a428077005c53384a314fa122c01d837306560c9c51c803104522842024c04914aa14d454540498cde175c0278a6f002e01245334057802e299c00e89b70cde175c0278a6f06f62e140228a76809f005c533801d136e128c41f8a7c803300744db84a314fa005c533804f0032014641f8a6e809f128c5f28a7c8033006453b8a5f002e299c00e89b70036128c53e824507ce27dc512837b13ce00744db84a314fa005c53383ef0bf6290c27684f7007f0614508401994be005c533801d136e128c53e804f0cd219bc12d8abd14de175c1f38a2507160e344fb803f00320fbc2fd404f802e299c2518a7d09162d1426e803d14dd012600e89b70036077c022c38d13ed00f62518a7d095e014201dc0430082174c521401d803a290c02b8b67142200ec53784a314fa005c533811f0cd618ec30c8a890b0a2a2a01dc01d148617ec1f78ad510ae) (ReplayFast.packedGroup 6 0x1aaa02ec2dd089211ac58680b50e4500fe00e800b05c2087c02e83010b6e25b4394800b0d561c7c390839f057e07c432a401d803a144c005401d8efa11242348449013a02e400581f707ca195432b865f15661a6c55b863515ee007405983af007e01e4403839b019e2dda01fc7bd0ae624d40a680f702721fe401f83f9101502ce2248ab315ee1bb416e86e705760c8417d8275042e2534372401d889219545598af7043e16dc16283030d362acc00e8806813b1df42248469001602e405d84490caa2acc57b865f0c6a195c2fa869b01f6167449a80b30ab205341d483af0dca03dc1fc8401013903ee24186ec816711245598af705ba24d407d82bb016632cc17d8275042e03b64a6875e8177112410f83010b6e02ec07641378a2208840628136817302e43be4139859e0be43d740b980ba002c09c80b8827f0eec29c4139827211242348513089219545598af7100e195434d8c7f09f211241678ab3037e02b41108136827311242b98469059e195432f8ab30c6a2abc17c814d01ee1eba05cc44908d2112432a8ab315ee1ffc289880f0caa1a6c110894d18fe13e41dd858d0b1e14e2025c00b0442031428883bb0212041c0258c8b0052020a02ec00b05c2087405c805c80970314025401d8b4a2b5400e4137877622aa093c6210f1902261608088822318843fe405d80ba002a076c5b7042a1124234865515662bdc3af810f0ed102ee32a8657156617d457b86210ffa043c3fb405d843a0b840628511077632740838109005202a200dc2db088e277403a8469015a13e432a84ad0742043c56c400b80360ebc1d5800b08021ba2005c7ad0016017410a87bc80bb002c21682db0016006c2db822307520174162830314ae07a452281fd0e1e1df42a887b080bb002c00d8027888e16dc11183ab08d201d432b84f9056612743b1401b8016009c10a87f5001602ec01386e108b20e7c32a84470e3a03b400d878b00ba01443f885470fd5006e5598af705ba006c3f640ed81e61d6a013c00b0b6e085405d846d0cae19642fa85e502220b8c22e8027026e120c47a805d060e02b402881c514f2085c29980ed07de1004093413788ba0b8c2db8215088e100409988f500ba0c1c0568051038a29e410b85330af60fbc093ca7f024e29c2099c0f30e99009e22e82e30b6e1aac2008027058a0c1c0818051038a29e4131858f12d60fbc4dc8a7f14762494538402787f21bac01386b68223002c2db8215022211ec3cc84010f260fe43ca8547061e1e34146842514d1044605d800b042a11b432a8ab3026e1aac37682db0d8e2bdc372801b850e006a087c2df050e0c0c14d88868177002c2db83e28037006c42b801d8d362acc22c80bb126a1674217801c820b20940a8879e811700240454033848e00ca02bc35300ad036e16180da804b014c01240ff859e15e206ac189029102be0be826080df113421a400b87f2002c0578401020a04cc08784470756321c07f83e501aa1e6c415801508d22adc03a85370cbe18d403740d58a82197c31a8657156e01d427d84fd0a6e0f9408880d4821f321c0874133990e0eac07f872d0e161d04088c2bb09790416200800b075e0eac05780ab020a043c37482d10156043c1d580c30962111c15d843104f62002087c3ab102904161d5872481ff0b3416882cf0f3d008e15d83cd042e008a057c00b08020eac404401588922c5a005c00b07ca321c00a80af01fe1dfc3e4820916ee12dc224846b0caa2acc57b8657156e0f942cd889709e604ca07fc72f0e0a111c5bb846b016b195432b865f156e18d408240af8fde00560578015001602d42238b7708d613ec27e8655021e010c07f410f888e11ac32f86350cae2adc10483e507f203563c3859b112e0fb42a584f5074902d664387bc81670ae45588181196502be0058c87154600541f2846b0caa195c32c8ab30c8e191405982db161a081427c84fd0ab202d40ce813908f624d457b80ad029a053c37380af08022a941dd831d0a160dc41fc841b02ba14fc2b186810c3e0f0c336830f068e0e541c040af8016321c55180b508f61b9c059846b0caa2acc49a814d05b62c3409c8201015a08142ac84f9002a0f24552832d077602bc28585bf0b0a16341ba80fb03a2249a05ac00b0f2102ce643880e815f0eec42b8a92802b002c00a83e5015e1c0200acc8700162a8c39f870905b62c34102819d08d604e423d84f909f613f432a86570cb202b405a80b30d620eec0258ab30c8e19141d0850b0e7206f418e83710836044429f83f90e760c3c1c0838306920d1c00a84870b8902be167844908d6195455981bd0cbe18d432b8ab713c602d40ce84630576166457081f90c5614f411b810e80db0eec05683a115b2167c0364079889211ac32a8ab30e462bdc3ff404b876a222a005cc9b001602bc025807902e218cc316846b088e1bb2005c0af00160bc2057c04b018612c405786790e3a1fd43f6844707c20fb2057c04b0cf2030c25882bb077603543de406d94022a541d081fb15b22a42025c7ef00da1c8c1fc86e7101601e401f804b0ff101b606184b10cf21c8c1dd80fb00d210cc2b8806d13e60b240b680af02462c341008a3e81f70fe409f844708d6195c2fa80fb0ec104fe3bc8027107503565bb80d509f207f40ff83a115b227ea085c6210ff103ee16088dd1015))) (q (q (ReplayFast.packedGroup 6 0x3c17e408f8042008c02885b70206022e00086ad0e6603cc37f405180021cc2011c0ab011601441478433077615c415182990046063448e405180a2008440780210116023c01080f30dcd023e0288761101e100c64c84030f7204ec353841d1586023c0608466811f195434d844b0ffd022e010805100bf0004391404f8186118421985710532056c0af84cf01160254470402180421eba011c433054a15c421b85c70145008601080bd011202fc02f8023081a19e404787710ed61dbc3b9856108961a842e5804f092d023e3e2854d0bea2ac408e82b9035a025c147843307762a3c21b40898806002a011c2e904560a0c1ae4021817a19e405e80210046017e5638c7b0142027c02f4023817a0084061843312ee154c2b882a30532057c011876910360a3c22285a9162d008e15d874d088e0b341dd8123004613e42cb860f0d3e09d42d44023888e0b3425382170615008605e8023011213e403489710041022600082cd00ea1ca2011c0bd0046000437e402381860eec166800b00021c9c394844501121a6c2cb844b09f21c841d082e9011e05ac06b8022818b1584225864d092d030620a8440817b02f406087bf0dc202ac20187b90fea0a3c06687ed02c2156406240cd8ac203161d782088183030416682f3018a04f43dc844512fa0332062c2f312fa0aec16682fb0c6618b42a086ec818302f415d8219059a100c3dc8445061502f605580bd017f000438840bd80021c6c1e682190d5502ee03181728173044c59640b582ca15c2059c0c50a0a084202fc87f083e10740e281c3054602f402f884f0235028e03d887e813b24ac0cc401d87760072047c0c30381005e0868129002d021e1dd801280fb0b4417b407981e203f44aa401180ee0042037c22b126101b62da804480cb189c13f405d8a1e09cc2b5820e80972bac38a40498772030c0834003821a000a013c5ab004d00ce57f813110be108a015c2c3189d009e2b7887702420a14280850700fa105a010c0c3077615c44aa83a10d921a9c03185648003002c0008021015616ac2d38c670592009c3178633156618b425d87970a322012013c0270aee0fb43c7402787da2012010c02100020ebc2d580d314f2169c1d98085056201ac4dc4021800200ac036802b004200040058027058e01941158285084601240984027901a111423486550cae2acc3c886e70aee012c31b8569052a02b43ff822b0ec217d40d687ef012e08842878213020e0404294829d077a16b4013402b80560086000803300ba0084036c6790dcd01963ff81510f210086032844508d21954311803300ba000428685ab0d7621dc2d385a100421ffc164855904c90196019805d0016203202ec001058a0b9422f85af060a0ad2019c00b0066203422284690cae17d40858760806723b4000402b81b60002013cab70bea094a010c7a10096207200cc2b70ff900063de80010016009c1d787b9041215843d8800b000200ac01380330f720ebc010822b058e067c104855900de0a143be82e90d722bec0b3816b00321eb2019c001004e0e7c32b85f50d4a1d32013c0270d99006614b81e5049a319449e80190065009e000802700ba14dc2b087b080bb009c03c89710ef900fe13d87d6805700042a0865f0c6a04bc3d7400180021eca00dc285011d00063de801b0056002c01f805d0f720ebc16285b700a20c1c0818a7912d6163c291852d0b0228ec53f8a871506000424684af09d6156c12e8ca880bb002c3dc80790ef901262628061167e180201fc00b0f72111c23486550d36112c03c82c50d8e0b8c2ab85b700a2313c37a84930ddd00ae00d8027088e11a432a869b089604cc015403b88d2012432b402b88d2195c2fa86e5007e0cbc35b402780161ee200ec5090a71006e005801b003a088402e8c9900da11a432a869b004e03041c982ed083a00ac3ff844b101d00ae032803b02ce133c3298101005606ca013c05d101e0174013406d901a017611080be803b006c005801d1932017440684690caa1a6c407844b12e21ffa02ec06d101a009e03c8790803b002c11185b7058a2b5c18381bb059205d4513801d0aee05543c0401d8b6e088c1628ad7060e0b240dd8087013a01d42c784f9027d006e005801b004e00743b04027803a009c40684bb0caa195c34d85f50216203c22587ff050a08ac11088950b51009e40684bb0caa2acc3c8849f101d006e0058027003610b43bc87770eda050c2b089710ee9006e00d87790eee01e43a3401b803601743a2807985ba15da00dc5b704461d243bd87710776006a013c00b004e01e440d84bb0cae17d43ef85b707ae044203cc00b004e25c403c84bb0caa195c34d85f5089618843ff85b707ae1fda03cc00b004e10b4406406d8f5220a4025883c804f031c013806d00f20414025879880f3031c41b80790f5501b640d84bb0cae01b402587f4804f009c25d86550cae2acc34d849f08961e3c036c5f50f22088c2db8281024d009e05180270f4e20cc4628088804f1e5c234865515662bdc41182db00ea13e411189dd004e01b2051c4690caa203411185b7021e1e5a04ec83702a21eaa03ccaf71566022202ec7730e96012e16c8576803b16dc10f82e11912028c09b400b80162b7400e403f8d6e1884371401d807e0074381403f8016144c00e803f00961ca41f2805d075e) (ReplayFast.packedGroup 6 0x3e10f800e8047152400a4021889a054c070401f88a215c4061815908ed006e15c82f511bd006621e86a6802f104c00a400180021f4a00ac0010f75004e5d881c505322082008c0010fb9003e00087c680071b74000c00100061c3a005c3b9002500060be8000800710343db801b001e0054224800b00061b8c64684d5008e0b84073821f053a11a432a81c900ba1ff2007c3970017003c005879100061fe400883fb002a202a008c00f00061fe44068017081a202a007c403082a006c00c8449001e204c1d5801f081a205a007c01b0032103415d8449001e0b3c01083ab086209d401188a305761124007802308d6195416a8217002e2064008894d0fe1008e00b88028043005c408401b882a002c001878d0f2610341d5879507a611b200ac01518d1006600187ae8023278c16a81ff16ed003e13b805e80171034055800b01de003c04a801915ba20643f8802111de202c40182bb04320042007c019001e1baa00cc01915ba151c01040198032006c2ee880e80370064007800b0f72111456e801b00420ebc00f401b81de1bda00cc00f0006006401187b91926058c16480210dda079c00d4023801e2b7422288ef01961bb4001801903ce0c2a007c04f00171edc00784270015003e56e8021002e1ee2005c023001e2b74010800b00822062005c00f00161baa011c757001f003c56e82ff0041003e0078add0042008c2ee85470ef1008e56e80210a8e1dec00bc3d30975003e2308ac315ba008400b82b705e6002c00787550037102c17d400f802e1b0c223800e802f0b341688772801f0adc179830b08621d5413b86bc801719e44b88add001610b44bb8021102e202c40c88030896173408f400b95ba0084005812b0bea18c432b800f0976008400d80171586110c234401b9936008408f8541100d005e08f8804801725dc4b8800b0ecd004613b807c801f10b400789771019003e40789710ae2053406287fe801715c40a68769018a1d42001c00b046a000c010877c8017004400782350006009c16c8079001627b40a68423002e31ec0328ac68023006c11a800b001e04ec1638003004e0b641478079088a05ec4f68469029a19540118c7b013a027c0508051045a0042011c6ed00861b9a00dc00b00b6003e11a8003004e0b640078033001e008c11a8003004e0b64005828f00f21114234801b057612f43de401b8cae19541158761101e024c00d402380160a3c03c84bb05be0b0c11586550cae221c00d8768801f08d40018027001601e4007840d05b206742228cc513da005c056815710060f0422f83bb0a1a01c45e6400f846a000c03c83e5004e003c01182bb05b2292c25e8806801f08d4001802705b201e40058397001d005e16c800f82f627b40ab86e48007002c2068add0016000c0078017158e100c20e878f0f2e12ec32a869b089600ec3cc405195b6066201dc5ab1909003e0058003001e15b4563400f800608d4005817d01361ee400b800f0d760b3c2248a4b0dca200c40380730576225c2cd853700ea10c4247854b0abe13ac028400f81361aec007401782760b1c0cf822b05ce0234127400f80061ee456e800b001e203c16e80d1111227b42ac80170ffd003e147813b05fa24e4007806f11d200a420a8080804707d44074017829a130a001cadd00061e5435d8799088e1d14160846903c6195c2fa8ab7035606b404483d106ee066a001c03b0016005c00186b70ed22b3c110876105760a3c2a08655026a03b2001c017007607dc11a800b02fa000c224800b00462b3c4078147191a167449a8559029a0a3c5f687ff0ad2100c406402386021b9a00bc03b0016008c00b87650ec20b3c2d5851318de09cc3b3875f0ab20c3200bc2350016008c0fb817d00061124646851318de090a001c2cf05821124234898f13da195c2fa80170005017617785ab18de0172011c2c30516008a01dc08f0e9a112401d409b8806002a04ac4030f71023e56e877c81132e743a2405f82ae03fa011c5b31289002e11a80230d760004394823500460c04005805f018e000423486550d361c0c16e89ed0b3a05342ac80f701120504390408981121cf2046c29703c9022e0c0816e80bf08d456e80238002008c03c80470042036c21585b70586313c25d865515661a6c02f870708961c3202fc56909aa1aba011c04700f2000402f808b00460aec16684bd0e35008e2328023059a27b40ab872081170004010870081131cd4444873e802b2adc00a407981121ee2032c5ab0a1a032403c8a568087010c1e640478f7e009e05f8027008e01941cb86e101e61fd2032c75b00b70b0c147813b01d6257c17e404781b6009e05f840d00b602fc01080270f82019420187f101a60b3c15d8449033a1fcc3fa83c1131e2d1c4f681e30a6e01d45e6804709d6157c04680b71791019602d87c1057625f45a3405b80421e2a028c25d00c9009e3c58027059e100c01982cf0f8a27b40ab87ec80672b6c21140278b56100c41384bb0caa2acc2b48033103d005e16784490caa195c55985f5155e06fc558801711ad000e02380030355008e2d58575004d0086011842d0041008e02880230da10146028802105c6008c07585b7014e1d7404d89e88043008c01087f880a3008c0108051000223b439840518042008c028808f050e022c171846100b60714005818b02ee)) (q (ReplayFast.packedGroup 6 0xcc022809b00662bcc00b809b0066002401780390015002604d80330629001e00381a3054e0ab40d0809f002e00340b98061001209aa006c2a7055a09b4004c57d1225001e04d80330632005c3fd829f055a092c001804b11e1001611d84910061000604f8005011600045c580070b1a00f2003c0330002308c01980170002001c0048b8b007e002e3878425015e028a002c01f006600040028041005a0e72004c31900a20a84163805c800f027c0008033002e173c18a400180660004004800700860fbc1f9838f090217ec04c847d07d602cc0058017001a163400e400d8012021c00882a9001a008402f400d80120072005c00700860fbc0008009010e0192003c0010012063c13880290092063c02783ef00e50006587804307de022c007802b002e0004019870f003e14e43dc800701061b6436a800b001a1ad2007c03300860fbc031806903222cfc2c688f9008e003c00c80af0e1d01a6021806b00d2045c1f7808b011e259c00f8955001d01ae02183ef002e02ea034c04307de019600b817480a7014c04e808900de28aa01ec06900ca00f403c89d080d32aac553807b139d00f603b8064804b006c01a8439004a090423f83128063006c031803100b605f401e405b805a0e1402d4031803600d4240838500b61c3c01883ea80cf004c0424065955201bc4e54025804a00d41ec805b847610e202aca5b14ba01f452c4053934e269403e89a8807b04641c683890ce900560048bad007a0422001c0030029013603280148093012400a404180820052022c0df002900fe3468014806f2d3400a403588de0052018c409002900b62298014804b10ec00a402388ea0052010c4730029006e2388014803310f400a401387720052007cb4b002900361e0804c8017016c36c4003800e1a72000c017002a000400c8003000203741638c3f00260ffc2e44003801201a400540018e1e000400d8015001a034c01084570046024c04b805505d200c40168693038a0a6c0d78035015a053407485e30be2061c13a800e8003006c3878023004a000c0048037000200fa01bc0a10012008c016829300d6291a001cc6b0005003e64d843d09ae103c2da8091008a003c29989ab030a281a012c023006e00940338217010d009600d870f00a600540508023087a00b40128055852601ac4d64053804600da00dc023003600dc00a801b00a60ea4036405380a60edc526405380460df200dc01b002900fe52389710525009601281c7176203540da403795ba25f2009c43d08ae004a010c02100aa00dc45f868c8043115c5d881c500a60a64461401b8092002600a8407002a1654010809f0eb200540538009013e008411080e3057601d410b87e70036237401f85f508aa18c445987e8814f008404f82230fb502964d7807d1369028e5068a0f00de2662040c0a50146020403e89be814b2a644de80891539028e4dd806f1535027e1ff8014813b28bc0408a2c8043008403a8009002a085c0518407013a1e1c1e0809f009a103c02d409f813a1d0a010c0210066027c1108075044600540a987ef05b2203c2d885a10ab2052c40540218146088c3a98075013e0b7401982230042202a051c5950029027e00482230f21027628d82bb156618bc1e3408f85ce17ec0488b4080eb023c00a403b937229a403a8a708013002400fc5b50029002600a808f002a115c00480f115720ba45d883bf008a05f400f86c90b9e02a2004c009002a0efc21b4009802a115c04d80f500762ec455c800905d20ffc457409b881e0052015c02b136501c65348a7900e229c2039c073013629940388a6c813701f403b8a60812b150c2c8407394d6298c0398a7281272b74069897c801b103c006408d876e0052025c04b00d701ac02587d504f21f32015ca730112298a007c00f135e26d403989b0801f003c532807514d9003e03d808914c1001e11186cd002a001c0468223014e003c1db8093081e00aa049cacb132a103c041400f844604b40c7840f0109001e00a83b7001e02345658223014e001c0418995005700340474007811a088c053840501b216e40468acb0446029c10f800712ce024c1fe84110e1e05144eb80af02fe00ac0ba89d88127088c0468acb014e264a007c21f0446005404a800f082222d2007c093001e02c43be400f811a003a04ac0150446104c0424093811a2b2c00a8223014e275404185b900820d6c592408d98a20052007c00f011a023e209870e811b2b2c11180a7001e103c0be8085001a264a045c4cb071d02261a187b481070eb43da408186821ed203ec33f0f6901ee19e87b480f30cec3da407786721ed203ac3370f6901ce19a87b480e30ccc3da406f868a1ed202ec22b00b901460c68050803f007c00a406b84fa09ec3e5404b80961c5a032c40708e211bc609400d80d61ed2004c009001a020a02fcb790211011e3da80470cba164a005c971016a002a02ec2850149010e1b780430f69016e18787b4808f011c02d8a17068a286202dc34306822872013c2690116009a008c85704de09ac031811702e50006008827d000101461ef80b8809f13145aa4043808604941ab8494808f266c4cf833f1341010e092804306820ccc4e44043938a0cec550404188422ee201dc07700f6063c0c980f901ea137a00fc3b9003d00ce2038014804f09a44d181851405) (q (ReplayFast.packedGroup 3 0x2bf40004009801a003c001c09b013e002c2fd857f04de19745d680170e1e000c01980190036073c00a82690012160a007c00d0b1600da006c00b002e1c3c003809b001a014c01388d30476006c01a8023013e00cc1c2805b009a04542a28094801b026c00b8067001a026c00f8a3100fa28ca006c0071441002e003809b00160034011803a801b005c04d80668017001c04d80730b1601c2004c08301c9001e04d809f002e00cc602800700121c3c29080268013131418a4007801600d4003809b00120ba40e2866704760e1c0124009802e026c0058013006a0034602809f0012173c013870e801b00bc03f400b8136) (ReplayFast.packedGroup 2 0x4680010b1a163c04d809f0066000c53c8a7f00fa01bc53480571371000e04680010b1a163c04d8a7914fe01dc5384001800e026c00b870f00160004004800500360084001800d00b22d9c02a8181141629fc03e8a78801b02040c180a51365001600f80368003026c0058017000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18380 : (runProg 6 (evenMask 217) (s18380,get4 s18380 0) p18380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h22 h46 h56 h62 h64 h80 h84 h86 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4253 u20 20) u22 22) u84 84) u86 86)
  have u81 := (R (R (R (R Z4254 u20 20) u22 22) u84 84) u86 86)
  have u33 := (R (R (R (R Z4255 u20 20) u22 22) u84 84) u86 86)
  have u97 := (R (R (R (R Z4256 u20 20) u22 22) u84 84) u86 86)
  have u38 := (R (R (R (R (R Z5318 u20 20) u22 22) u84 84) u86 86) u102 102)
  have u120 := (R (R (R (R (R Z5323 u20 20) u22 22) u56 56) u84 84) u86 86)
  have good : Claims4 f s18380 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5444 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,Z7148,Z1167,Z1167⟩,(R u124 (R u108 Z2276 108) 124),Z3465⟩,⟨⟨(R Z190 u84 84),Z6050,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1440,(R (R Z7481 u16 16) u80 80),Z1440,Z1440⟩,(R u113 Z2512 113),Z3852⟩,⟨⟨(R Z400 u80 80),(R (R Z6326 u16 16) u80 80),(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1653 u80 80),(R u120 Z2815 120),(R (R Z4921 u20 20) u84 84)⟩,⟨⟨Z568,Z6656,Z568,Z568⟩,(R (R u38 Z1945 38) u46 46),(R u124 (R u108 Z3088 108) 124),(R (R Z5196 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5522,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 Z1237 120),(R (R Z7297 u16 16) u80 80),(R u120 Z1237 120),(R u120 Z1237 120)⟩,(R u109 Z2315 109),Z3566⟩,⟨⟨Z284,Z6102,Z284,Z284⟩,⟨(R u93 Z1488 93),Z7735,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2554 113),Z3883⟩,⟨⟨Z465,Z6378,Z465,Z465⟩,(R Z1789 u33 33),(R u120 Z2875 120),(R (R Z4954 u22 22) u86 86)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6758,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u103 Z2026 103),Z3258,Z5236⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5956,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1330,(R (R Z7419 u16 16) u80 80),Z1330,Z1330⟩,(R (R Z2381 u102 102) u126 126),Z3649⟩,⟨⟨Z334,Z6182,Z334,Z334⟩,(R u62 (R u29 Z1510 29) 62),(R u49 Z2591 49),Z4761⟩,⟨⟨Z503,Z6462,Z503,Z503⟩,Z1831,(R u113 Z2921 113),Z5020⟩,⟨⟨(R Z771 u80 80),Z6839,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u45 Z2084 45),Z3320,(R (R Z5329 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6008,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1376,(R (R Z7444 u16 16) u80 80),Z1376,Z1376⟩,(R u109 (R u103 Z2423 103) 109),Z3765⟩,⟨⟨Z365,Z6262,Z365,Z365⟩,(R u93 Z1581 93),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4799 u22 22) u86 86)⟩,⟨⟨Z544,Z6560,Z544,Z544⟩,Z1856,Z3018,(R (R Z5091 u22 22) u86 86)⟩,⟨⟨(R Z962 u17 17),(R (R Z6938 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,Z2182,Z3390,(R (R Z5375 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5454 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,(R (R Z7191 u16 16) u80 80),Z1182,Z1182⟩,(R u108 Z2281 108),Z3491⟩,⟨⟨Z194,Z6066,Z194,Z194⟩,⟨(R u124 Z1449 124),(R (R Z7486 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u49 Z2524 49),Z3861⟩,⟨⟨(R Z404 u80 80),(R (R Z6334 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1657 u80 80),(R u120 (R u103 Z2819 103) 120),Z4926⟩,⟨⟨Z593,(R Z6672 u64 64),Z593,Z593⟩,(R u103 Z2008 103),(R u124 (R u108 Z3094 108) 124),(R (R Z5207 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5541,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1278 u17 17),Z7345,(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u109 Z2319 109),Z3589⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z6114,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u93 Z1492 93),(R Z7786 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2558 113),(R (R Z4735 u20 20) u84 84)⟩,⟨⟨Z477,Z6410,Z477,Z477⟩,(R u103 Z1798 103),(R u120 Z2880 120),(R (R Z4965 u22 22) u86 86)⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z6773,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,Z2030,Z3263,Z5267⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5968,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1353,(R (R Z7424 u16 16) u80 80),Z1353,Z1353⟩,(R u45 Z2386 45),Z3699⟩,⟨⟨(R u103 Z342 103),Z6204,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1553,(R u113 Z2605 113),Z4774⟩,⟨⟨Z509,Z6494,Z509,Z509⟩,(R Z1840 u44 44),Z2946,Z5067⟩,⟨⟨Z776,Z6850,Z776,Z776⟩,(R u109 Z2121 109),Z3331,(R (R Z5339 u20 20) u84 84)⟩⟩,⟨⟨⟨Z148,Z6020,Z148,Z148⟩,⟨Z1407,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1407,Z1407⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3793⟩,⟨⟨(R Z374 u16 16),(R (R Z6294 u16 16) u80 80),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u93 Z1591 93),(R u124 (R u120 Z2671 120) 124),(R (R Z4803 u22 22) u86 86)⟩,⟨⟨Z551,Z6578,Z551,Z551⟩,Z1860,(R u124 Z3029 124),(R (R Z5101 u22 22) u86 86)⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R Z2212 u44 44),Z3413,(R (R Z5407 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5466 u22 22) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1197,(R (R Z7200 u16 16) u80 80),Z1197,Z1197⟩,(R u108 Z2286 108),Z3500⟩,⟨⟨(R u65 Z226 65),Z6080,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u124 Z1458 124),Z7608,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2528 49),Z3874⟩,⟨⟨(R u1 Z421 1),(R (R Z6344 u16 16) u80 80),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1736 u33 33),(R u120 (R u103 Z2823 103) 120),(R (R Z4938 u20 20) u84 84)⟩,⟨⟨(R u108 Z601 108),(R Z6700 u64 64),(R u108 Z601 108),(R u108 Z601 108)⟩,(R u103 Z2013 103),(R u124 Z3100 124),(R (R Z5211 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5607,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),(R Z7376 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2323 109),Z3615⟩,⟨⟨Z308,Z6134,Z308,Z308⟩,(R u93 Z1496 93),(R u49 Z2577 49),Z4740⟩,⟨⟨Z488,Z6426,Z488,Z488⟩,Z1818,(R u120 Z2884 120),Z4980⟩,⟨⟨(R Z718 u80 80),(R (R Z6784 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,Z2048,(R u120 Z3298 120),(R (R (R (R Z5315 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5980,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1357,(R (R Z7429 u16 16) u80 80),Z1357,Z1357⟩,(R u109 Z2409 109),Z3735⟩,⟨⟨Z347,Z6218,Z347,Z347⟩,(R u29 Z1557 29),(R u113 Z2616 113),(R (R Z4786 u20 20) u84 84)⟩,⟨⟨Z518,Z6534,Z518,Z518⟩,Z1847,(R u124 Z2976 124),(R (R Z5076 u20 20) u84 84)⟩,⟨⟨Z929,(R Z6873 u64 64),Z929,Z929⟩,Z2146,Z3351,(R (R Z5345 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6030,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1411,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1411,Z1411⟩,(R u108 Z2472 108),Z3800⟩,⟨⟨Z382,(R (R Z6306 u16 16) u80 80),Z382,Z382⟩,(R u93 Z1595 93),Z2734,Z4828⟩,⟨⟨Z559,Z6606,Z559,Z559⟩,Z1871,(R u124 Z3034 124),Z5109⟩,⟨⟨Z1042,(R (R Z7070 u16 16) u80 80),Z1042,Z1042⟩,Z2230,Z3434,(R (R Z5424 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5493 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1209,Z7251,Z1209,Z1209⟩,(R u45 Z2302 45),Z3546⟩,⟨⟨(R u38 Z256 38),Z6092,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u93 Z1484 93),Z7689,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2532 49),Z3879⟩,⟨⟨(R u65 Z447 65),Z6358,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1762 u97 97),(R u120 Z2869 120),(R (R Z4945 u20 20) u84 84)⟩,⟨⟨(R Z612 u80 80),(R (R Z6749 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u103 Z2022 103),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z5221 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1321,(R (R Z7409 u16 16) u80 80),Z1321,Z1321⟩,(R u109 Z2328 109),Z3632⟩,⟨⟨Z328,Z6156,Z328,Z328⟩,(R u29 Z1503 29),(R u49 Z2587 49),Z4754⟩,⟨⟨Z496,Z6442,Z496,Z496⟩,Z1824,(R u120 Z2891 120),Z5002⟩,⟨⟨Z722,(R (R (R Z6792 u16 16) u64 64) u80 80),Z722,Z722⟩,(R u103 Z2065 103),(R u120 Z3310 120),(R (R (R (R Z5321 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5994,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1363,(R (R Z7434 u16 16) u80 80),Z1363,Z1363⟩,(R u109 (R u103 Z2419 103) 109),Z3761⟩,⟨⟨Z357,Z6242,Z357,Z357⟩,(R u29 Z1567 29),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4792 u20 20) u84 84)⟩,⟨⟨Z536,Z6552,Z536,Z536⟩,(R u108 Z1852 108),Z2999,(R (R Z5082 u20 20) u84 84)⟩,⟨⟨Z936,(R (R Z6917 u16 16) u80 80),Z936,Z936⟩,(R u108 Z2164 108),Z3359,(R (R Z5363 u20 20) u84 84)⟩⟩,⟨⟨⟨Z174,Z6040,Z174,Z174⟩,⟨Z1416,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1416,Z1416⟩,(R u49 Z2490 49),Z3823⟩,⟨⟨Z391,(R (R Z6314 u16 16) u80 80),Z391,Z391⟩,(R (R Z1629 u16 16) u64 64),Z2787,Z4861⟩,⟨⟨Z563,Z6618,Z563,Z563⟩,(R u38 Z1936 38),(R u124 (R u108 Z3081 108) 124),Z5147⟩,⟨⟨Z1151,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1151,Z1151⟩,(R u124 (R u108 Z2271 108) 124),Z3456,(R (R Z5432 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5447 u22 22) u86 86),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1179,(R (R Z7173 u16 16) u80 80),Z1179,Z1179⟩,(R u124 (R u108 Z2278 108) 124),Z3467⟩,⟨⟨(R Z191 u84 84),Z6054,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1442,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1442,Z1442⟩,(R u113 Z2515 113),Z3853⟩,⟨⟨(R Z401 u80 80),(R (R Z6328 u16 16) u80 80),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1654,(R u120 (R u103 Z2816 103) 120),(R (R Z4922 u22 22) u86 86)⟩,⟨⟨Z573,Z6658,Z573,Z573⟩,(R (R u38 Z1946 38) u46 46),(R u124 Z3089 124),(R (R Z5197 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5526,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u120 Z1247 120),(R (R Z7299 u16 16) u80 80),(R u120 Z1247 120),(R u120 Z1247 120)⟩,(R u109 Z2316 109),Z3572⟩,⟨⟨(R Z295 u102 102),Z6106,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1489 93),Z7742,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2555 113),Z3885⟩,⟨⟨Z471,Z6386,Z471,Z471⟩,(R (R Z1791 u33 33) u39 39),(R u120 Z2876 120),(R (R Z4955 u22 22) u86 86)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u103 Z2027 103),Z3259,Z5247⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5958,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,(R (R Z7421 u16 16) u80 80),Z1341,Z1341⟩,Z2382,Z3651⟩,⟨⟨(R u103 Z335 103),Z6194,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u93 Z1527 93),(R u113 Z2602 113),Z4767⟩,⟨⟨Z504,Z6470,Z504,Z504⟩,Z1834,(R u113 Z2927 113),(R (R Z5057 u20 20) u84 84)⟩,⟨⟨(R Z772 u80 80),Z6840,(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z2107 u33 33),Z3321,(R (R Z5330 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6012,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1380,(R (R Z7445 u16 16) u80 80),Z1380,Z1380⟩,(R u109 Z2424 109),Z3767⟩,⟨⟨Z366,Z6264,Z366,Z366⟩,(R u93 Z1582 93),(R u124 (R u120 Z2659 120) 124),(R (R Z4800 u22 22) u86 86)⟩,⟨⟨Z545,Z6564,Z545,Z545⟩,Z1857,(R Z3023 u60 60),(R (R Z5092 u22 22) u86 86)⟩,⟨⟨Z979,(R (R Z6940 u16 16) u80 80),Z979,Z979⟩,Z2187,Z3394,(R (R Z5377 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5457 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,(R (R Z7192 u16 16) u80 80),Z1193,Z1193⟩,(R u124 (R u108 Z2282 108) 124),Z3493⟩,⟨⟨(R u1 Z195 1),Z6070,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1451,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1451,Z1451⟩,(R u49 Z2525 49),Z3866⟩,⟨⟨(R Z405 u80 80),(R (R Z6336 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1658 u80 80),(R u120 Z2820 120),Z4927⟩,⟨⟨Z594,Z6680,Z594,Z594⟩,(R u103 Z2009 103),(R u124 (R u108 Z3095 108) 124),(R (R Z5208 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5544,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),Z7354,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2320 109),Z3596⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z6118,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u93 Z1493 93),(R Z7807 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2574,(R (R Z4736 u22 22) u86 86)⟩,⟨⟨Z478,Z6414,Z478,Z478⟩,(R u103 Z1808 103),(R u120 Z2881 120),Z4968⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z6781 u16 16) u80 80),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R u38 Z2041 38),(R u124 (R u120 Z3295 120) 124),Z5302⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5970 u16 16) u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1354,(R (R Z7425 u16 16) u80 80),Z1354,Z1354⟩,(R u45 Z2394 45),Z3710⟩,⟨⟨(R u103 Z344 103),Z6210,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u29 Z1554 29),(R u113 Z2613 113),Z4783⟩,⟨⟨Z511,Z6498,Z511,Z511⟩,(R Z1844 u44 44),(R u62 Z2952 62),Z5072⟩,⟨⟨Z883,(R Z6855 u64 64),Z883,Z883⟩,(R u109 Z2122 109),Z3333,(R (R Z5340 u20 20) u84 84)⟩⟩,⟨⟨⟨Z159,Z6024,Z159,Z159⟩,⟨Z1408,(R (R Z7453 u16 16) u80 80),Z1408,Z1408⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3794⟩,⟨⟨(R Z377 u16 16),(R (R Z6296 u16 16) u80 80),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u93 Z1592 93),(R u49 Z2682 49),(R (R Z4806 u22 22) u86 86)⟩,⟨⟨Z555,Z6586,Z555,Z555⟩,(R u108 Z1862 108),(R u124 Z3030 124),Z5103⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6951,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u108 Z2219 108),Z3417,(R (R Z5418 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5467 u22 22) u86 86),Z35,Z35⟩,⟨Z1198,Z7240,Z1198,Z1198⟩,(R u124 (R u108 Z2287 108) 124),Z3505⟩,⟨⟨(R u65 Z227 65),Z6084,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1460 u84 84),(R Z7611 u64 64),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u49 Z2529 49),Z3875⟩,⟨⟨(R u65 Z434 65),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1759 u97 97) u102 102),(R u103 Z2833 103),(R (R Z4939 u20 20) u84 84)⟩,⟨⟨(R u108 Z606 108),(R (R Z6716 u16 16) u80 80),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u103 Z2016 103),(R u109 (R u93 Z3147 93) 109),(R (R Z5212 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5657,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),(R Z7387 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2324 109),Z3618⟩,⟨⟨Z314,Z6138,Z314,Z314⟩,(R u93 Z1497 93),(R u49 Z2578 49),Z4744⟩,⟨⟨Z491,Z6434,Z491,Z491⟩,Z1819,(R u120 Z2885 120),Z4990⟩,⟨⟨(R Z719 u80 80),(R (R Z6785 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u120 (R u103 Z2062 103) 120),(R u120 Z3299 120),(R (R (R (R Z5316 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5984,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1358,(R (R Z7430 u16 16) u80 80),Z1358,Z1358⟩,(R u109 (R u103 Z2410 103) 109),Z3756⟩,⟨⟨Z353,(R (R Z6234 u16 16) u80 80),Z353,Z353⟩,(R u29 Z1564 29),(R u113 Z2617 113),(R (R Z4787 u20 20) u84 84)⟩,⟨⟨Z519,Z6538,Z519,Z519⟩,Z1848,(R u124 Z2986 124),(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R (R (R Z930 u81 81) u84 84) u86 86),(R (R Z6886 u16 16) u80 80),(R (R (R Z930 u81 81) u84 84) u86 86),(R (R (R Z930 u81 81) u84 84) u86 86)⟩,Z2156,Z3352,(R (R Z5347 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6034,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1412,(R (R Z7462 u16 16) u80 80),Z1412,Z1412⟩,(R u108 Z2473 108),Z3818⟩,⟨⟨Z383,(R (R Z6308 u16 16) u80 80),Z383,Z383⟩,Z1606,(R u62 (R u38 Z2742 38) 62),Z4831⟩,⟨⟨Z560,Z6608,Z560,Z560⟩,(R u109 (R u103 Z1911 103) 109),(R u124 Z3035 124),Z5114⟩,⟨⟨(R u93 Z1082 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2235,Z3451,(R (R Z5425 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5498 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),Z7257,(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3547⟩,⟨⟨(R u38 Z262 38),Z6094,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u93 Z1485 93),Z7691,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2551 113),Z3880⟩,⟨⟨Z455,Z6362,Z455,Z455⟩,(R (R Z1763 u97 97) u102 102),(R u120 Z2871 120),(R (R Z4951 u20 20) u84 84)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6754,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u103 Z2023 103),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z5225⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1322,Z1322⟩,(R u109 Z2356 109),Z3633⟩,⟨⟨(R u103 Z330 103),(R Z6168 u64 64),(R u103 Z330 103),(R u103 Z330 103)⟩,(R u62 (R u29 Z1504 29) 62),(R u49 Z2588 49),Z4755⟩,⟨⟨Z497,(R Z6448 u64 64),Z497,Z497⟩,Z1825,(R u49 Z2895 49),Z5005⟩,⟨⟨(R Z746 u16 16),Z6829,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u120 (R u103 Z2066 103) 120),Z3317,(R (R (R (R Z5322 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5998,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1368,(R (R Z7436 u16 16) u80 80),Z1368,Z1368⟩,(R u109 Z2420 109),Z3762⟩,⟨⟨Z359,Z6252,Z359,Z359⟩,(R u29 Z1568 29),(R (R Z2651 u20 20) u56 56),(R (R Z4793 u20 20) u84 84)⟩,⟨⟨Z539,Z6554,Z539,Z539⟩,(R u108 Z1853 108),Z3011,(R (R Z5088 u22 22) u86 86)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z6932 u16 16) u80 80),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R u108 Z2173 108),Z3373,(R (R Z5367 u20 20) u84 84)⟩⟩,⟨⟨⟨Z178,(R (R Z6042 u16 16) u80 80),Z178,Z178⟩,⟨Z1419,(R (R Z7475 u16 16) u80 80),Z1419,Z1419⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3824⟩,⟨⟨Z392,(R (R Z6316 u16 16) u80 80),Z392,Z392⟩,(R (R Z1630 u16 16) u64 64),Z2802,Z4867⟩,⟨⟨Z564,Z6620,Z564,Z564⟩,(R u38 Z1937 38),(R u124 Z3082 124),Z5182⟩,⟨⟨Z1154,Z7099,Z1154,Z1154⟩,(R u108 Z2272 108),Z3460,(R (R Z5436 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5448 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1180,Z7180,Z1180,Z1180⟩,(R u108 Z2279 108),Z3488⟩,⟨⟨(R Z192 u84 84),Z6058,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u124 Z1443 124),(R (R Z7484 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3854⟩,⟨⟨Z402,(R (R Z6330 u16 16) u80 80),Z402,Z402⟩,(R Z1655 u80 80),(R u120 Z2817 120),Z4923⟩,⟨⟨Z579,Z6660,Z579,Z579⟩,(R u103 Z2004 103),(R u124 (R u108 Z3090 108) 124),(R (R Z5198 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1248 u84 84) u86 86),(R (R Z7305 u16 16) u80 80),(R (R Z1248 u84 84) u86 86),(R (R Z1248 u84 84) u86 86)⟩,(R u109 Z2317 109),Z3581⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z6108,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u93 Z1490 93),Z7770,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2556 113),Z3886⟩,⟨⟨Z472,(R Z6398 u64 64),Z472,Z472⟩,(R u103 Z1796 103),(R u120 Z2877 120),(R (R Z4956 u22 22) u86 86)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6769,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u103 Z2028 103),Z3260,Z5258⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5960,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1347,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1347,Z1347⟩,(R u45 Z2383 45),Z3656⟩,⟨⟨(R u103 Z336 103),Z6198,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u93 Z1529 93),(R u113 Z2603 113),(R (R Z4768 u20 20) u84 84)⟩,⟨⟨Z507,Z6478,Z507,Z507⟩,Z1837,(R u113 Z2933 113),(R (R Z5058 u22 22) u86 86)⟩,⟨⟨(R Z773 u80 80),Z6842,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u109 Z2110 109),Z3323,(R (R Z5334 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6014,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1383,(R (R Z7447 u16 16) u80 80),Z1383,Z1383⟩,Z2435,Z3773⟩,⟨⟨Z369,Z6278,Z369,Z369⟩,(R u93 Z1583 93),(R u120 Z2660 120),(R (R Z4801 u22 22) u86 86)⟩,⟨⟨Z548,(R Z6568 u64 64),Z548,Z548⟩,(R u108 Z1858 108),(R u124 Z3026 124),(R (R Z5095 u22 22) u86 86)⟩,⟨⟨Z980,(R (R Z6941 u16 16) u80 80),Z980,Z980⟩,Z2189,Z3395,(R (R Z5381 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5458 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1195,(R (R Z7194 u16 16) u80 80),Z1195,Z1195⟩,(R u124 (R u108 Z2284 108) 124),Z3495⟩,⟨⟨(R u1 Z207 1),Z6072,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u124 Z1452 124),Z7570,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2526 49),Z3868⟩,⟨⟨(R u1 Z408 1),(R (R Z6340 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1712,(R u120 (R u103 Z2821 103) 120),Z4936⟩,⟨⟨(R u108 Z595 108),(R Z6688 u64 64),(R u108 Z595 108),(R u108 Z595 108)⟩,(R u103 Z2010 103),(R u124 (R u108 Z3097 108) 124),(R (R Z5209 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5588,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),Z7356,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2321 109),Z3613⟩,⟨⟨Z300,Z6122,Z300,Z300⟩,(R u93 Z1494 93),Z2575,Z4738⟩,⟨⟨Z480,Z6418,Z480,Z480⟩,(R u103 Z1809 103),(R u120 Z2882 120),Z4969⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z6782 u16 16) u80 80),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R u38 Z2043 38),(R u124 Z3296 124),(R (R (R (R Z5313 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5972 u16 16) u80 80),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1355,(R (R Z7426 u16 16) u80 80),Z1355,Z1355⟩,(R u45 Z2395 45),Z3719⟩,⟨⟨(R u103 Z345 103),Z6212,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u29 Z1555 29),(R u113 Z2614 113),(R (R (R (R Z4784 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z512,Z6502,Z512,Z512⟩,Z1845,(R u62 Z2965 62),(R (R (R (R Z5073 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u22 22),Z6857,(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,(R Z2133 u97 97),Z3337,(R (R Z5341 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6026 u64 64),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1409,(R (R Z7455 u16 16) u80 80),Z1409,Z1409⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3797⟩,⟨⟨(R Z378 u16 16),(R (R Z6298 u16 16) u80 80),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u93 Z1593 93),(R u113 Z2708 113),(R (R Z4812 u22 22) u86 86)⟩,⟨⟨Z556,Z6590,Z556,Z556⟩,(R u108 Z1864 108),(R u124 Z3031 124),Z5104⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z7053 u16 16) u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u108 Z2223 108),Z3422,(R (R Z5419 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5472 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1199,Z7248,Z1199,Z1199⟩,(R u124 (R u108 Z2288 108) 124),Z3506⟩,⟨⟨Z244,Z6086,Z244,Z244⟩,⟨(R u29 Z1468 29),Z7663,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2530 49),Z3876⟩,⟨⟨(R u65 Z441 65),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1760 u97 97) u102 102),(R u120 Z2867 120),(R (R Z4940 u20 20) u84 84)⟩,⟨⟨(R u108 Z607 108),Z6723,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u103 Z2019 103),(R u109 (R u93 Z3150 93) 109),(R (R Z5215 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5662,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R (R Z7399 u16 16) u80 80),Z1307,Z1307⟩,(R u109 Z2325 109),Z3619⟩,⟨⟨Z317,Z6146,Z317,Z317⟩,(R u93 Z1499 93),(R u49 Z2579 49),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨Z492,Z6438,Z492,Z492⟩,Z1821,(R u120 Z2886 120),Z4991⟩,⟨⟨(R Z720 u80 80),(R (R Z6787 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u103 Z2063 103),(R u124 (R u120 Z3307 120) 124),(R (R (R (R Z5317 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5988,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1359,(R (R Z7432 u16 16) u80 80),Z1359,Z1359⟩,(R u109 Z2411 109),Z3758⟩,⟨⟨Z354,(R (R Z6236 u16 16) u80 80),Z354,Z354⟩,(R u29 Z1565 29),Z2626,(R (R Z4788 u20 20) u84 84)⟩,⟨⟨Z522,Z6546,Z522,Z522⟩,(R u108 Z1849 108),(R u124 Z2987 124),(R (R Z5078 u20 20) u84 84)⟩,⟨⟨(R (R (R Z932 u81 81) u84 84) u86 86),Z6893,(R (R (R Z932 u81 81) u84 84) u86 86),(R (R (R Z932 u81 81) u84 84) u86 86)⟩,(R (R Z2158 u44 44) u46 46),Z3353,(R (R Z5352 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z6036,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1413,(R (R Z7463 u16 16) u80 80),Z1413,Z1413⟩,(R u108 Z2478 108),Z3821⟩,⟨⟨Z385,(R (R Z6310 u16 16) u80 80),Z385,Z385⟩,(R Z1627 u16 16),(R u62 (R u38 Z2751 38) 62),Z4842⟩,⟨⟨Z561,Z6612,Z561,Z561⟩,(R u109 (R u103 Z1912 103) 109),Z3044,Z5127⟩,⟨⟨(R u93 Z1083 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2241,Z3452,(R (R Z5430 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5510,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,Z7266,Z1235,Z1235⟩,(R u109 Z2313 109),Z3550⟩,⟨⟨(R Z268 u22 22),(R Z6098 u64 64),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u93 Z1486 93),Z7706,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2552 113),Z3881⟩,⟨⟨Z459,Z6366,Z459,Z459⟩,Z1765,(R u120 Z2872 120),(R (R Z4952 u22 22) u86 86)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6755,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u103 Z2024 103),(R (R Z3234 u61 61) u64 64),Z5229⟩⟩,⟨⟨⟨Z88,Z5742,Z88,Z88⟩,⟨Z1323,(R (R Z7411 u16 16) u80 80),Z1323,Z1323⟩,(R u109 Z2359 109),Z3642⟩,⟨⟨Z331,Z6170,Z331,Z331⟩,(R u29 Z1506 29),(R u49 Z2589 49),Z4756⟩,⟨⟨Z501,Z6454,Z501,Z501⟩,Z1828,(R u49 Z2902 49),Z5006⟩,⟨⟨(R Z747 u16 16),Z6831,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u120 Z2075 120),Z3318,(R (R (R (R Z5326 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6000,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1369,(R (R Z7438 u16 16) u80 80),Z1369,Z1369⟩,(R u109 Z2421 109),Z3763⟩,⟨⟨Z360,Z6254,Z360,Z360⟩,(R u29 Z1569 29),(R (R Z2652 u20 20) u60 60),(R (R Z4794 u20 20) u84 84)⟩,⟨⟨Z542,Z6556,Z542,Z542⟩,Z1854,Z3012,(R (R Z5089 u22 22) u86 86)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z6933 u16 16) u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R u108 Z2176 108),Z3375,(R (R Z5368 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z6044 u16 16) u80 80),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1425,(R (R Z7477 u16 16) u80 80),Z1425,Z1425⟩,(R u113 Z2506 113),Z3825⟩,⟨⟨Z395,(R (R Z6318 u16 16) u80 80),Z395,Z395⟩,(R (R Z1631 u16 16) u64 64),Z2805,(R (R Z4906 u22 22) u86 86)⟩,⟨⟨Z565,Z6622,Z565,Z565⟩,(R u38 Z1940 38),(R u124 (R u108 Z3084 108) 124),(R (R (R (R Z5193 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z1155,(R Z7106 u64 64),Z1155,Z1155⟩,(R u108 Z2273 108),Z3462,(R (R Z5442 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5453 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1181,(R (R Z7190 u16 16) u80 80),Z1181,Z1181⟩,(R u124 (R u108 Z2280 108) 124),Z3489⟩,⟨⟨(R Z193 u84 84),Z6062,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u124 Z1446 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2523 49),Z3855⟩,⟨⟨(R Z403 u80 80),(R (R Z6332 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1656 u80 80),(R u120 Z2818 120),Z4925⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z6664,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u103 Z2007 103),(R u124 (R u108 Z3092 108) 124),(R (R Z5201 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2318 109),Z3582⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z6110 u16 16) u80 80),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u93 Z1491 93),(R Z7775 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2557 113),Z4733⟩,⟨⟨Z475,Z6402,Z475,Z475⟩,(R u103 Z1797 103),(R u120 Z2878 120),(R (R Z4960 u22 22) u86 86)⟩,⟨⟨Z671,Z6771,Z671,Z671⟩,(R u103 Z2029 103),Z3261,Z5262⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5964,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1350,(R (R Z7423 u16 16) u80 80),Z1350,Z1350⟩,(R u45 Z2385 45),Z3672⟩,⟨⟨(R u103 Z341 103),Z6202,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u93 Z1532 93),(R u113 Z2604 113),(R (R Z4769 u22 22) u86 86)⟩,⟨⟨Z508,(R Z6492 u64 64),Z508,Z508⟩,(R Z1839 u44 44),Z2942,Z5062⟩,⟨⟨(R Z774 u80 80),Z6848,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u109 Z2115 109),Z3325,(R (R Z5335 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z6016,Z141,Z141⟩,⟨Z1394,(R (R Z7451 u16 16) u80 80),Z1394,Z1394⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3774⟩,⟨⟨Z372,(R Z6292 u64 64),Z372,Z372⟩,(R u93 Z1590 93),(R u124 (R u120 Z2665 120) 124),(R (R Z4802 u22 22) u86 86)⟩,⟨⟨Z550,Z6570,Z550,Z550⟩,(R u108 Z1859 108),(R u124 Z3028 124),(R (R Z5096 u22 22) u86 86)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z6944 u16 16) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z2209,Z3399,(R (R Z5397 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5463 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1196,(R (R Z7196 u16 16) u80 80),Z1196,Z1196⟩,(R u124 (R u108 Z2285 108) 124),Z3498⟩,⟨⟨(R u65 Z221 65),Z6078,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u124 Z1455 124),(R Z7577 u64 64),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2527 49),Z3873⟩,⟨⟨(R u1 Z420 1),(R (R Z6342 u16 16) u80 80),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u38 Z1723 38),(R u120 Z2822 120),(R (R (R (R Z4937 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R u108 Z600 108),Z6690,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u103 Z2012 103),(R u124 (R u108 Z3098 108) 124),(R (R Z5210 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5598,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),Z7371,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2322 109),Z3614⟩,⟨⟨Z306,Z6130,Z306,Z306⟩,(R u93 Z1495 93),(R u49 Z2576 49),Z4739⟩,⟨⟨Z483,Z6420,Z483,Z483⟩,(R Z1815 u97 97),(R u120 Z2883 120),Z4978⟩,⟨⟨Z714,(R (R Z6783 u16 16) u80 80),Z714,Z714⟩,(R u38 Z2045 38),(R u124 Z3297 124),(R (R (R (R Z5314 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5974,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1356,(R (R Z7428 u16 16) u80 80),Z1356,Z1356⟩,(R u45 Z2398 45),Z3722⟩,⟨⟨(R u103 Z346 103),Z6216,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u29 Z1556 29),(R u113 Z2615 113),(R (R Z4785 u20 20) u84 84)⟩,⟨⟨Z513,Z6504,Z513,Z513⟩,(R u108 Z1846 108),(R u124 Z2975 124),(R (R Z5075 u20 20) u84 84)⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R Z6862 u64 64),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z2136,Z3339,(R (R Z5342 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6028 u64 64),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1410,(R (R Z7459 u16 16) u80 80),Z1410,Z1410⟩,(R u108 Z2466 108),Z3799⟩,⟨⟨Z380,(R (R Z6302 u16 16) u80 80),Z380,Z380⟩,(R u93 Z1594 93),Z2731,Z4826⟩,⟨⟨Z557,(R Z6598 u64 64),Z557,Z557⟩,Z1867,(R u124 Z3032 124),Z5108⟩,⟨⟨(R Z988 u81 81),(R (R Z7069 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u108 Z2224 108),Z3424,(R (R Z5420 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5488 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1201,Z7249,Z1201,Z1201⟩,(R u108 Z2290 108),Z3545⟩,⟨⟨Z247,Z6090,Z247,Z247⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z7684 u64 64),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2531 49),Z3878⟩,⟨⟨(R u65 Z446 65),Z6350,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1761 u97 97) u102 102),(R u120 Z2868 120),(R (R Z4941 u20 20) u84 84)⟩,⟨⟨(R u108 Z611 108),(R (R Z6733 u16 16) u80 80),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u103 Z2021 103),(R u109 (R u93 Z3151 93) 109),(R (R Z5216 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5697,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1311,(R (R Z7403 u16 16) u80 80),Z1311,Z1311⟩,(R u109 Z2326 109),Z3620⟩,⟨⟨(R Z323 u39 39),Z6154,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u29 Z1501 29),(R u49 Z2586 49),(R (R Z4753 u22 22) u86 86)⟩,⟨⟨Z495,Z6440,Z495,Z495⟩,Z1822,(R u120 Z2889 120),Z5001⟩,⟨⟨(R Z721 u80 80),(R (R Z6791 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u120 (R u103 Z2064 103) 120),(R u124 (R u120 Z3308 120) 124),(R (R (R (R Z5320 u20 20) u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5990,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1360,(R (R (R Z7433 u16 16) u64 64) u80 80),Z1360,Z1360⟩,(R u109 Z2412 109),Z3759⟩,⟨⟨Z356,Z6238,Z356,Z356⟩,(R u29 Z1566 29),(R (R Z2649 u56 56) u60 60),(R (R Z4789 u20 20) u84 84)⟩,⟨⟨Z531,Z6548,Z531,Z531⟩,Z1851,(R u124 Z2988 124),(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z6902 u16 16) u80 80),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R (R Z2159 u44 44) u46 46),Z3357,(R (R Z5357 u20 20) u84 84)⟩⟩,⟨⟨⟨Z172,Z6038,Z172,Z172⟩,⟨Z1414,(R (R Z7466 u16 16) u80 80),Z1414,Z1414⟩,(R Z2485 u80 80),Z3822⟩,⟨⟨Z386,(R (R Z6312 u16 16) u80 80),Z386,Z386⟩,(R Z1628 u64 64),(R (R (R Z2785 u86 86) u102 102) u126 126),Z4858⟩,⟨⟨Z562,Z6614,Z562,Z562⟩,(R u38 Z1934 38),Z3051,Z5142⟩,⟨⟨Z1148,(R (R Z7080 u16 16) u80 80),Z1148,Z1148⟩,(R u108 Z2269 108),Z3454,(R (R Z5431 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 Z1236 120),(R (R Z7296 u16 16) u80 80),(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u109 Z2314 109),Z3555⟩,⟨⟨Z275,(R Z6100 u64 64),Z275,Z275⟩,⟨(R u93 Z1487 93),Z7733,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2553 113),Z3882⟩,⟨⟨Z460,Z6368,Z460,Z460⟩,(R (R Z1788 u33 33) u39 39),(R u120 Z2874 120),(R (R Z4953 u22 22) u86 86)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6756,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u103 Z2025 103),(R (R Z3235 u61 61) u64 64),Z5234⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5954,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,(R (R Z7415 u16 16) u80 80),Z1327,Z1327⟩,(R u109 Z2362 109),Z3644⟩,⟨⟨(R u103 Z333 103),Z6178,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u62 (R u29 Z1507 29) 62),(R u49 Z2590 49),Z4758⟩,⟨⟨Z502,Z6458,Z502,Z502⟩,Z1830,(R u49 Z2907 49),Z5011⟩,⟨⟨(R Z748 u16 16),Z6833,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u120 Z2076 120),Z3319,(R (R Z5327 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1370,(R (R Z7442 u16 16) u80 80),Z1370,Z1370⟩,(R u109 (R u103 Z2422 103) 109),Z3764⟩,⟨⟨Z363,Z6258,Z363,Z363⟩,(R u93 Z1580 93),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z4798 u20 20) u84 84)⟩,⟨⟨Z543,Z6558,Z543,Z543⟩,(R u108 Z1855 108),Z3016,(R (R Z5090 u22 22) u86 86)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z6934 u16 16) u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R u108 Z2177 108),Z3385,(R (R Z5372 u20 20) u84 84)⟩⟩,⟨⟨⟨Z189,Z6046,Z189,Z189⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u113 Z2508 113),Z3830⟩,⟨⟨Z398,(R (R Z6320 u16 16) u80 80),Z398,Z398⟩,(R (R Z1632 u16 16) u64 64),(R (R Z2810 u39 39) u56 56),Z4908⟩,⟨⟨Z567,(R Z6628 u64 64),Z567,Z567⟩,(R u38 Z1943 38),(R u124 (R u108 Z3086 108) 124),(R (R Z5194 u20 20) u84 84)⟩,⟨⟨Z1158,(R Z7117 u64 64),Z1158,Z1158⟩,(R u124 (R u108 Z2274 108) 124),Z3463,(R (R Z5443 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18380 ok18380)
