import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s24556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 7896017198347805163550) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 1108013062084804712) (lf 48933703852103) (lf 48933703852103)) (lf 1908841)) (node (node (lf 13490004103) (lf 810742495423397932) (lf 13490004103) (lf 13490004103)) (node (lf 34637904994343) (lf 8265060173910305767468) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510223437) (lf 1044916484390125588) (lf 6510223437) (lf 6510223437)) (lf 1990771)) (node (node (lf 783713206178758790) (lf 819740903752515612) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 123158724870216) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272279) (lf 108857020432432) (lf 15101272279) (lf 15101272279)) (lf 3195139)) (node (node (lf 14564139159) (lf 7895918118056491204636) (lf 14564139159) (lf 14564139159)) (node (lf 12953559197) (lf 747682760227078164) (lf 12953559197) (lf 12953559197)) (node (lf 8657838169) (lf 9445831973799331790956) (lf 8657838169) (lf 8657838169)) (lf 3424567))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 9298077834343338311710) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638143177) (lf 972852292208689160) (lf 15638143177) (lf 15638143177)) (lf 16040943787)) (node (node (lf 11476787339) (lf 11677491246) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 9298023799943902789678) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 9445795897723312766998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041812513980596)) (node (node (lf 1220629) (lf 100066833596470) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 10402881584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 1099008059235991600) (lf 1810643) (lf 1810643)) (lf 3391755)) (node (node (lf 1269907) (lf 7895990175650529263644) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 891802896575283236) (lf 12953575599) (lf 12953575599)) (lf 106994141370981130044981282) (lf 3162439))) (node (node (node (lf 1105927) (lf 734173611149213724) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 963865989043896366) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285802504266) (lf 1098953083654373384) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1135037413930598604)) (node (node (lf 95117487743109) (lf 963875879145463872) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 9445561718239270469668) (lf 65426915254295) (lf 65426915254295)) (lf 1024123)) (node (node (lf 14295670933) (lf 918829991159496750) (lf 14295670933) (lf 14295670933)) (node (lf 864792845495992488) (lf 1071941932593037320) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369941) (lf 1062958370958999622) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 999886538786652302) (lf 105563585773596) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 96718788228421268288241712) (lf 1153012774474874918) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7852630117) (lf 3375445))) (node (node (node (lf 11208351879) (lf 918821190502998046) (lf 11208351879) (lf 11208351879)) (node (lf 90673421184014633310388236) (lf 1135030262674980960) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449747471) (lf 6125057700878335901710) (lf 7449747471) (lf 7449747471)) (lf 7449944145)) (node (node (lf 25840603750411) (lf 14228414548) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322573477) (lf 9298167919530025418806) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 8707908128071660404772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140753999085790)) (node (node (lf 12282224791) (lf 1008911879311720512) (lf 12282224791) (lf 12282224791)) (node (lf 1466523) (lf 1071941932861472780) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 1099005860212703312) (lf 794719) (lf 794719)) (lf 3375405)) (node (node (lf 1351717) (lf 9298167905236374257692) (lf 1351717) (lf 1351717)) (node (lf 116561924391044) (lf 1062958374113345606) (lf 116561924391044) (lf 116561924391044)) (lf 7047274535) (lf 3539291)))) (node (node (node (node (lf 155659) (lf 3309943) (lf 155659) (lf 155659)) (node (lf 10847144912192639614982) (lf 100066161770526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 1108015261108060268) (lf 48933166964745) (lf 48933166964745)) (lf 128108541542600)) (node (node (lf 11342520453) (lf 864785690951942188) (lf 11342520453) (lf 11342520453)) (node (lf 25841409253391) (lf 8265105209906579554348) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430150867) (lf 8560181044298291658772) (lf 14430150867) (lf 14430150867)) (lf 16443662515)) (node (node (lf 79724123619464) (lf 10470162460) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 117661435084876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368585) (lf 118753162035248) (lf 14564368585) (lf 14564368585)) (lf 3285391)) (node (node (lf 14564139145) (lf 774711505353801756) (lf 14564139145) (lf 14564139145)) (node (lf 16980091061) (lf 1044920335634071572) (lf 16980091061) (lf 16980091061)) (lf 123709958095064) (lf 3309881))) (node (node (node (lf 2483134469) (lf 94568939913260) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 117658348077086) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296258696) (lf 828737103596027912) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 8389501029)) (node (node (lf 42333143932939) (lf 963869282075697204) (lf 42333143932939) (lf 42333143932939)) (node (lf 35737416622125) (lf 112161863598126) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443416787) (lf 828752495148138532) (lf 16443416787) (lf 16443416787)) (lf 2023543)) (node (node (lf 10182981046450943836164) (lf 117659019640918) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 171527639580724) (lf 698136016694919176) (lf 171527639580724) (lf 171527639580724)) (node (lf 1827019) (lf 1153055653616320560) (lf 1827019) (lf 1827019)) (lf 3244301)) (node (node (lf 85837127663780156267462668) (lf 7084360458003596869660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 1044925283906158628) (lf 12819292319) (lf 12819292319)) (lf 1876131) (lf 3342663))) (node (node (node (lf 4764803079) (lf 810737553593761820) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 900819992307105846) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 9003056017858387312648) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 9298226494919463764140)) (node (node (lf 112711552868493) (lf 12886237248) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579237) (lf 9298077846437966217268) (lf 31339638579237) (lf 31339638579237)) (node (lf 103366625961301253300994070) (lf 8707755005684329529380) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 114852675792889672121417788)) (node (node (lf 1237015) (lf 864790094165835828) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 698136016963354636) (lf 516139) (lf 516139)) (node (lf 8389369885) (lf 8560262136579375169606) (lf 8389369885) (lf 8389369885)) (lf 3277089)) (node (node (lf 6509813789) (lf 7822338307344378200092) (lf 6509813789) (lf 6509813789)) (node (lf 140750441922744) (lf 118757658394672) (lf 140750441922744) (lf 140750441922744)) (lf 16443580645) (lf 3539285))) (node (node (node (lf 13356032135) (lf 1008893184392585246) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 98967589650476) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920481182422974478) (lf 738668409583337486) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 7315726417)) (node (node (lf 87420906365067) (lf 1135024762163740739) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025301) (lf 7896161332227578953792) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 9445795905419894161444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135255903944894)) (node (node (lf 14429905047) (lf 13422952520) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 738675560569667598) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 1108015258624950352) (lf 778271) (lf 778271)) (lf 3522861)) (node (node (lf 99517413531813) (lf 900812295054622750) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 118757658394704) (lf 1630279) (lf 1630279)) (lf 7986798631) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 8265006123018195828766) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 666607517010395144) (lf 57729796874249) (lf 57729796874249)) (lf 128108541313192)) (node (node (lf 110512261177481) (lf 1008900885470511148) (lf 110512261177481) (lf 110512261177481)) (node (lf 91277957943850287122169870) (lf 138550008840236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 738672805482364950) (lf 14430134419) (lf 14430134419)) (lf 1108019665060905138)) (node (node (lf 1204243) (lf 810734804009386014) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 134148203872304) (lf 761931) (lf 761931)) (lf 3514795)) (node (node (lf 972878684649324680) (lf 7084324429206577840156) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9298023808193998979228) (lf 85222217875478) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 140752589652184) (lf 3506491))) (node (node (node (lf 11074084997) (lf 109960827043907) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 138549069316126) (lf 128105521160329) (lf 128105521160329)) (node (lf 614411) (lf 8560181037701221892104) (lf 614411) (lf 614411)) (lf 7315497005)) (node (node (lf 9887797112474035109892) (lf 918834384642531382) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1369129474381430828) (lf 8265105211006091182126) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16443482325) (lf 1044925280483147812) (lf 16443482325) (lf 16443482325)) (lf 1684411689229533238)) (node (node (lf 12147925139) (lf 864785696119324716) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 747682759421771784) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 9445624779629170049080) (lf 1663131) (lf 1663131)) (lf 3195157)) (node (node (lf 990895282651873428) (lf 7822239228152575868956) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564831) (lf 828753601303609382) (lf 1564831) (lf 1564831)) (lf 1990891) (lf 3490125))) (node (node (node (lf 2617434119) (lf 10469269532) (lf 2617434119) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 12886278208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906611405) (lf 7305649320498383061004) (lf 15906611405) (lf 15906611405)) (lf 7449960495)) (node (node (lf 112711552966797) (lf 963880277192015939) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638464533) (lf 123157382692916) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 1044925280483409956) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609204256988)) (node (node (lf 10256632915856606773254) (lf 1135006071808557108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564861) (lf 747682759690207244) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 9445795924111591833670) (lf 15101304989) (lf 15101304989)) (lf 3260709)) (node (node (lf 158336117375006) (lf 9298077833243826683932) (lf 158336117375006) (lf 158336117375006)) (node (lf 680003) (lf 134150821412912) (lf 680003) (lf 680003)) (lf 1941733) (lf 3178841))) (node (node (node (lf 1188989884648439812) (lf 94569275613228) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130304812884109) (lf 7896071249239915102252) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448841) (lf 9002749776382260445198) (lf 5436448841) (lf 5436448841)) (lf 8657903697)) (node (node (lf 96217938927759) (lf 16912449571) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 123158187999296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 9076861025044543668262) (lf 53332287348809) (lf 53332287348809)) (lf 70926889394241)) (node (node (lf 118208171532423) (lf 14228258900) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 891797947900542990) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 9445795934007196483672) (lf 1827031) (lf 1827031)) (lf 3506479)) (node (node (lf 125906229469349) (lf 6420241643651337650206) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 130852286480464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638257863) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 7822338308443889827870) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512009) (lf 738665111048454152) (lf 13490512009) (lf 13490512009)) (lf 16040960235)) (node (node (lf 80396297311661228071944203) (lf 864786796906020910) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105015105872015) (lf 7822284274044454305838) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610133) (lf 1098960780235505686) (lf 64327403610133) (lf 64327403610133)) (lf 139104664576181)) (node (node (lf 12013723795) (lf 1008893187614048286) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 123159664394326) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007691) (lf 1071984262045827120) (lf 1007691) (lf 1007691)) (lf 3227913)) (node (node (lf 237595) (lf 7895981168451274506268) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 1062934734277804054) (lf 4228309039) (lf 4228309039)) (lf 827427) (lf 3408193))) (node (node (node (lf 1155205) (lf 117657408553027) (lf 1155205) (lf 1155205)) (node (lf 8560118005452542083208) (lf 963864889532268588) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128656552321162) (lf 972852292208951304) (lf 128656552321162) (lf 128656552321162)) (lf 130307900154029)) (node (node (lf 112709673787531) (lf 900825483422752832) (lf 112709673787531) (lf 112709673787531)) (node (lf 7717969971) (lf 9298167915131978907694) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 1107975676205858852) (lf 1761367) (lf 1761367)) (lf 16577880247)) (node (node (lf 12147990677) (lf 11543904300) (lf 12147990677) (lf 12147990677)) (node (lf 106115288703145) (lf 85221278613512) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321741) (lf 9445795916415010439224) (lf 6510321741) (lf 6510321741)) (lf 3293463)) (node (node (lf 2080563215) (lf 9297978754052024352796) (lf 2080563215) (lf 2080563215)) (node (lf 4362543153) (lf 1062940781927301158) (lf 4362543153) (lf 4362543153)) (lf 1876069) (lf 3440975))) (node (node (node (lf 10134560903) (lf 774706001822973982) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 13691584588) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436432455) (lf 1062926485121794060) (lf 5436432455) (lf 5436432455)) (lf 7449976937)) (node (node (lf 7527046286980976582794) (lf 1008918473160097859) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025198314593337364) (lf 109963377180726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 1107975676206120996) (lf 118211661586583) (lf 118211661586583)) (lf 17249001711)) (node (node (lf 10671546515) (lf 900825488254632000) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 85221547048972) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1071975465952673872) (lf 16980353229) (lf 16980353229)) (lf 3227943)) (node (node (lf 1351843) (lf 8265105201110486532124) (lf 1351843) (lf 1351843)) (node (lf 15369576581) (lf 1062950677531951160) (lf 15369576581) (lf 15369576581)) (lf 1876133) (lf 3391835))) (node (node (node (lf 145140366778372) (lf 123156577935456) (lf 145140366778372) (lf 145140366778372)) (node (lf 1062952877763674252) (lf 7822320301741961707564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 663625) (lf 738671705970737172) (lf 663625) (lf 663625)) (lf 13577380159482921549904)) (node (node (lf 711647915559436422) (lf 92369446895644) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857884217955877012) (lf 9298077857433082495048) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054346960968) (lf 1062950674377408560) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 17248821441)) (node (node (lf 12416376981) (lf 756691609286066204) (lf 12416376981) (lf 12416376981)) (node (lf 8389107757) (lf 1062934733740933134) (lf 8389107757) (lf 8389107757)) (node (lf 6510338137) (lf 9445795942803289505896) (lf 6510338137) (lf 6510338137)) (lf 3424565)) (node (node (lf 8412526040113757855906) (lf 8264925058224903012382) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126457260597382) (lf 1062968269717995608) (lf 126457260597382) (lf 126457260597382)) (lf 16040911015) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 30239724199943) (lf 8264952079822667284510) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 1071986464089030764) (lf 57729796874311) (lf 57729796874311)) (lf 1621353597059760200)) (node (node (lf 9731907717) (lf 819749701120606252) (lf 9731907717) (lf 9731907717)) (node (lf 26941189316623) (lf 112161729380396) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223433) (lf 1098959680723877908) (lf 6510223433) (lf 6510223433)) (lf 7986913395)) (node (node (lf 79724190736521) (lf 864776900026302492) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508503) (lf 138551887888456) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384969) (lf 972886377069330480) (lf 14564384969) (lf 14564384969)) (lf 3219847)) (node (node (lf 12416360585) (lf 8264852999531353325596) (lf 12416360585) (lf 12416360585)) (node (lf 16980123837) (lf 85222083657748) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095537232) (lf 9445831974898843418734) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3178809))) (node (node (node (lf 1409359877) (lf 89620667826204) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 7896161313535881281566) (lf 128104447402149) (lf 128104447402149)) (node (lf 14564270217) (lf 1062924286098276360) (lf 14564270217) (lf 14564270217)) (lf 1071986469458493610)) (node (node (lf 13624270987) (lf 864790095440904244) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 7896107279136445759534) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509879316) (lf 747687701318516772) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1135041812513849524)) (node (node (lf 46731190509587) (lf 105564391735360) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 129752774959212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 1108015258624950320) (lf 1810635) (lf 1810635)) (lf 3490059)) (node (node (lf 1269899) (lf 8264925057125391384604) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 90165322481691) (lf 12953575583) (lf 12953575583)) (lf 1892581) (lf 3227975))) (node (node (node (lf 1006706695) (lf 92369916755996) (lf 1006706695) (lf 1006706695)) (node (lf 3154468875) (lf 1008901985317683246) (lf 3154468875) (lf 3154468875)) (node (lf 12249052440094493458444) (lf 1152996279988125704) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1135037413930598572)) (node (node (lf 112709673787525) (lf 1008911880586788928) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308953267) (lf 9298023803242437673012) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 891802891542118436) (lf 47834326425623) (lf 47834326425623)) (lf 2072701)) (node (node (lf 99516339626117) (lf 963865987433283630) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 1098963530357309448) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 1071965570347958342) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 999903581552459926) (lf 9298023790048298139676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304824) (lf 101165472088112) (lf 106115624304824) (lf 106115624304824)) (lf 7315693605) (lf 3391829))) (node (node (node (lf 13355835527) (lf 954849988058832926) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 16912810108) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449665551) (lf 738668407435853838) (lf 7449665551) (lf 7449665551)) (lf 7449944113)) (node (node (lf 2080497675) (lf 14227767363) (lf 2080497675) (lf 2080497675)) (node (lf 103916265447589) (lf 109964048269376) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 8781695104366632828964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140753999085758)) (node (node (lf 14429708439) (lf 12886081600) (lf 14429708439) (lf 14429708439)) (node (lf 1400987) (lf 1107970729880502284) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1153049056546455632) (lf 6510338079) (lf 6510338079)) (lf 3391789)) (node (node (lf 10773132750418740527108) (lf 138548935098396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125358017413252) (lf 1071965573368102982) (lf 125358017413252) (lf 125358017413252)) (lf 7449927751) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7527136360068471586846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 1108015258960576620) (lf 57729259986953) (lf 57729259986953)) (lf 128108541542568)) (node (node (lf 13490004101) (lf 918828892922937388) (lf 13490004101) (lf 13490004101)) (node (lf 34637770711055) (lf 117659287601196) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309199059) (lf 1044916484390387732) (lf 16309199059) (lf 16309199059)) (lf 16577880275)) (node (node (lf 9731948684) (lf 92369581113374) (lf 9731948684) (lf 9731948684)) (node (lf 101717107957911) (lf 123158993305676) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 127550328799280) (lf 15101272265) (lf 15101272265)) (lf 3293443)) (node (node (lf 101165137297544) (lf 864783497901375516) (lf 101165137297544) (lf 101165137297544)) (node (lf 12684992669) (lf 1062934734143586324) (lf 12684992669) (lf 12684992669)) (lf 1153045214564942040) (lf 3359035))) (node (node (node (lf 2483200005) (lf 94567664214060) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 9298122870339612098590) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 8560117987306438590472) (lf 1663051) (lf 1663051)) (lf 7315693645)) (node (node (lf 42333143932933) (lf 1008905279020490804) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719405) (lf 7896161322331974303790) (lf 3288719405) (lf 3288719405)) (node (lf 14295916693) (lf 891802890870849572) (lf 14295916693) (lf 14295916693)) (lf 65428660084791)) (node (node (lf 10182981059645083369476) (lf 1376400) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 171528109367350) (lf 698139315229851656) (lf 171528109367350) (lf 171528109367350)) (node (lf 1826971) (lf 1153056753127964720) (lf 1826971) (lf 1826971)) (lf 3260685)) (node (node (lf 121506572181645) (lf 7527082315773431414812) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 1062939682415673380) (lf 1564855) (lf 1564855)) (lf 1925351) (lf 3375437))) (node (node (node (lf 1543626759) (lf 864780749122306076) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 12215189558) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285802504204) (lf 9076861008551869251592) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1135037413527748780)) (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864371) (lf 116560312827956) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 8781541981979301953572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852565098911132447113276)) (node (node (lf 30238650327059) (lf 900818891184865332) (lf 30238650327059) (lf 30238650327059)) (node (lf 417835) (lf 698139315498287116) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 8781623065464292442182) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 6510092319) (lf 7896125283639350624284) (lf 6510092319) (lf 6510092319)) (node (lf 140750441906360) (lf 127553751547952) (lf 140750441906360) (lf 140750441906360)) (lf 1908965) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 10940039198) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 9297969755648862617644) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879407054862) (lf 7969732108252646506510) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 7315726385)) (node (node (lf 96216999387275) (lf 15033720928) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 9445831934216913190948) (lf 1777753) (lf 1777753)) (lf 2105473)) (node (node (lf 118208171532435) (lf 954875280852942924) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 747682759824424974) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1153051255569743952) (lf 15101321431) (lf 15101321431)) (lf 3359023)) (node (node (lf 95119098552453) (lf 918826693564137502) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839069255) (lf 127553751547984) (lf 5839069255) (lf 5839069255)) (lf 6912794663) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 105563719991326) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745161) (lf 8559955857719852957704) (lf 57730333745161) (lf 57730333745161)) (lf 128108407095464)) (node (node (lf 13490266249) (lf 1008900880973979692) (lf 13490266249) (lf 13490266249)) (node (lf 91277957943850287122137102) (lf 98967723868206) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1089988771796639890) (lf 7305649325995941199894) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2007157)) (node (node (lf 1543675923) (lf 819742003264143390) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 9298122900026426048596) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 140746078945328) (lf 761883) (lf 761883)) (lf 3547567)) (node (node (lf 118759605059720) (lf 7379472334386467536924) (lf 118759605059720) (lf 118759605059720)) (node (lf 4362592311) (lf 891797948437413910) (lf 4362592311) (lf 4362592311)) (lf 843877) (lf 3522875))) (node (node (node (lf 1122437) (lf 112159850332227) (lf 1122437) (lf 1122437)) (node (lf 828755251310133384) (lf 810742502201393196) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772262603) (lf 8707754990291166740488) (lf 15772262603) (lf 15772262603)) (lf 68726792233005)) (node (node (lf 9887797121270128132100) (lf 954863182198366262) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 1062939679261065252) (lf 14832803989) (lf 14832803989)) (lf 13798700558169410289718)) (node (node (lf 14295408787) (lf 900814493138354220) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719529) (lf 85221278351368) (lf 106115288719529) (lf 106115288719529)) (node (lf 999920077649821850) (lf 1044936275599687736) (lf 999920077649821850) (lf 999920077649821850)) (lf 3277077)) (node (node (lf 990895282651873420) (lf 7896026204447548293148) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 891803996086911014) (lf 1581121) (lf 1581121)) (lf 1925283) (lf 3539277))) (node (node (node (lf 4764917767) (lf 10940022812) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 963880282695057480) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 738667310071709708) (lf 14832738445) (lf 14832738445)) (lf 16040943791)) (node (node (lf 6346382602072256233604) (lf 13422362691) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864357) (lf 9298167918430513791028) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 1062939679261327396) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609204125884)) (node (node (lf 10256777031044682629126) (lf 900819990696493110) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548467) (lf 85221546786828) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 9445804931310846591046) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 158336117375004) (lf 8265096193911231774748) (lf 158336117375004) (lf 158336117375004)) (node (lf 14295867593) (lf 135250333057072) (lf 14295867593) (lf 14295867593)) (lf 15906676901) (lf 3277145))) (node (node (node (lf 1188989884648439812) (lf 95668787241006) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 846771849111306380) (lf 8265006130714777223212) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 1152999578522746894) (lf 6510223437) (lf 6510223437)) (lf 8657903665)) (node (node (lf 96217938911371) (lf 16912769148) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 9298167925027583557696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332425) (lf 9445795906519405789222) (lf 53332287332425) (lf 53332287332425)) (lf 8657838145)) (node (node (lf 118209782145159) (lf 14362476630) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074909) (lf 85221681266702) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 8781713156148537688168) (lf 14967038111) (lf 14967038111)) (lf 3522863)) (node (node (lf 99517413499013) (lf 7084324430306089467934) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 134150821412944) (lf 118210990497927) (lf 118210990497927)) (lf 15638257831) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 7896125284738862252062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906183) (lf 9445471630853560107016) (lf 128107668906183) (lf 128107668906183)) (lf 15906726091)) (node (node (lf 9597722763) (lf 1008901984982138926) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 7896071250339426730030) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327672045589) (lf 1153003976569258006) (lf 64327672045589) (lf 64327672045589)) (lf 139104664461525)) (node (node (lf 14161207443) (lf 10604380190) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 9298167937122211463254) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 614427) (lf 1099005860212703280) (lf 614427) (lf 614427)) (lf 3260681)) (node (node (lf 253979) (lf 8264916049926136627228) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 1071941933532561430) (lf 4228309023) (lf 4228309023)) (lf 942183) (lf 3506497))) (node (node (node (lf 11074183301) (lf 123156242235488) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468488) (lf 1008900885806055468) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 1044909887320621064) (lf 1679437) (lf 1679437)) (lf 139104127590605)) (node (node (lf 95118293049483) (lf 918839888039215168) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 138550143057966) (lf 12282405043) (lf 12282405043)) (node (lf 48934106587207) (lf 1153011673150652452) (lf 48934106587207) (lf 48934106587207)) (lf 16577781975)) (node (node (lf 14295474325) (lf 1135001673762045996) (lf 14295474325) (lf 14295474325)) (node (lf 12953526453) (lf 972862740790706184) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 9445831945212029468728) (lf 8389402717) (lf 8389402717)) (lf 3326231)) (node (node (lf 86441664369572064459407374) (lf 7527136358968959959068) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 70922862534705) (lf 1071947981182058534) (lf 70922862534705) (lf 70922862534705)) (lf 7315726437) (lf 3457359))) (node (node (node (lf 11208302727) (lf 810734798842003486) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 14228455508) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005703) (lf 9076861010750892507148) (lf 6376005703) (lf 6376005703)) (lf 7449976913)) (node (node (lf 7527046286980775231620) (lf 13690830915) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025196665124454420) (lf 7896161326730020814902) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 1153011673150914596) (lf 122609976533143) (lf 122609976533143)) (lf 17248936127)) (node (node (lf 12282159251) (lf 918839886764146752) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 972862741059141644) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1153040260453302352) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 1368227) (lf 117658213859356) (lf 1368227) (lf 1368227)) (node (lf 14295867525) (lf 108862053679174) (lf 14295867525) (lf 14295867525)) (lf 1892455) (lf 3440987))) (node (node (node (lf 9731907719) (lf 1376419) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763625100) (lf 109962706092076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 794705) (lf 7305649324896429572116) (lf 794705) (lf 794705)) (lf 13577380159482921353264)) (node (node (lf 783705509597364358) (lf 774704907478728732) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 116561655005256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509781) (lf 1071957873766367280) (lf 123709622509781) (lf 123709622509781)) (lf 141304157438144)) (node (node (lf 14563860629) (lf 6346391615862070296604) (lf 14563860629) (lf 14563860629)) (node (lf 8389107741) (lf 1071941932995690510) (lf 8389107741) (lf 8389107741)) (node (lf 6510321745) (lf 9445831971600308535400) (lf 6510321745) (lf 6510321745)) (lf 3522869)) (node (node (lf 8412490009117514285188) (lf 95668115193886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575462789254) (lf 1062977065811017832) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577781959) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3162487) (lf 90119) (lf 90119)) (node (lf 10846928735012479320070) (lf 98966650126366) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 1099008061853302892) (lf 44535120453641) (lf 44535120453641)) (lf 128108608430249)) (node (node (lf 92918464454789) (lf 819749694678155308) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060967) (lf 7896161321232462676012) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 1153002877057630228) (lf 1728595) (lf 1728595)) (lf 16577896691)) (node (node (lf 79724123619464) (lf 900805697045331996) (lf 79724123619464) (lf 79724123619464)) (node (lf 30239992635415) (lf 116561923440716) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622493385) (lf 1062958370958917680) (lf 123709622493385) (lf 123709622493385)) (lf 3227907)) (node (node (lf 14563844233) (lf 86871887822876) (lf 14563844233) (lf 14563844233)) (node (lf 12685058221) (lf 891797948303196180) (lf 12685058221) (lf 12685058221)) (lf 141302345490649) (lf 3211577))) (node (node (node (lf 2483101701) (lf 89620802043934) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335497) (lf 116558836432926) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638012041) (lf 1152996279987863560) (lf 15638012041) (lf 15638012041)) (lf 1941613)) (node (node (lf 7453250302387237781643) (lf 864790088998453300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 109962840309806) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564368595) (lf 7305658340891777351716) (lf 14564368595) (lf 14564368595)) (lf 1103514964915290292)) (node (node (lf 46732801187861) (lf 109962438246472) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 130852286586990) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 1153051255569743920) (lf 1810587) (lf 1810587)) (lf 3522827)) (node (node (lf 1946329101) (lf 95667980976156) (lf 1946329101) (lf 1946329101)) (node (lf 1581247) (lf 90170356006948) (lf 1581247) (lf 1581247)) (lf 1925349) (lf 3260743))) (node (node (node (lf 1543577607) (lf 774708756574732316) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 819754099502661684) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386380) (lf 8560262102494514708488) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1067481769849749676)) (node (node (lf 95118293082253) (lf 1008911876090257472) (lf 95118293082253) (lf 95118293082253)) (node (lf 8929043885775664726162) (lf 109963242962996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 7969885242734605287460) (lf 65426780905495) (lf 65426780905495)) (lf 114852675792889672658419772)) (node (node (lf 117108525670533) (lf 11678122030) (lf 117108525670533) (lf 117108525670533)) (node (lf 499739) (lf 1107970729612066824) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 1098987168514834502) (lf 8389369933) (lf 8389369933)) (lf 3359007)) (node (node (lf 999903581552459918) (lf 109961632350236) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 108862053597232) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852564517) (lf 3424597))) (node (node (node (lf 11208417415) (lf 963857187447791646) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 8264925065921484406828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920488879407054918) (lf 6789140487533087719438) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 8657952817)) (node (node (lf 3154370575) (lf 1135023662652096579) (lf 3154370575) (lf 3154370575)) (node (lf 101716973625493) (lf 8265060184905422045248) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 9003074047650059616292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140753998954686)) (node (node (lf 12282159239) (lf 963880281084444744) (lf 12282159239) (lf 12282159239)) (node (lf 855787295240175770) (lf 1153006726154289164) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778327) (lf 1071986461069115472) (lf 778327) (lf 778327)) (lf 3457325)) (node (node (lf 10773348923200854310916) (lf 783718704742776862) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125358554284164) (lf 1107994370387132486) (lf 125358554284164) (lf 125358554284164)) (lf 7449927719) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 7822284265248361283614) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333810761) (lf 1108016360619688046) (lf 57730333810761) (lf 57730333810761)) (lf 1049465172316979368)) (node (node (lf 11342585993) (lf 954857689941966892) (lf 11342585993) (lf 11342585993)) (node (lf 61026049777679) (lf 123156845821996) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 9076861015148939018260) (lf 14295916691) (lf 14295916691)) (lf 16577880243)) (node (node (lf 9731948680) (lf 774706006990356510) (lf 9731948680) (lf 9731948680)) (node (lf 135802102669491) (lf 9298167931624653324364) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008925627905638600) (lf 129749620490288) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3416479)) (node (node (lf 118757323341960) (lf 1008898685977493532) (lf 118757323341960) (lf 118757323341960)) (node (lf 16980091053) (lf 1071941933398343700) (lf 16980091053) (lf 16980091053)) (lf 140752589668572) (lf 3391803))) (node (node (node (lf 9463472261) (lf 95668451541038) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 123155906297886) (lf 128105521160357) (lf 128105521160357)) (node (lf 630859) (lf 891787498379329544) (lf 630859) (lf 630859)) (lf 8389501005)) (node (node (lf 42334217805837) (lf 12080930868) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477615) (lf 8265096203806836424750) (lf 4362477615) (lf 4362477615)) (node (lf 16443449557) (lf 90165322580004) (lf 16443449557) (lf 16443449557)) (lf 1684411689229664342)) (node (node (lf 10182981059645553156100) (lf 783720902826508332) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 171528109367348) (lf 698140414741495816) (lf 171528109367348) (lf 171528109367348)) (node (lf 1728715) (lf 891813886658396216) (lf 1728715) (lf 1728715)) (lf 3162383)) (node (node (lf 846763051944411276) (lf 98966515908636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 1071946881670430756) (lf 12819226783) (lf 12819226783)) (lf 1990887) (lf 3391821))) (node (node (node (lf 2617368583) (lf 963856087936163868) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 900825489865244736) (lf 15772016811) (lf 15772016811)) (node (lf 15906480331) (lf 9445795890026731372552) (lf 15906480331) (lf 15906480331)) (lf 1957999)) (node (node (lf 112710479093893) (lf 1135012670153392192) (lf 112710479093893) (lf 112710479093893)) (node (lf 29140480991253) (lf 8265105214304626065460) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 9445624768634053771300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304224719085)) (node (node (lf 47832446984211) (lf 918833289694380084) (lf 47832446984211) (lf 47832446984211)) (node (lf 1007659) (lf 698140415009931276) (lf 1007659) (lf 1007659)) (node (lf 15101305037) (lf 9003056051943247773766) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 6510092317) (lf 8265060165114212745244) (lf 6510092317) (lf 6510092317)) (node (lf 581699) (lf 129752774836272) (lf 581699) (lf 581699)) (lf 15638241445) (lf 3408215))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 8264961094718503436332) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879407022094) (lf 8560027918612425900046) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 8657936433)) (node (node (lf 87420906365063) (lf 15033172035) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702859460773) (lf 8265105220901695832128) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348821) (lf 1098969576328527910) (lf 53332287348821) (lf 53332287348821)) (lf 8658067553)) (node (node (lf 118209782145171) (lf 13691387980) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 85221681004558) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 8781695132953935151192) (lf 1843423) (lf 1843423)) (lf 3408175)) (node (node (lf 125905692598437) (lf 1008898686111711262) (lf 125905692598437) (lf 125905692598437)) (node (lf 6912925767) (lf 129749620490267) (lf 6912925767) (lf 6912925767)) (lf 16040927463) (lf 3195235)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 9298023791147809767454) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270279) (lf 9445408580458776805384) (lf 14564270279) (lf 14564270279)) (lf 1925227)) (node (node (lf 7379454313395251101828) (lf 11544059948) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218744414351) (lf 7379517380278345973806) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 738672807629848598) (lf 1744981) (lf 1744981)) (lf 68727329169461)) (node (node (lf 10134659219) (lf 864777999537930270) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 123159530176596) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 1153040260453302320) (lf 778323) (lf 778323)) (lf 3178761)) (node (node (lf 118759605043336) (lf 7527046286976412385308) (lf 118759605043336) (lf 118759605043336)) (node (lf 4362592303) (lf 85222218137622) (lf 4362592303) (lf 4362592303)) (lf 942181) (lf 3350935))) (node (node (node (lf 10000375941) (lf 116557896908867) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468516) (lf 900814494748966956) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980235) (lf 8781541966586139164680) (lf 13758980235) (lf 13758980235)) (lf 139104127639757)) (node (node (lf 86321394720907) (lf 1008906378532118582) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691421747) (lf 9298122879135705120814) (lf 3691421747) (lf 3691421747)) (node (lf 16443416725) (lf 1071946878650023972) (lf 16443416725) (lf 16443416725)) (lf 1684411688424226870)) (node (node (lf 117108525670547) (lf 918828891647868972) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 828747552714588168) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 8707908139066776682552) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 8117414155484147122316) (lf 8264961085922410414108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575929) (lf 91269867634726) (lf 4362575929) (lf 4362575929)) (lf 1990819) (lf 3359055))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 13423149128) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480269) (lf 76971183046668) (lf 15906480269) (lf 15906480269)) (lf 16040911023)) (node (node (lf 7526974222789667537028) (lf 954875276826345539) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325255864341) (lf 138550545711156) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 1071946878650286116) (lf 119311441649815) (lf 119311441649815)) (lf 1153060608667254972)) (node (node (lf 10256777044238822162438) (lf 918834389206007862) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 828747552983023628) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 1044953867785797712) (lf 16980353237) (lf 16980353237)) (lf 3162407)) (node (node (lf 303139) (lf 116558702215196) (lf 303139) (lf 303139)) (node (lf 13758963845) (lf 140747891277872) (lf 13758963845) (lf 13758963845)) (lf 2007269) (lf 3342681))) (node (node (node (lf 1188989884648439812) (lf 105564391891008) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062952877763674276) (lf 105564659515436) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 663629) (lf 9445624756539425865742) (lf 663629) (lf 663629)) (lf 7047094321)) (node (node (lf 96217938911367) (lf 16912449603) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 138551351017536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549287205854937160) (lf 101160438923312) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 17249050849)) (node (node (lf 7896026205551422750854) (lf 15033565280) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 972862741193359374) (lf 8389107765) (lf 8389107765)) (node (lf 1826975) (lf 9003074085033454960744) (lf 1826975) (lf 1826975)) (lf 3244337)) (node (node (lf 125906229502117) (lf 8264916051025648255006) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200129735) (lf 135250333057104) (lf 126458200129735) (lf 126458200129735)) (lf 16577847527) (lf 3260777)))) (node (node (node (node (lf 729663413244969092) (lf 3506557) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8486322021408760414342) (lf 8265060166213724373022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502125705) (lf 891787497708060680) (lf 119310502125705) (lf 119310502125705)) (lf 15906726059)) (node (node (lf 11476770955) (lf 1008901980485607470) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 8265006131814288850990) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262711230546) (lf 9445624760937472376854) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 139104664461493)) (node (node (lf 14161436819) (lf 94569275457580) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 138552827412566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 1153049056546455600) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293449)) (node (node (lf 1286299) (lf 94568469331996) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 747687708499165220) (lf 4228243487) (lf 4228243487)) (lf 843843) (lf 3522881))) (node (node (node (lf 1220741) (lf 1335440) (lf 1220741) (lf 1220741)) (node (lf 1044936279962452104) (lf 11544100908) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551710733) (lf 1062924286098538504) (lf 59928551710733) (lf 59928551710733)) (lf 139104127590573)) (node (node (lf 112710479093899) (lf 918839882200670272) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170899) (lf 9297978767246163886132) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 7305739405685070168100) (lf 65426915254343) (lf 65426915254343)) (lf 16577650871)) (node (node (lf 12147925125) (lf 864786795630952494) (lf 12147925125) (lf 12147925125)) (node (lf 12416622761) (lf 1044920334828765192) (lf 12416622761) (lf 12416622761)) (node (lf 6510321693) (lf 972886377069412422) (lf 6510321693) (lf 6510321693)) (lf 3391773)) (node (node (lf 105014031999119) (lf 7822284264148849655836) (lf 105014031999119) (lf 105014031999119)) (node (lf 8657575993) (lf 1098969578946330662) (lf 8657575993) (lf 8657575993)) (lf 7852597349) (lf 3490127))) (node (node (node (lf 13355786375) (lf 864780749256523806) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 14362673238) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747527) (lf 6051198666989325418510) (lf 7449747527) (lf 7449747527)) (lf 7449976881)) (node (node (lf 7527046286980976582788) (lf 1135019264605519939) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716973740197) (lf 116560447045686) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 8560262117887677497380) (lf 135804116066455) (lf 135804116066455)) (lf 16577847519)) (node (node (lf 14429642899) (lf 954868683783176256) (lf 14429642899) (lf 14429642899)) (node (lf 1564827) (lf 1044920335097200652) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1062977062656868432) (lf 16980353181) (lf 16980353181)) (lf 3309863)) (node (node (lf 1400995) (lf 9298122869240100470812) (lf 1400995) (lf 1400995)) (node (lf 15369674885) (lf 972886381565771846) (lf 15369674885) (lf 15369674885)) (lf 7986815079) (lf 3473755))) (node (node (node (lf 92918464454791) (lf 783720904101576748) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 9298059827641410191404) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 738671708118220820) (lf 53331750395977) (lf 53331750395977)) (lf 13577380159482652917808)) (node (node (lf 783713206245908618) (lf 783712106733486108) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 1098979471933243440) (lf 14564384981) (lf 14564384981)) (lf 3162371)) (node (node (lf 12416376969) (lf 6641539521041959993372) (lf 12416376969) (lf 12416376969)) (node (lf 12953559221) (lf 1107970730014720014) (lf 12953559221) (lf 12953559221)) (node (lf 70925010280529) (lf 9076870070726705397868) (lf 70925010280529) (lf 70925010280529)) (lf 3359031)) (node (node (lf 8412526037914533249156) (lf 7084360459103108497438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126458200121478) (lf 1071984265065775208) (lf 126458200121478) (lf 126458200121478)) (lf 16577781927) (lf 3375473))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 9297969747952281223198) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 1108015258624950299) (lf 57730333745223) (lf 57730333745223)) (lf 128108474212521)) (node (node (lf 110510650499205) (lf 864785697394393132) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026184060943) (lf 116559775957036) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 891794095449096212) (lf 5839167571) (lf 5839167571)) (lf 16443662547)) (node (node (lf 79724123619464) (lf 1008892088102420508) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633159703) (lf 9298113888429124780108) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272277) (lf 1153030364848504880) (lf 15101272277) (lf 15101272277)) (lf 3260675)) (node (node (lf 14564139157) (lf 9297870667660967264284) (lf 14564139157) (lf 14564139157)) (node (lf 12685058205) (lf 85222083919892) (lf 12685058205) (lf 12685058205)) (lf 1153045214564942040) (lf 3277113))) (node (node (node (lf 1409392645) (lf 11275624592) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 9298113863140357341214) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 7305739390291907379208) (lf 128107668906121) (lf 128107668906121)) (lf 7315742765)) (node (node (lf 1155085) (lf 918833285130903604) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 7896125293534955274286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771155) (lf 747687703466000420) (lf 134704738771155) (lf 134704738771155)) (lf 1135041811574325428)) (node (node (lf 10182836931262867980292) (lf 112161461502028) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 698134917183275016) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 1108019656671526960) (lf 1827027) (lf 1827027)) (lf 3195149)) (node (node (lf 6241361941) (lf 9297942725255005323292) (lf 6241361941) (lf 6241361941)) (node (lf 12819292335) (lf 972867689868099620) (lf 12819292335) (lf 12819292335)) (lf 1990885) (lf 3293511))) (node (node (node (lf 2617319431) (lf 783715955829489692) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 12080971828) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 8781623031379431981064) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135037413930401964)) (node (node (lf 112710479126669) (lf 12885426211) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 8560181053094384680996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 114852675792889672658288700)) (node (node (lf 7822230220957683957892) (lf 1135002773273673774) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1007677) (lf 1153006725885853704) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 1153030364848586822) (lf 6241755165) (lf 6241755165)) (lf 3244321)) (node (node (lf 4362330141) (lf 9298059818845317169180) (lf 4362330141) (lf 4362330141)) (node (lf 140750441922748) (lf 10402529328) (lf 140750441922748) (lf 140750441922748)) (lf 15906709733) (lf 3473749))) (node (node (node (lf 13355901063) (lf 1008895937332641822) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 7527082324569524437036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322848423588385046542) (lf 7305649321597894688782) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 7449747505)) (node (node (lf 9961448981879698046982) (lf 14362001475) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 112163071557696) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 9076861023945032040484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140753462083774)) (node (node (lf 14429642887) (lf 1008916277358231624) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 698140415144149006) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1099008059235991632) (lf 6376054815) (lf 6376054815)) (lf 3506477)) (node (node (lf 10773348927598900822020) (lf 864783498035593246) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125358554316932) (lf 1153030366660919366) (lf 125358554316932) (lf 125358554316932)) (lf 7986798663) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 7896071241543333707806) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852041) (lf 7305577260705321746440) (lf 48933703852041) (lf 48933703852041)) (lf 1049465172316979368)) (node (node (lf 13490069641) (lf 954857684640227372) (lf 13490069641) (lf 13490069641)) (node (lf 91277957880799342247591950) (lf 9298167914032467279916) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309215443) (lf 9445795896623801139220) (lf 16309215443) (lf 16309215443)) (lf 16309182643)) (node (node (lf 9731932296) (lf 783713206245113886) (lf 9731932296) (lf 9731932296)) (node (lf 135802505339063) (lf 138552156323916) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 130849266335792) (lf 778333) (lf 778333)) (lf 3482023)) (node (node (lf 118759605059732) (lf 11275567132) (lf 118759605059732) (lf 118759605059732)) (node (lf 16980091037) (lf 747682760361295894) (lf 16980091037) (lf 16980091037)) (lf 140752589668568) (lf 3473723))) (node (node (node (lf 10000343173) (lf 105564056191040) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 9298167906335885885470) (lf 128104447385737) (lf 128104447385737)) (node (lf 876619) (lf 7969885227341442498568) (lf 876619) (lf 876619)) (lf 8389500973)) (node (node (lf 9887652997285959254020) (lf 12080144436) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362477613) (lf 116559910174766) (lf 4362477613) (lf 4362477613)) (node (lf 14564368533) (lf 972867685371478052) (lf 14564368533) (lf 14564368533)) (lf 1684411689229664310)) (node (node (lf 10537312403) (lf 810742500590780460) (lf 10537312403) (lf 10537312403)) (node (lf 106115288719541) (lf 738675560167014408) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 8560181064089500958776) (lf 1728667) (lf 1728667)) (lf 3244303)) (node (node (lf 990878240020267148) (lf 9297969746852769595420) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564847) (lf 91269867372582) (lf 1564847) (lf 1564847)) (lf 1892515) (lf 3457357))) (node (node (node (lf 4764852231) (lf 1008895937198424092) (lf 4764852231) (lf 4764852231)) (node (lf 15771984011) (lf 1008911880922333248) (lf 15771984011) (lf 15771984011)) (node (lf 13758980237) (lf 738667307924226060) (lf 13758980237) (lf 13758980237)) (lf 909359)) (node (node (lf 112711552835717) (lf 1135012667535679552) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 117659824472116) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038389123694614) (lf 972867685371740196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304224653501)) (node (node (lf 47832447049751) (lf 12080775220) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 738675560435449868) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 9076861042636729712710) (lf 16980386013) (lf 16980386013)) (lf 3227941)) (node (node (lf 158336117096476) (lf 112160655638556) (lf 158336117096476) (lf 158336117096476)) (node (lf 614467) (lf 130852286480432) (lf 614467) (lf 614467)) (lf 16443613413) (lf 3473751))) (node (node (node (lf 145136138895364) (lf 1134993975838007326) (lf 145136138895364) (lf 145136138895364)) (node (lf 130303739076749) (lf 7822284272944942678060) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879004368910) (lf 8781388847497343172622) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 7315529777)) (node (node (lf 96216999387271) (lf 1135030259721961539) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 117660629778496) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603593) (lf 1153012772662280230) (lf 48934106603593) (lf 48934106603593)) (lf 8658067521)) (node (node (lf 100615985488007) (lf 1135019265948090444) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389140541) (lf 828747553117241358) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 9076861052532334362712) (lf 15101321375) (lf 15101321375)) (lf 3457327)) (node (node (lf 99517145063557) (lf 11275583518) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839052807) (lf 129752774836304) (lf 5839052807) (lf 5839052807)) (lf 16577798375) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 109961766567966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012103) (lf 738665108900970504) (lf 15638012103) (lf 15638012103)) (lf 7449976939)) (node (node (lf 1006739467) (lf 1135001675037114412) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 8264961095818015064110) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 9445471638550141501462) (lf 64327135158293) (lf 64327135158293)) (lf 139104664576213)) (node (node (lf 12013707411) (lf 900806796556959774) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 138552693194836) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 1062977062656868400) (lf 778315) (lf 778315)) (lf 3211529)) (node (node (lf 1269787) (lf 7822194192156302082076) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 1044920335768289302) (lf 4362592287) (lf 4362592287)) (lf 827459) (lf 3375425))) (node (node (node (lf 11074117765) (lf 117657408552995) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 918828893258481708) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772246155) (lf 9002902895471056437256) (lf 15772246155) (lf 15772246155)) (lf 139104127639725)) (node (node (lf 95117487743115) (lf 1135007172595253302) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691405331) (lf 123156980039726) (lf 3691405331) (lf 3691405331)) (node (lf 9003002018649834406036) (lf 1098968476816900132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880279)) (node (node (lf 10537312389) (lf 954857688666898476) (lf 10537312389) (lf 10537312389)) (node (lf 12416639145) (lf 891797947497889800) (lf 12416639145) (lf 12416639145)) (node (lf 6510321749) (lf 9076861034940148318264) (lf 6510321749) (lf 6510321749)) (lf 3277079)) (node (node (lf 1302559) (lf 100066027552796) (lf 1302559) (lf 1302559)) (node (lf 4362575921) (lf 1044926383417786406) (lf 4362575921) (lf 4362575921)) (lf 1089999768121016482) (lf 3408207))) (node (node (node (lf 9597689991) (lf 92369916772382) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 1008918477992099916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 891789697402585100) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 131407344877742)) (node (node (lf 7527046280383705464964) (lf 963882476215304259) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 8265006136212335362102) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 1098968476817162276) (lf 135804250415255) (lf 135804250415255)) (lf 1139544861982818492)) (node (node (lf 10256777044239291965446) (lf 12214992950) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548443) (lf 891797947766325260) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1062968266563715152) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 319523) (lf 9298113862040845713436) (lf 319523) (lf 319523)) (node (lf 14295834757) (lf 101165472284728) (lf 14295834757) (lf 14295834757)) (lf 16443547813) (lf 3359067))) (node (node (node (lf 145140366778374) (lf 109962438402120) (lf 145140366778374) (lf 145140366778374)) (node (lf 1062944631225090188) (lf 7527172396562072010796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223433) (lf 9076861011850404134926) (lf 6510223433) (lf 6510223433)) (lf 8657707057)) (node (node (lf 6420178585566483398790) (lf 711654512695427100) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002839869819446395028) (lf 112163608428616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549291054346977352) (lf 1044936275599491120) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 17249050817)) (node (node (lf 10134659209) (lf 16912613500) (lf 10134659209) (lf 10134659209)) (node (lf 4094009373) (lf 1044920335231418382) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 9076861061328427384936) (lf 1843297) (lf 1843297)) (lf 3309873)) (node (node (lf 6641602578041397330052) (lf 94568603549726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117661167575174) (lf 1044953871208480856) (lf 117661167575174) (lf 117661167575174)) (lf 16040911047) (lf 3309929)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 112160789856286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 74772159791112) (lf 128106595147913) (lf 128106595147913)) (lf 16040943819)) (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 105564793733166) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544200349672429731860) (lf 9076861016248450646038) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1135041812513980628)) (node (node (lf 7748434236364146507923) (lf 95668787085358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 138553498501216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 1071986461069115440) (lf 1827037) (lf 1827037)) (lf 3326217)) (node (node (lf 1302683) (lf 7822203199355556839452) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 90170355744804) (lf 12953575607) (lf 12953575607)) (lf 843811) (lf 3547567))) (node (node (node (lf 1351813) (lf 1179715) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 900815594260594734) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1071931485487497224) (lf 59928820162573) (lf 59928820162573)) (lf 139104127393965)) (node (node (lf 86321394720901) (lf 954868679756505152) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308936883) (lf 7527136372163099492404) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 828752496758816804) (lf 48934106488855) (lf 48934106488855)) (lf 1112522164304265398)) (node (node (lf 14295408773) (lf 900815592649981998) (lf 14295408773) (lf 14295408773)) (node (lf 12953526441) (lf 1062934733338279944) (lf 12953526441) (lf 12953526441)) (node (lf 6241820749) (lf 1044943972181082182) (lf 6241820749) (lf 6241820749)) (lf 3473693)) (node (node (lf 855771350710796430) (lf 7896071240443822080028) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8657575985) (lf 1107976778201088038) (lf 8657575985) (lf 8657575985)) (lf 7047258149) (lf 3539279))) (node (node (node (lf 10134610055) (lf 864777994370547742) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651620) (lf 15033761888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436399631) (lf 6051207674188580175886) (lf 5436399631) (lf 5436399631)) (lf 8657952873)) (node (node (lf 1171471) (lf 1008922871206674499) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 123157516910646) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 8707836070477622345764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577847487)) (node (node (lf 10671546503) (lf 963875883037933632) (lf 10671546503) (lf 10671546503)) (node (lf 1466539) (lf 1062934733606715404) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1071984262045827152) (lf 6510338135) (lf 6510338135)) (lf 3326247)) (node (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 125358554317000) (lf 1044943975603830854) (lf 125358554317000) (lf 125358554317000)) (lf 7047274567) (lf 3490139))) (node (node (node (lf 11342520455) (lf 810742501865848876) (lf 11342520455) (lf 11342520455)) (node (lf 26941189349415) (lf 7822338316140471222316) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448841) (lf 9445471637450629873684) (lf 5436448841) (lf 5436448841)) (lf 13577380158383141290032)) (node (node (lf 783713206245908614) (lf 810733704497758236) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339772698647) (lf 9298122893429356281928) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 1153022668266995760) (lf 123709622509769) (lf 123709622509769)) (lf 3187075)) (node (node (lf 14563860617) (lf 7526983236581629083676) (lf 14563860617) (lf 14563860617)) (node (lf 12953559213) (lf 738675560972320788) (lf 12953559213) (lf 12953559213)) (node (lf 6510288977) (lf 9076897092324469669996) (lf 6510288977) (lf 6510288977)) (lf 3408183)) (node (node (lf 8412526040113556504708) (lf 7527082316872943042590) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1099005862830047336) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p24556 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1242c78cd50bc60ee403b871f0e3a1e543f187a90eee0fc415884b9097a118c32e866504a633646348cd319b61afc14c82950b621a3432186cf8d9e0d922c7cc190092076c14e80770e3e1e543d48c1900920f34086858f07e2179c66c8ec50d6e25ca2c7cccf097a336436c86dd0b1e336c2c089749d8b194c2db44e788323912272c4e50a4e139a761c0691bd9201634285d50b6d1ace2ea84ad1c8d1a0e402868319ae1acc1ff8413199e3afe2568da08d67201439a85dd1d7e1acc2ca86030fee1f8c38e8ec1808a000e0aa800300e91a0e2ee86830d663afe25c84c50982330c66780691d7b17fc20a83fa9d770c1c7544eb9804a00846294eb7879a0fc40a98e9b0f493ad62f384c507e13ace74480490fee01d4758c7e30e390c8e2fd805d07f50c86190835906453abe02581b902a53ab62e4860e9c4f07547134eab8d3e0afc3254ea983ae3a82404c3a51b1d1ab640485950d593a9e26a83fa9d4b075c1038ea39cb601d2750c5e100a2082274fc1551d3b1d6c74dc7fb0e6d0bee03183f885ef0bec1a982f69d33152c74bc56b0b111f2e03487ca9d2b058c2b984e29d2704ec2ab84b69d23134c1fa4e8f8a3e0eac37246a783b200dc0fb46a38d2a2752282c54b0a0a1622325c6a70b4e1a8a323c64b0b4a191a746c81b0ecb200c3b24e8b8ada16223b4c79f0ed13a262ef86029d0f09041484e858bb207fa741c4ab0a6520561488815102e1db2740c09b01a50c3e34286a081af026c06b854d1ce239aa186c30f061a0d9273fc3a9075a087a73ec3a7063507960ea802904ba079273dc09b01f503de04d80f69cf3026c06b4e779b860d9434682c49ceb1a143524d0f9a1a343c32c8d0a9c7b0d3c71e88129b73067c6dc85329ce7152c2a683e68b23164428f858e8f270d3c3cf87928f0320343c041b3833a06ca738c56f0b1139be04d80d49cdb068c0ce80d49cd7026c07c4e6983ba091c00e4e679ca201da732c3010411398e141893c9cc30e841e14e5f83b617e42db4e5d83ae0c1c03782091cb7367c38a44d1823613442494e59884a182272bc0730e9b1d3440887168eeb201c3ba4e559b3e1fc2729c0731ca31e84727c80f0e29393600a801901f1392e24e8e4990321f1640687c49b2f1b046cb4e478846391601983e49c8710843044e418bda182a71fc47b131938f6410878a9c770e541e04e3986de1b1271bc80f0f4138d60ea81e48d8b1b043624e338372242a718c2a10cad38be10786569c5b1b041ba86c49c5717b43044e298cae09141b246878d0e14ca713c2d10b7e00ac0f34e2586521d544078782888710b429c844281bb15d41d886e681b3036400780dc9b470ea46d14e238d361a5c2db4e1d86f218cc36441c3833e070a288c6d50c32385a225c56d1c39111622285110895388629b84f30b05387e2a2862d1b2d387637c8e1b874a1b9a70cc5590da9385e36986d50d0a173c2db43cb83b200c42eb82e7045607f21e4c3cb06a20f2270ac03d07c11c0e00587030e01384e30f84389bcb019c26e8de49c23172c1ef4e0f8b9a088c30647f583b60c44113821c896316fc0f244a9895212c42994709863237da37fc7830f0e1bfc38488050fea383635985950c05382e34283150d7d382616183649c03154c22b47859bf21e12003c007000238041944e078ff61e1a702c1d9007e0072701c2e105da0d92700c12b0e621e126ffc4171be937f62e8845107cd1cc6408873096f72dec2994dfb8bb200fc1f14df990221d326fbc6850d7d37d62f883f8814b068c05247d38ff61f4a6f9c1eb003937c600c81749bdf087c2fc85fd0dd137b62ff83f89bd717f410e4de983b6087a3a0c5510e8105161c581b0826b051409a801c9bcf04cc09f801c8363155c0d84de58bf60ff26f1c33f1b8d37862ff83fc9bab06746ea4ddf83b617fc10f4ddd87020f1a394c8070e51376e1c183c69ba706746e94dd98ec21ed641087b48e671fec399477b8d0a1a7a389c7130ef51f2e2ff821c8f7720843e5473d8e7a1f9a387c70f0f751d8e40b87629baf1f2c41088129b9b06746e64dd58ab6374e1c081b29ba30dfc6e040d18ab603426e6c55d1b99373e0cf81a301f137361c781b29b9718643214dc9848a0a8a309c5ef0c11184630885a30c251ffe388881c8e1b2054317870d0ffe19fa400c70f100136d61bb8db49b8f0dfc1e14dc5867e0f0a6c7c33b1b1d370e0ee81df06c937061228278854f037c1534dbf871a18fc36b4da78d82369a6d5c3931b551cf640b873c9b7b36bc1e04dbb83d20e141394a7d86de0dac53e4db98236070a265c487099536566ca867e9b6f18bc1314db58a9218bc3644db3857636c24e3c36f06da271a6d8c245070a0d926d7cd930f3136b61c381391b0d0d2e072891686130a441a583089b570ad41844da9866e064a6d3c5490d8d36960a081949b47067c0b081c29b4317541f24d9f901e1d5207ec0fd002603fa3cec7130f391dce38987728edf200c3b7476b90421daa6cec1150039366e0cf81c49b3307bc11c4d978cf61b246cac7ff1b27205c40a474590421d126c8c51108d50ce619c8d8f86fa0f0a6c6c245070a09d2068c19d01a21d061c581b28e231c443a04d8b927202b44b641b1833a04ec0d84d898b6216ac0cf81c302c6058435f4d87833a06c26c2c093032919f6156864f0cf9) (q (ReplayFast.packedGroup 6 0x185436c8ed719a53c1e7838cc29e1717ac76c4f079e0e064a2ccc5eb0b323c22783c041197e325460c8ee500ea1c743f1875d1e123c1c6534f0985fe1fd2783cc95174a0184634810d0372245c2ba81c086730e9419c4f058f42203c3e884f48d571aac0a84f038be2107c1fc4ef183b61f2a755c0551d5507160e28ef118311e8e25c84bd19b21cbe2f78df68013013c1e684bf03720fc475b87a30012201c39780e69e0306e476245998b320fc277fc557035d3bf63058efb8b4a195a77ac90512b20e040d64a49997e32b41dc8a491dea293277cc149174a31a40df81b912353bc677880931def02344b44ef5873e0c6c1a983c29de32954775c08f12553b9e2f982290fdb10943f64edb901e1cd2763c2ff0411113e01c844e9d573b542cc829983ae0a6235ac30105fe1ad466c4ea78d1a0d92357c11302a91aae0db8e6a8ccb17c420d8ea68ca316bc00e430b86160d922f3c27d01f517061e683071d6a1fd42cccec70f4d114e2e38039082e113e22a83e2852b114c2278532843f172c14a41c599a2087c0e2459780923b522cac5950b261aba10fc5b9043e17c414a421f8b32164c6618049043e17cc2f685ef194e335476d8ee500e61c743f1875d1da6081a10fc21f0b823b6a10fccc30b2e16e42e0821f194e01242dc8cad0bce01cc00f8eb908aa19941f145e78b32164c38e87e30eba081c13e86aa843f076c32881db199e330c024806d043d17062dc8e428b2f37fc66985c119ae16e45d28cc30b2e16b42f78edb084212b446383e51c221a7c3528c7d007215641c48c53036a06944e245978092334c2e08cd70b72165c2c985e7199e000438f87950f523b5466c86850b2e164c38f871d0f2a1f8c3d4875d07e23b7c25c84bf1dd6329a2f3c04900da2e947728421095a231c03983e51c2231f438f80390f2a314c3d483f1097214342a681af034a043c48240038bce000a733c1db043939962f884170fdb172c307400380920f3425f83f10f421e9440787fb0e2a1cdc00141c599a237fc0e246ab850a185466a42998bd2399203ccef505321b34138826b1d5601de1d78364800301dc00080788ca332fc11386178626087214ac4170c1107166688295038a329a30ac6190cad071666185eb00920f340e28cbf0c2a008c7728c7d199e399c25f8ee68c2b17ac0eb8049079a01cc38b871f0e3a20443ca87e30fda1ea43ae83f10fea081c13e861719b21aac2d086150ca23354340c5ed0cad185e2f581d7040e09f41e68680838b330c2f58049079a3b6464a8617003e008c75c8ee518fa3b6c08a85ef00ee1c7c38e87950fc61ea43ae83f11dbe1fd425c85b505fa05d400e83b10136071230bc5eb03ae01241e680730e2e1c7c38e88110f2a1f8c3f687a90eba1fd4103830104fa3bc214accd10be6185c2e38295197e089c305429599a217cc0ed8cc30092185c2e3806d1dee333c10fc0770e3e1e543d48ef9043a087c14a86089df33b5466c85f3079a171c18c8c95097e0fc42f18cd50c32390410686569def33442f986170b8e390a77ac2990d9a09146dd864a9de70ee41954ef199b21a062f78edf0b621a042d086511ddf195c66a4eed8d0a1b3434f4eeb8d7e0c6464a461799a237fc30b4ee782f23252769c28519591ad626e8c948d6309341b2459b8d6a166c35848f183ae17a418382088c2f334c6688cc30c2e3b4a463c03d1dc51fd60eb85eb0411189e2f987f48c2f012477280730e3e1e543d483cd0c2e329c7738cd91d6a325431385f30fea32fc0248ee500e61c743f1878905fa1dde775832a8c4f185c65385f300923b94039871f0f2a1ea41e68ee719b23ad464a87f5197e076c10f827d195a012477280730e3a1f8c3bb866d19b61c7c3ca87a9079a179c1f887890e2e20443f683b906560ac435586270c5e168447886f7118d3bae1dc8cac9dcf32b43368ee719b53ba636c8cd49dcf1b6432e8cd48c2f012477280730e3a1f8c3ae871f0f2a1ea41e681d70bd6185c66c8eb5041232541808181197d3b9600f80231dc9185e2f581d7009201dc38e86170fc60bf43ae82089dcb31f425785cb1dc710841f246178bde185a76cc1d705fe082476c87549dc30a0c1034edf879a075c2f5820907e20bf425c86be9dbb12fc733ce6707e1185e2f581d7079a1c5c38f871d10221e543f187ed0f521d741f88207097209f430b4edb9986333c0248cd91cce3b5276cc80f0e2a01da769ccc319a63b4c65385eb03ae333c02480770e3e1c743ca87e30f521d7476a820719b232b41428cd50db23b5e3368cda8c2f1afc2d886810cae168430b8cd48dbf333c06f846301ca335436c86df19b616440e2858112313b4e6678cc303b617cc76982270fea087464a8313097e139452e4ed38be6076c6678cc3009201b465f80770e3e1e543d48ed519b23b5c64a8319043e32b4769810d0cba0a7466a4ed78292064a76ac3cd0bce12f41f84ed38be6076c18c821d043e0a544b44ed183ae1d54103827d01fa3b3e1d8857503853b363fb86029c4b0bfc16a8e251d513afe0068ebe9d971c5403a4ec983ae0bfc0a88e9d04113b1e3f1875c9d8b06240c18ccf18fa12fc0898eb68dbb16ec30141c5974a15d40e2466587fe01da2c7c285040d0a6636686430b621a7a14ac211041a10a42e58cad183209f41ff8ba5082e10846618ccf079a) (ReplayFast.packedGroup 6 0x242e01e801c80f3000c209800109721a0c66180690006104c5d2871f0f2a1f543fc83131bbe334466c85dd0c061b7427a85b90b7a19cc669849500f10c4e40587f900060bf41898cd90bba38323c4cc1902aa181425c86831986000c2098601197e08f43c48c9509ba33644858ef1194e1ad4524490b800612e43418cc3197e1e2464a84dd19b2177420982fd121529262ee890b8dfe3bca3c4c0030826011477384b90d06330c001841303b61f2c00082fd0e3a1f8c3c48ef28d07000c20983cd0bbe012452483f08c0b000c60c81550826242c3418e5d1dca3ba464a8ed1194e18143aa880f0e2a393c0bc8c7c9da3076c7684ee99dca000c2098ee9194e181414dc29b0ea9181600185e11e0218141fe4ee983b61f2c1898cd90982297272ec90b0006180411b8de180d23782727c02300e901e666b807919b51a0e4858003183205543008cbf047a3c1c3418f0d19291a0e01e80030826397465381db0f963ba417e8cd90002393c3414e5d808a000c2098e5c9dd317ec7744f0792163c1c786c0670006198c66a8f0b8bee0ff2783c15509d60642773cca71cbb178476c490b9832055466180490006104c5248ed50b291cd625f83f08c0b17fc2fb8ca719aa163e0eb858e843b17dc1fd4155843a333c3028c1912163b9c25c84d309aa336464a8ee5030e31f401181130006177472e806f194e1c540ed87cb101e0bf439a81549dcf30646678ee707fe242c0c38c7d0046181410e8ee51e0e325403383f69e0f01bc38e87e30eba3c041fd85db0bf617fc66c8e5d194d3c06001806900c6329c5d18c6892173b9c1ff821d199e181465f890b09a6135466c8c950606292c7618320921732fc0018ee707fe08746678605121631f4780806707f617dc3318cd49e0332fc64a8f0107f617ec2ff8cd906420c0c5254f01800601a475f8ca71c4a335a485cee707fe08746678605095e00f41f2817b0b460fec031890a9dcf333c3028ee704393b960238ee503b6329a773cee7199d3ba603483fc9dcf105452a4ee5808e01146538c951da30c443e54ba38bc20022390c06307f90876667821d19851c062de8e888c2f17f430b421d98320124001840b0bbe0f343028ba314920fc42b28ee50e2e1c7c38e871510221e543f1880f0e021fe4405875d043a329c0eb820700120a1413f8c691dce32fc0c3818118fa325476880230226043c00580a7086211ac04c87b7102e1c82773c2990b2b334466c421d83b6000c1e68cd119b23ad47448663192a335403285f90b2a0bf410e4ee58006102c0004cd1800619cc3318ee919b518160018601047a18140c08c948c0b181420a8cd09da7173c30c86cd0c81334630283ff183201140018601047a08dc66183cd0bbe292475a83f119b212e42fe83131da5181660c80030c0208f411b860505fa33440228003079a177c2058a491d6a0fc466c84b90bfa3b4e6fb8cd70b7a061c63e80231d652926001840b14911816022818718fa008c0898ed3198601a42ff83fb09721812769c00308160cdc56c4cd19d86330a001ccd1043e000a332c0670cc93aae03384dd07f5396e2f8805d07f1082e3f187888007330c0018cd11cb63b9466784091d56306465382310fda075c02a85eb0bda17bc0be818319aa336464a8c7d097a044c18381550e6e1fec3ad8ed304151cb6407872c9dcb06246568cd1183201247728ee70bb617cc2f68ca719aa075c14282071df31d54407871500dd3a7e02481131d3d3bbe00c81009d3f0c1c2628e9f0fe9396e6618cbf1cb6329c6688cad00aa3b9c2f78cd906023b7414c4ee780060ffc6688ee18b961822463c5cb118d3b7e2b6858c9dbb1d5440787831de53aae0018cd108123b9c60c4e5b99a2172c72d48c7895e231a72dccd100060ffc3d1c5f30c111e2e410878b069d18160aa806f0e6e1fec38d400399a2000c10fc5f1043d07160eb82830002396c1024003838a334466186050006016c653805700b201046348c950bd63c02001ccd100060712004c1d71dc1000e6618003194e17ac60c8605079a0104004805f030205940bc8c69199e31f401180710e3e1e543d487d51daa118c1f88cd919aa1e8c66b86d90932336c2c084f88013330c0018ca71832010464a80091832330c2f583cd1dba333a524c7a10537203c38a800080133b94004807481c710843074009992a0f3438f87950f523ad466c85ef0bd61c743f1875d03ae081c76f8cad04fa0a142d88eee80071814020801700ca01846618c95183231a40718ccf044e17cc086800305fa086413e80090bc6335414d8ef88007325463481b9174a000c66c83130432244c1d681be81c7089c2f98ee5030e31f4089807101c612e42628cd906261b7e35f85a70c151816302805b00b2020403f8ca7197e325417f8a488b3312fc2cc459f8b8e054e30c864481c71c5440787350e3e1e543d4871710221c041e683f102a6167c071800a8c0b330c020860500ca017c6538cbf183231a47838ccf1d5633642f581d700021c743f1875d040e043436f4f078bd63b94752828319593b5e2d886568b330f342cc460599863c1c65f8605192a010460c8f0b194e0184485cc9518d206e45d28cad021a0ee44858923074606fa302c605192a306465f83cd00823c2c0008ca70e3e083c3ca8cad0f523ad466c8421199e12fc1f885e319aa))) (q (ReplayFast.packedGroup 6 0x1641fb817f18a2117c3958c630afe0ee44b3895918d31be42c84c51864a32ac66283b90afe25644b386f9079102c6001805907ee02c23a4c56f1b3502c6192823502fe05dc2e583e3087602c4200872b88be31aa058ccab18ce331463d83b90afe02c4628844f03a719bc66440b1812e069401380b103a61d243954c538aa206ba5d2cba51833117c22e8c6e974b319c529c4611995205e40b8cc508063372410c5f90435002e399800a902f10342008cc6902317fc1fd480f8be20fea070c0e10e05055e0258156901b014c75b480b8bc23b22403c0471d49200e2058eb28ff71b0470f473b833e1cea2ccc0550b311fd60ed8dee8fdf0de46db47eb80862e8a3f4c0470011170602a85c08fc70f3475a47e180aa3c22258c1d509611f7e3608e1c888711cc22147dd8b96390a365c6c10d95078e0ea81e283cf07540f341a9833206a23edc3271b5506ee0cd81ba840b075c10243f1879a0fc2103c1d7040d1e7e3608db48d8f1b0436346c98d821b2204cc79f01311d0e3cf87428f1f1fac3c747078fd61c1a3dec7eb0fd11ec63f587bc8f2b1fac3d8471f8f2a1c7a385c7e30e151ebe40187ae8ef320343bc478d902e1e32391c8170e451eb640b87ac8f2320843c8477d90421df23a4c7fb0e911d1e40387468e4f204439346fd901e1bf22d0c7ef0b4114763f0851c8fb31f6c28e47d78fba14723c8c7d70a391e3e3ef851c8f1b1f6428e434f8f220d3a392c78f069d1c8e3c6834e81331c9404c47078e460262005c70700151c16382800a8dfb1bf4005470b8e16002a3c4c5b10c851d7e0ce8efe8e83154473844fb89f63a6239cc0550fe9165e20485968e3b076474241e58b86079235ac3a11b8d189e2f98e0e8c0b06743a0411f8342047a128c1dd04a1086e0ed821a8433076c10c41ad833a06b20d7c19d035d06d60ce81b483ff07640ff41fd83b207f20fcc1d903f107ee0ec81fa842f076c10b42c583be0b120fbc1d903ed07060cf81c0837f067c0df459b86f6369a191c0650f1109ee2fd8eaa8417019431340ff80d2377a027c5591b7d001e0d289088007001c661860500aa329c19180790006013c63480590416024c04780ff053a33543318cac81ff076c07f8161042d082e03c8003000e330c3028055194e0c8c0bf8ccf080e00cc0ed804f18d20164105808d04f605740b4801d01d6085a105c079064605f465f8059000e330c302804f18d20154653800302ee05fc6678407006632b41dc81db0e3a082c04d832b82b2007213dc3ef14a5082e03c832302fa32fc1dc8003000e330c0bf8ccf080e05dc302804f18d20164735871c800f2e9403c832300b237b403c8323000e05f465f40078416329c5d28079064601641fb86b5064601e40bb8c7d174a01641fb815d07f2168c2d784db0066139c1f1801d086a001a105cca7174a01e4191805907ee1ad425c8de519b20a643af87951016166a0abc1b90772055c195820b0e7109de13b835504f51dde090818e86470c8c03c8c950eee014c661805b0bfe0fe45d2c41900f11dde60c83228eab10641fc4323992a329c3aa80510c0a01e420c8777199e01e4028860500ba000c191818318fa2e9402881d70d5e3a747504ba5860e33642fd83f88eef01443028cad00f2000c3318ba519a90c8e19180788eab32546538cbf05fe000c7548755101e1e0c3bb4323897213041918cd89833306403c87cb0c09306603c80931dd52e9620e8a4980ba1fe62fb83f88f9701746f647c38bba1f0c75d47a7883a134c19147378c321902227c5d1089d1bfe1d38db28dbb016c11286168cbf1e543af46058e6e000c66185df079a01e43e58ccf080e060c0bb8cbf192a12fc1f887a70fc61d743028313194d181603c87370f96333c6618177192a12fc00184070bbe0f341f887a70fc61fdc0c18cbf03b632b41dc86ff19b2000c20385df1d121c0436e86050b72335c66985f5096a3bb432f47cb80f2061439b47a1886a115a39bc00319861fe42038a49194e1f2c63e85df079a01e40be8c95097e3b141f880330f421e9440787fb0fa21cdc27a84f70d5e125424c81cb060e335c66c85d50d0a0f94352808f0676258a3fcc0790ff2333a524c7cb18fa000c661807900b6089430b8cd91492333c20384bd1daa1e8440787d109ea125424c8cd70baa00cc1f2817d011e13944b94a4980f21fe60c487cb99861f2c3fc8003199e101c52a8eeb00f11fe603c808d1b0a333c001840712d11f2e65f8c7d00f21acc66b82f705aa291c03c808d129d1f0e72a86028f13076c18c8dea8f0f1fec3c3832a8dff177c18184c50dfe0caa39dc1db1cfe06fa39ac20d1cf51c7663e8ba518a6069477a461783b6185a356c5fb1d211a1e40b87c28cbf336c32f8cd489530f3439a4007974a125400382d50952335a341c6870a66046c249463589663a0a302c03d0006180c36e85b90b7a334c66b8685096a20141f386350d3d01e603c8cac8b2b16f4301420983ae0822189c1d70bc23b1a0aac38906c901e660c81550c0a1e2403c8595192a000c20984b90d06330c1898ca709ba336400080030bc21c7c38e87950fc61fe435686028b2b000c25c868319860c4c65384130002000c38e87e30eba3aec2ca43138006104c0ed87cb1da20bf41898c950f2a1c7c39d8ec080f31e2460c81550c0a000c3008079046d) (q (ReplayFast.packedGroup 6 0x2c2008d68801735bc00583cb1a9e0c4c1158d7719ce016469181570b2616e42e28d7f084a176c665881707ca323467884950056015406b81e30e961d446cf8733001204b463b81a5197e026c62d40d79ade094c12b8c5b1ad2117c2bf8c7701ae259a0abc22b1aee339c32f8ce71a460b1c0bb817d191a34dc01583b902ae079a32fc4251296176e02c8cdf046205dc69b82d1191908ae67385df080e16fc0be8d370c061fcc6fc8e2704550c4e0058d6f0bb635dc018865f01260c4a32fc0591dd602522edc3cb1a9e08bc2e68d6908ba39046be43cb801635bc20c8059062637d46bb43139ad210344b4422b82ee32320abc7850659002e1898d4f00ba002c2ed83cb07f1002e1898d4f001612e420c8cc88017327c0058c770096348c32f8cf10506081c3ad8e9b0456348c0c18d3705fe055a32fc3131a9e106418987cb1a9d0c4e00580f6845731c464640f798ee014e22f8d688017002c62d802d193e35bc02b8053012a0ffc1158cf100a210646a784bf0bd60fc43d4865f0fc234dc0c18c8d022620340db80f704fa081a115c05700a61c240058c5b005a025411584251aed08ae6be86631a45014e0058c5b193e35bc1158ce706260ffc37f8cf1045235dc2df84191a9e014c25f85df122e0fc237fc3ff0dfe014404d8057097e17ac1f887a90cbe32f2189cd6f193e002c62d80571a460c4c69b82311aee1c146a784e5080e1cd625f89648e0b198c6d545e7897e10041f8431380ae00b464f822b01360c4c3c18d9f0eee1c146bb822919e201442f382048e0b0c9402b8d230c0208d439a87048eef015c69182fd05fe33c440b88210d5635da189c31305fa1ddc17f8d77045233c23bbc32500ae348c30082350e0b2084355c6631af90c4e7798d228457026c02b822b044208bc69b8cf11aee014418982ff0eb63a6c70281110d55002e64f8d23001631dc1e587050eee08ac110822f1a6e33c46bb805106260bfc76e4777814e348c673827704ae24e2382c057006602521e5c3cb0dff10646a743cb9ade327c04983e9097e139449442178cea35a2005c00b07961bfc04980df1a4602040c18217037e34dc1dc8cf1075a0e8c73146ff8126323469180df014e020410b81bf034a33c41a883ad050606b447e43cb8016327c0498e32815f17cc2e68e67043607f437f81fa804f17640fe400b9a46037c0538c9f1ade002c646802f030634dc1dc81b9015e2454013837f07860d6c13c40279a46327c0dc83b9122a009c67383a51b1e1c72057c1bf038233441d1857312b22584278895e804f037c05381e104ae09dc4988ba51219002e6918097193e012c0538113004e1ddc0d2800b19ce09dc0ea8257105602bc094c7290e09002e64f81131ade08ac01883cb012a35fc02e84991a9e139409483cd097e20dc0054dab8ff235f26d3ce5b1a9d338e02e8f0299af1acc0c2817f19ad337e01984250129335e64f8c8d1c4a35fa663c139070e156c6c34cc58cea348a661c0471c9d32fe2f580551b3e32f62f38206994b25cc4ba8c9589da25c2410c29d0bf237a2384c29d1041054608981508953014c254461d8bfa1c22135c33507850276135861d0139324e33a86611969093612685b698fb12d41f34c7b8b56190204ec09d04a1317e2f68c6c816302c462f8eea98e3044c7574c6d8b8e182a635c3ab06c9319676a84bd18c9319e2a786d098c30d540d94c5f812602c2628c3b1149b15d46cd49538fa613e248bce370fe23a2239dc6191009130625783e483a732bc2608cb88163000c05881d3011a1cec3088c6c8e7719d463141d383a625a2058cc5f031233240e98cbf005a02c439d8917011a31846498cbd195606e452649178312000c40b845f192632f465281b905fe245c6288952842f06fc1d483ad042d1cee001818503121cec630c45f0005202e1c08d868e77324c6638c7b197a012c08981b91016329402d873b011a32ac526c3b913d229345d2c3a3037d1cee48b873b0bf22e9262fccc918c2319c0588c5f18d612fc63881d30c2202344b24c719992074c058800318c2317c6368cd718d5318666481d3016231840468a5498cb1e943e984f698c3000c66f81b9198a334448b4c51875206fa0e9c0b10006074c62f8c51192a319c60c8c5d8b9638aa628c05d101e204463e8c6d18c206140c486b318ba31947128c70902f08a402d809483a732fc22780031992205c0c281d294a7076c00e4817999232fc01680b10006205c62885cb07ca141c2e58cdf1986023430785ed14a5330e0dc8cc319c315d40e04cdf88be324a628ccc9197e31440014817999202c4001818f102e3376118861099b7156c0d74cd98a52162266bcc6700a612fc2ef83f10f4a33563e98cd38afe13da668c56f0381333e0898027012e1c0a65fccbf021625a2662c96708be15fc6624ccb896a3682664c05d07ed294e22f8a52998711dc48c4cbf88f2000a656c43501492e8e5d08532816300cc02c83f70162000c0be8c6508be32f2026c04d1745329e2f08206992b31b42018c6698a332542278c50992b32ac2018cb098fb31ac2068c6c98df19d43338ce298a319d43378ce0816301641fb80b102fe295404a80030216113c0e9c1d3080232bc3378cde83a7074c65540b181623bda395c0b5003902c6058822900b20fdc001817f102d02c604680b10006) (ReplayFast.packedGroup 6 0x1fe420b8d770b7a17843c2860281c7044c0138d4f062617dc00483fd09721fe40058c4b051233c402384151ad235bc7278cd50e35009e0898009004e35dc2e680e30236090c171803f03f63814734809b04f1090e0138d770b9a09a20dec037021d046e071800b1896090c6468023004e35dc2e683130bda00241448cf10bd6044c0ec8047181200440fe82dd05ce0b8c08d8c9f023e123403a87151c6e12a47718d6e8237006408d86910b6e18841b2829f037a0402071c3130016090c0138d770bda06542e680e28487009c6bb85cd0626044c0058c4b00120a24678804700761d2c0fe81fb09820b7c175811505161c541218074851704541898009051233c42f5800b1896011c6048d9f1c6e1ce41f882fd097205d40de81279cd20d92013c1270516323401d82e5004d0a2e093800b1896008c14582e71afe16f4401428b8bb209a601f81fc824f0c4c004828919e217ac089800b1896011c60484c1051632340118075100e1c5c38a8eb104fa1cc46cf8e370fee176439c83f105fa12e42ca8d7f007e07f40fd82c705c20bb40938019092e06f40ba41278016312c01180091812040470281bd02220d940938269034a316a24bc00f0142380c0fe428b822600240058c4b149604546bf85bd1006090e0108c5b01363812089c00900be018c6a7800b18960a2c6bb840b09820c4c1448cf10bd6327c0238d6909360b94646802300ea1c546cf820702261ce41cc800b1896102c02382e5191a008c03a845b0e2e1cc41738d7f058e04ac24b82428937003401342438016312c20585eb079a011c0eb800901be0c4c3268c0718160b1c17282e7191a35fc01180750e2e1c5439887031b3e04ac10386750936090c22c82910ee61472313c70f0fad13061898009051233c42f58c9f0016312c0238ed91a6d0a2e2e68e4106250a260308708842f16c435240f787020f0a029c04300dd0026004862719e2002c6258c770086301c60580f7042e35bc4638d7700a6339c01287cb0b7e00942f080430e2e1c546fc8d9f0962079c3f58ca704120ad41b88289051612ae3c5876104c5014e004803d042e35bc63b85d90982014a10bc009095635dc6b48783042d12ae0058c4b0826085e40b862719e2002c6258c770e2a367c10b8d770fd6348a10bc71b0fa6002401e8c77062617b42e58d690f06117c6a7841707ca12541fa84b909e903de004803d0c4e33c463b800b189603dc6bb85e10956332c6bf85bd042e35bc20987a8842f03dc6bb8009007a12ac6658d7f0c4e33c42f0800b189631dc25783e50bb2339c65f8757042d32fe0058c4b004237e438281871a6d12ae1ff84aa896716b476b44ab8c4e33c40058c4b18ee03dc6bb85e1106e1c546cf82178fd2348a07bc21701ee353a10bc5cb0012231c18985ed007a105c1f284ab042e14a46fa83f500ce138a10bc0090b9600f420b83e50966055c053845682a300dc0fd40e18e2a3b6c6cf871703ae085c17f81130b3a08140708150997b0b440f14009991a00246bb8cbd1a451fce2ec87f2997b189c678800b1896008c63b8043009a1d7475887cb8f9601ca004c00b1896008c63b804300de189c678800b189631dc02187151b3e348c00485eb043e353a638c03b0e95189e1158d7718ee0c4c2fc8cbf1a6e32f46738c710c4d32fe2e58313044e3902344c689058932f60058c4b004a010c03787171bf21c146bf85c90c1231c620b805380a6353a525c03b0bae0bbc0fe49678f9a131a4b2c03907c1130620a84c092bf136c1fe494b8b7e176a494c5d9007e0f9a48bc39f1b1d027e04f8e12921b188412848fd8b62169435247a98f5220de010804300e5205e00580011895203626a8ebc8fe700fc1f247cb882235a23d4ceb11d991e163fb8eb100011e0e0058c4b081e231c6b7458f8bca163a3bbc12f00391d460058c4b003e00940118ce7191a1d2e11685cd05ca07f2382c2d30e091cce0338df48cbf1794010865e8e0b17140f344338866188a37fc2bb063d1aae2f280470cbf0a3475242218be2106c3074157882e0f8a096c00b189602be2028d688017002c05781891a6d02be00580af19e204b46bb842702ae17ac6d3415782ae08822edc02904ae38d20abc00b0bb6339c2e281568bb704b46bb80af19e20c94005822f02fe327c19082ff149508860968d77015e33c419285db193e0c8417f82170eae37e41108ce7045e292a110c12d1aee002c35988c71afe323416a82208bb705fc00542218056079a10bc05105fe08220abc6b31afd04b600580af19ae33c2057cd23015e085c6bb40af825a002c6048427045202bc2f9818519ce3ab46468d7f05ae291a096c00b0d660c9409682f7030a002a096cd23181202bc6bb822100b604b40ab8e66825b30240578d771a46088402d812d0436055e2fc86aa825b0aec192800b074e05fc18f400b82ae348c005805d025a1c146bb43cb82ba047a005c00b011a35bc6a7812d1aee101c0ab8a54825b35a40968ce7045e17340ab8d230cce18342f68d7c815f08bc018805b015d055e047800a825b348c6b4812d1ade002c0ab8d690206078413b8d2318b6095c1e58d4f0802023451a43cb80ae10643fc83139a4635a43338d7c82af31dc6b48157045635dc22f8da6845733146b441579a4604b621286751aed035e2938588801700cc6b783cb1a9e)))) (q (q (ReplayFast.packedGroup 6 0x1e421dac969142e0acc1da8816878f1bac71d43b5878e285c1da8551072e15b470985890a0e2c0c53e8dee876b15446f58e2507720ef41da856d1c2616242758507158a29ec57e8b0315f618bc2a084870d2a1b2440c881b0f8a1d94250812105a238340d7478f8f1e1b2267ec6bd19f9393e3258d289c8706ec06f81069c83059c0c94e33875e1b9a712c5511b59387e09c8e0e9c3b031c6e64e138a9e15b437a858c9c1f0e3c6c34e0d814e031c133863315ed380e2838e8a9bdf29ec37782af0c5e0f043cc8d930d92150457d4ded818e06ba6f5c56b0a0216226dbc3a50df236da6efc269021937761d283c29b8b0e846e2426b870209aa159c2b312d136fe2b5850109c614842c44db786fa0cec1e24cd599aa206267ec169063d1d2e04681068e930e9437b83c48e0f33e43668cfc8567285c159874b07020e9438383c28b9f04e40d642b3942e0f1c2e782b30957153c6bf432981ca0a46148832908d50ace53d89c516060acc05684aa85670acc255caf7062715346bf42b38c5e1524360837703360acc562874315f6141c2a5856908ea10b422387ab0f5e1e4440d84851a461a4c18942b38c5e1524360837703360df419d8db5154a0e7412082ab1a6e12ac3b3876505661c4440d81a91a4604843a44db58742363a3a1c377096a1a543a1881f1a45173e1c081b11a9e154470a8d86842f173c10b86449b6715143644dab848212aa6d3c68b0925367634681169aff1be476f47618f161d8412f4d7d859a06a26bbc4470a2e160a6b7c4eb032935a61aa835106a6083415186d90639353e0638dd49a6f090415582629a4718cc2a286ca99e30e3c36a4ce78a8a1f7a66fc38f0361335e216844699ab1f142504cd3842a39f2665c083021d09ae1cf826a998b0dd434a86c6878f0f1c50b4cbf86660f0a64fc38b018a06b4097813700f602347348784991b15342c44c77818202dc00e4c5b83d208ca625c52908ad302e2e883e48f1f1e3c40e4c078c5a2b661e08daf0d91292e064810e8f9710b422047778aa21dda2c5c56d0dea162a3bbc6051b0e00d405d87768f5317541f143c792d20f1c3d48ae307161f2a40bc7cb15c51ea61e3851d0f522b8a403c48d023d200e07782a08f531ea43e5c1c713891ea62a882dc8a3b2c040e58ae2878f0dfc4b483a50a3a0f0c1e38d8f066a0cfc37586f715b22c043d4874b0f0b03143c247a9847e2b141cd82b51606066c360853b06ea1e2c40986c70d2a1d2c0d88afa8f0b06b413c8273026e174c0fe478386fe14723bfc33f00fe064a3b6c48909c11d460628dcc8e972c040e489c48e931a4c17a473f818a06b2384c42d08d51c1e19f8a548c43018400e45d9903a1ef42c145998ade368a2cac3830975125e1d684968af70be41af82748a3b0e9437c83c689831f1424e44bb87420f1a189c4b702420c4c22244b586e214fc056849b824a06a224bc0f10e91116619f83c8876f1be41a7c3a51bb90c4e18981a8843317cc10c43298ee61efa189c7af0e7d0bb63ca881c85cf206c3d7844685bb03140d941f784e6092432041d1807607da0e7c20d054106ae2e681f882ab15446e9412d8aa206ca08dc047081217ac071c0751ca20fc2013c74d0001002e01a8147033a06ac2994009862600240aa80af1a9e046c071802705ba17b40058c4b00ea1c546cf82e70cae16943044027862600240aa80af1a9e046c013800b1896007c012802300421d446738c8d18b634dc0ec8223118e026c0968cf11ade166464f81a780be36720aac15507fe205a0aac11b082e353c01380090016312c38a8d9f02aa009401180210ea2339c6468c5b1a6e088c04d8cf10fc2327c02f81151c09055608d84171a9e1c546cf82e70e321d1c71b87171bf235a42108d6f07fe0b740138009180e302c69181551a6e089c1168cf119ce17ac39c85e7040e0fc417e856508b2327c25c84bb048605e40db8c8d0afe07440e782a9034e078c3c6877f0fb50b9e16e8009062609f414e8cf105c717ac1034155823610846b78d691a461c643a387151c6e367c20b8d4f004e0ffc16e83130bda002432b85b10c420554673822319e217ac3f0873907e2327c17e84b9048606dc1dc857f03a10556005811b064a1c6c70387171bf2009c3038009062630240f08705046635fc13482fd0756055425a8c8d05a20ca20aac6a50d3e0aec0aa42e19cae176a16ec313023617b4004800b1896010402280470092327c6788d4f053a03fc14fc16907f90a2e04d810e822f045c162426980c2208204cc43101321c1c3df851d069e11ac2bd83b703a1090e02f8eef02e9044e2df80250e2e1c546fc8d9f0962079c65383710482044a115c0251cae252a08dc22b1aed044e2f08047194e044c1044027804e348a089c2b507320a443b78724804f038c0058c4b062600241448cf1008e009c673802500e61c6c3e9811300c617dc1fe84b9015e35a433a8d770836334c6b741139a9e044c1898009051233c42f580e30016312c0138ce7004a011c06f864d180e302c03987170e2a37e46cf8e3503ce1ce41038371056a0e6412087230eda0aac1484113804e339c2df8d77062616e472040e380120c4c1ff80af025a353a057c0630ff1009e189800b1896044c01383ff0ff202bc6a7402781c632345258d7f0016312c1898009051233c40138d4f0226) (q (ReplayFast.packedGroup 6 0x7645cf8b5300522ccc11b8a53020a209a071c1a1033e05f418a8b3302ea008425c84dd178a177c02480e28bb706840ce81a30bb605f40bc8b83034a00740ec81db046e210a2edcbcb0342068c5c8801d03b2076c5cf8baf0b7e1f0a2dcc0b309d602ac5e580050a5614bc53385db175e1b745e9884909c616e41ff840710222f122dcca670b722032424cbd302fa2ccc209884900011b76533819f0dba2ccc20980010e2e37e42e88a4507ae0aca306c40d178d176e2ed841300662cca2edc5e114ce180c2dcc7f71d6200cc0008b32816702ac5e580b30b7200cc5998411178d16e6059803301562f2c0598a670bb6007c5e48b330c1a16e40394a678b7e00fc5cf45b98e2e37e44248bd30b72291600f803f007a2e7c5c181e7058e0b5c73a8bd08b7337e400f803f173e16e40f348499d621fdc406c5dd0c051fb60f982728ca300fc01e8b9f1c4e2e0a306c049008e01145e28baf101a2e422edc5d1000902ce0598bc88b7312bc2568b8305ae2f42059c00501562f2c0d181a1003a16a42d9835706c607641398b9f178e0d84338864317aa1b345e880b307fe0f942578b8305f20b5c45640b3978e2f2c33081d9173e076c5d78b5300522c840cb80b3166608dc023882700e6042406f81128167067c21182b2815706840d180b3003a02ac5e480b3000a171c5a981d9173e0d5c0ce8361118e10845c183e5095a2f4417c82d7034a2122055cb5303b22e7c01481db01660a1c00280ab03ca0ffc7358425178a2ccc024843f1d9512a643381c7118502ae0558b3301660a1c3f6443f83b62ebc02a85eb0342067c6cf8e3709520fc45c884b902ea0bf439c40ab96a607645cf802903b62ebc0598287000a01b402380ab07fe209c08484171d122f12143c1a1034619420a9c36306ba068c0cf85ed0be60a8c08040b3800a171c1b18357007e00cc01e8273016610840a9860883cb171c304415397062ccc2f985f10bde2ebc5e28bd31d3e2e440c08bd3175e2e0c5cf835706ba0d845e182f104660c741688301148902ce05985c707aa105c5e38bc508ba054c5e740b380662ccc5e48bc7081e03e2055c5c70c1900160558287179a2d4c2dc803f173e09740198b33003e07943a787530e523ac42ed8bcb178e10fc20880b3000a01ca2edc03f007a10845a98bcd173e09745c1835706c609e4298852506c2115c5e38e11087e12b45e882f905ae299a2dcc03316662f242ed83ff0812104c2dc472f8e9a01ba2edc033166600fc5cf802703c916e65e58df517890a1e055835706c609e42ed828681f3067c15940878346067c057808701f10a1e5af801f007e00cc01e828717562cfc5c58ea90b721cbc5fc8c0517323aac5fd800100de102c0238be1101a2ee2755c01f180a2e643328e9917c13016022806e8e5f00042078bee8b732d7c38b87151bf238dc71a894b197a164c2dc85c517f62f646028eab17f21cbc10f8be09d5714c429284ad08ae0f7a397c0490812165c51a83f118120cdc25c872e9d5300cc59f803f1756007c1ec83d71d421c5c38a8df91c6e38d40f1894b0b8a0b1c5fd8c05082e10845f08bf90b2e1a943428c089d430ffc0004e9d86ae06741b0899514fe28dc0928a67067a0bc2741c0970165176e1ab836304f202ac2ed8e8304b614c429280331cbb115c59c843f1cb9176e2ed866f16b13a262f58a528bb7176c744843f0cd62faa744c5310a4a115c12d806d06ae0d8c13c8e5c9d0b0ffc20880af17bd397608789348bb73974055801f1d0a170c2ed87531d623a2474cc04900dd3a262e185db0ea63ac43a7872904b6007c74c83ff00de001402180b3087e3a2274cc5c30bb61d4c758874f0e52096c1708837000a02cc21f8b7317b6105c0574e919d222f6c2078bdc9d2310142048be89d132dcc0578bda9d0b06840d18e050cde000a741c033164d397632e866f17e11abe02286ae850f0a1c72e8b5e850f095c12d8baa850b0a14143828317750a16298852b0a4a14bc5b5828516f539fe0d1819f020102ae1ab836304f214c429280ab179a2d4c73d8457173e0974445843f178d39ee0d081a31c0902ae73f81a1034602ac12c825b1cc738145a74a538346067c080827d1d49222e0d081a311160072422cdcf0342068c315c01d011a21c2055ce7f06ae0d8c13c8a530a62068429281a31c0a00742d78e8308ae222c4388e7b0156024441440ab87fe0674422862b08ea2d6459c800317b602ac7314e838346068400e85a90a6214947414e7f8342068c5af801d03b22eac12b8e7e9d07115c1f14e7f86ae0d8c13c85310a4a39fc22b888a9cff11d45f74e7b87f239ae20c8417046d294e0d081a314a5398e02482e09cbb09645a744bd897a3c1476a4e5b841a0cdc11d4e5782820cf40c84e5589e625a26f7c61f0a650bbe1778dee9c3f092c1524a178a72335a48ac6990d3a16da481c5ad0b461a923e7c3a902c206fa387c57302c60702233c46706871c3c3e742678ae6058c0e1416f875205bc0df426184ce0d0c130478f9206072448a451d8d821bbc3c743b5871e1b4a159c2b3142e0ed428e4cf18aba33c2707c55d1c1d205e1b582a9102d200e1aa8351041e200a706c08d021d37be2eb81fe95fb157470f4afb82761d7a2e7c3870b9d29f6046823c8fbf14e42ec87de902f090413143b585660ed457144a1890e) (ReplayFast.packedGroup 6 0xd5c1b18e7b04e6014c055800506ba0a840a9859f050a176c315802904ae19244a5874f0e52174401982f9105213a404883e308763a0c5b88033050e1d52324cb7705062eda315cb9d05062da22edc6190d01167e055815306ba0d8c150812306ae39ec13980530b3e16bc43e82570eaa2e822cfc05305f306840d180330039054e1ae83630542048c02980ab16ae2d445a482830342068c0198287003a0fe443980911059048e091815305f2117c5a442f986c6054c1ab8e7b04e6048c02980ab06ba0d8c15081a1034600cc143801d0b66195c142887d04ae30620a9c35706c639ec139812300a602ac002859f02a606840d18033003a0be407c808f1b9d0be61ab836107fe100c2008c0b17522fdc25684af04ae2ffc5c482f905ae21fa0a9c00500a6171c0a98e588b7f0d8c1ae86488b3f0fa433a8b5d084a0b842df44c5811e0aca091c1230342068c7028b5900a602ac1b181a106ae068c139800304ae131431544e98342068c438801c898b06740178085170e07560d289888247373c5da8b5900a602ac1b181a106ae0d740d182a116e60a0c416801d006209cc00182571259014e1b1835d0346067c09181d517b6167c5f8805305460404094c46316e5014e0ea8b3902462f6c024869701562d64029812906c606841ab81a303b6176c139800304ae1314113890b17ae2e1c3978cbc898b000c12b8bdb0be6076c0d0852b0a5e068c00e86dd0416185c2748b9517ea131451c46dd8006095c5ed804906ae0d845eb86dd07fe3ab45f982f305a628ca36ec25700e61c5c6fc8cbd0fe1176e0558053024604a42f9859f06c60d74111821b0bb60a922cfc727000a18640558053024604a42f6865703aa2ce45ed80490d2e0d8c1ae859f05423a245da459f800a02ac029812302520d8c1ab859f0ea609ca2cfc5c70dba167a3a9c22318bd1c9e09180ab00a604a400283ff05c1075623a81d48b7f16fc5ab46978342068c70282ee83ab06840d181d50d2e3814597469786ae0d8c0f0827303aa2c9c0558257000a014c09181290b8e06840ce81a30d2e2cac39385ed0b3e1b7401e8609003a0f4c43881470e9b0cf41194727966e11745a0469781561a5c3338b408d2f0d5c1b181e104e62c9c0558257000a014c09181290b8e06840d186190bda167c321860907a610841ea8b3b003a223433b8499168e1b345a142e18b8e38aa0eac0050156014c09181290b8e07541ff84050cce38ac5f141d58156014c091812903aa0b845ab45bf88ba2d82170c1a10346398c02480050b8e02ac1b1835703c20094139866716c2167c36e8b5108be17ac5298b4883ab0754055869706ae0d8c0f082730b7e048c0ce8727132a24d44458a77021200f41eb8a7f1d3a0b845c2472786ae0d8c0f082730342068c393801d021e20a2393c35706c6078413980ab0042048c0ce803d07aa0f6c499899314f204241708b85024a00043a681e285c300840d1819f0092117417080730b261c5c6fc81e30202294c0928b81171a083441045bf8342068c4388a370b7e28d234bc0ab00a6048c09480050a620d8c1ab852b0a4a14bc73d8273174600842e3845d175a167c36e80490e4d0756055825704a600840028053024604a42e3869703aa117473d8bad0b3e1b74393cb9d08be17ac5298b688dbb17b40d081a303b600741ea860883ab095c0d081a303a91a5e09181a1034601240eace05174104a60d081a316ba1b745ae8b3d17d62f7c0d081a30d2e11d402484050042068c0cf845d00e60b845fe87170b261c9c7418b7714a6040414e8bb68247014c0558dff17d6048c3338bfc8247001430c80531bfe2d740d181a10ea6076c00e80ab06c60d5c2e88e0504e62ea40ea82570c8a00f45c48b3d16ba007c0ce843b07aa0f6c057810916ee24dc47d882b0086025c741812302511fc601e8b868f87011c77c858e8ea737fc1f4805301560d8c0d0835703462d7459e8beb176e0084023866717fa38141398ba9046e095c48e81091d0a0b842c98a528dbb095c34bce05175119465dd8bb308c62daa324c2a31cfd165e5398991039227ca269c4d3055a0aac49844d3925a0abc49e42ef804a00845a7403b80760bba21fc0491ca6165a10ec2230c15014e00286510c3210fc1ff80ab06c606841ab83610a5e068c2e88e0504e6014c5938b2f1672095c014894b080610343a78b3716761ca42fb80af043a2ca408484d31d0620a421d85b707be192434b869080a7068c0d0843f1c0a19441ff80ab0822102c5ac8eb900062f6c4a580af0ea62dcc75880528ca310fc05586510cc62d02328c4110cc62fc2306cc051729176e0878dce8b7f0f5400e443f815610fc2dcc675167110fe055843f0cea2d6221fc43f034606847028675000510fe013894a81c7038c2fc85f5177d038e60685fd177502ce30c8e5e815702ac5e580b301c62f0c21f8b330826000438b8eb11bf21fdc0d081a31c0a19445cf801d0b7e076c30185e1175d10fe0558bcb0166038c30685b903b2076c5cf8baf046a16fc2f088770c061fc421f8419178916e62dc80ab179602cc30680f88b7306840d1808b0039038e05980ab17962d4c0d081a3033e16e430682b301c6060c0498b83034a00740ce884281c702ac5e580b30b7218345a985db17a6038c5c881a103462ccc022801d01562f2c0ed8baf0bc2))) (q (ReplayFast.packedGroup 6 0x20345f5840b17b508ae5ae8b4d16a22d8c20585c0840b01b4394406b810e01ac1028bde844314ac1ae83610a5e1a4436686e4840b2f140fec67517b501ae0438029008207f4205806b040a008403987151d6238dc3fb822b0b7201945b38b6d0c9a19d4110422b8052019422f8463172a088602080170fc60804071800517e22fd430c88050e022fca035c06b004208165a4845f16b101ae1ae8363054201b4014806b0816010400285310a56149429780730e2a367c1028b6d16d6163c5bd8619044203845be422180e61c546cf843f05322dd40c08b6e840b102c014804100e61c546cf845f178e117c0268bb483fb2ddc22f8bea81cf1cec5ff40978bca163c103828d16d9021e036802900d207f411d806300ce01040848205010e025c5bb841116e5025e1108411172a2d645da8021012e0a0c073422196ba2e5c5db86490042025c073c0e70e2a3012057cb73172a2d645da80010042025c14180ae810f14ac292819f056610542c4833f010d0816014806300d2019c5d78b6d17962d4c5c88bc7004210443558837179e1c546cf8ebb17a619c436c8bd483fb01b40148063021224aa0e2cbb505062dca0abc0370ba609bc0fd414b820600a2083c00d005a00a2029c1a10346014a070c5f50cad00160028bee815f039c38a4005815e2de4102800516be00e4070841900ba0fe2070c0af01c200145af836306ae09d40868106822706840d181db00d20072057cbcd01c22eac0028b5f06c606841ab81a304ea041c0818b3f004a044c031814b003a076c5dc815707fe02bc3e18c0282af067c159841702ad052e002803916bd044e0028b5f0342068c5f081131772076c03080390039044e0028b5f06c603841ab8275020e040c59f8405033e0acc5d5802500aa07140394107833a068c01c80d281c306840d18e0502262f840a58bcd00ae2cfc070819f00020acc0838bb901c201040e2c7151b3e38dc17c81578cea2fea0a5c45f16f1044e0338b9900c62de402e8b3f008203840838bb906c60d740cf8113179a0a8414189e5147e0fcc520814f0389044e070810702262fec33a8bcc82272e645bc8bb906c60d741b08417045a2f341508bd906360a0c17f8a9481c3041c5dc8e7b0082044c59f84050822103c0a58be117f62fe45cc8063118e2de45c5802302ae08b460280e117b1055e2e68220822739ec1ff800516be00dc1ab836100ba2f84201840117f62fe411785cd118e3afc0fe818905e9041e73d806100d208145bc4005814e041c5bc8157000a1672054c5f10c150016089827b167e041c5bc80a704562fec0028021008e01cc38a8e371b3e1c5c10081d70a6214940538457033a067c031805f17c22e6412d83cd0bd61ce41f8822d029e05344f5897901521c0a115c27b0226041c5bc85310a4a029c22b81a1034618047028dfb1252018c2848428822709ec59f8021020e2c8c0cb8bab09aa2fec20886fd1772011c33080730456044a37ec10716f2029c030800489ab041c5bc80a709aa16765dc80610051135626a815784f62cfc053815689ab09ec59f80470042041c5bc819f00e61c546cf8e3705660be60cf841708422f845fc85eb0e72179c1f8820705fa2e6425c827d048509ee0838b79014e209a083c5310a4a029c22b8107167e117c5f0805d00660be420c85a907c5041e0538107005201a4102c45f17c1041e053810702af14c42928457080a10445f08bfb0b96055c0068004820f025c0218bb9020e2e6401088370e2a039c1418bcc820f2ee4021814b106e1c5422f8be1040a367c10482fd020d08162f085e917f6302420b827a82971014208840f17c22fec3328bf8820f010c03680df014e06840ce852b0a4a067c22f8be100ce05d426a84dd00120a645ec8179020e16245c58087034a0cfc71f40e783ae1cb46cf8207040a039c2ce814b0df90fd6285850107e90fe614383f8904f015c002482180c639fa406c4051d091fc60e48a0a8fc301840804759949e26340e389ec8eab2f1c5f8858f17691d4e2a4837b0d911d3e5e3845d17891ca60cf810f01f91c9e51f80e513d11b762dc84610d2f117c5f14681833e1312315cd8b121116e6298852b0a4a14bc5b98b7b08ba2dc2043c19f033a021c2dc88f70396241a2dcc1cd038e2462043c19f033a021a274c3bb16c9096e5dc8b9917c22f645f785eb080a3b62091cb3306ae0d8c0918279164e2cfc12d85310a4a3972091cb3302462d043338b38824718640ea85ed0b8e00a40918b2900be2cb40308b3100c62cdc00b836306ae14942748c5f045a09cc321860907fe17045a2859f8db2385a274c6190bda171c02f8b2d00c22cc4599835d06c22cd418d82ff0cae03bc490823309d2094c02f8b2d00c62cdc0308b31166a1f843ac877505fe0d841ae831b033a067c13e80ef056224040e3891289d3005c30c85b7001a0d5c29283610a5e190c0ff89150da61b6434841d5966616e459e41b9838e2422091c02902462cdc0338b2d166601a4598828306ba037c1b182a101be067c08281b9121d048e22f8b38823712fc08d40ab8786134a043c78f12c1014e2d4801c8053014c01481db05f100a601485bf0052373c01480ab00a639ec1ab836304e6048c0438153011e02ba0a9c5310a5614942978b5704ae2e8a043c19d108a00bc0438085170a07545ab40298246) (q (ReplayFast.packedGroup 6 0x2db2013c44f00510086002802700d600842f983ff03c90086002802700d60ffc170806b00f23a44002806b00f2021c1b1835d05460ffc03a802700da113c46380290082025c084805f01a61d7475880990042008c5a540d38b1e1d542028bb2813318342028c051725025e0cf80fd0dba16e42318bda810f2f8c2028bf080f301d40718027000a0d8c1ae811300f200a403182a101320a141ae8363054201b4084894480f301ac1ff8073889e0012035c06b00ea039c5ed8087000a009c04b80730be6076c2e3861908aa16dc03c864080e701ac073809701c6001403981e1050501ce073806b1766011c03a8097000a009c2e38ba1004a01cc38a8d9f0b1e2f8c30c85ed089e115432080790b6e2f6c0718005004e171c036819d0a56067c22a83e7084214140698bdc81cf025c01384530009034e2bf80af90f2213c4338233038e0cfc46140998be2185204bc0e300ea01ac014809700822f6c089806700c602ba04bc027012e087c0358075004e00141708086812f00a4020806b00ea009c002841716ae008403987151b3e021c094806100be2ecc5c9867717ce1b644788be4810f199c5f1406b80ea038c01381a1033a012403580210046021c1778b4b16b2231c6388b5b16aa000438a871b1c6e381c76a8b63012e051c163866716c21b64274832c812f009c043806b0042008c5a588c716b6012400087151c6e3b545b1871b0fa6367c5ac802900ea125427a84f9097e15f45a68b6500be019436c8096810f001401380e300d600942e380870006113c2108455174e0f9c24a857f0002254c38d4087800a038c0ce81a3045501ae04380f907d201d4071806b013216e436e846317e102660ed81a103461882035c0a700920f340cb80e700d6037c2df805f00e61c5c38a87191b3e38dc3a3875507e2117422d8b2517762e6c0eb82e30e72130c140827f060a05340a780990e0501ae1f485b90dba01ac5da408781f2001401385c70c32021c22a8640810f009c2f680050c3203e402480730e2e1c5438c8df91b3e1dd432b827d05c6021c00280e301f2034c036810c810f09f400280e300ea0a74043825304de0ac45ce83bf1c6a2f042e286cd1779021e0ce81a3010d034e0ce81a301aa18fc06940798bda18642da807881f3001401385c70052005c07c86190bda16dc03c8029000a009c07c812900be01842e385ed0c32012403987190eea1c5471b8d9f00ea0d8c1ab864304a609cc32b827d05620b8c5c787e3177e1b6462f8bc1045a0eec5d841298bda18641b1835d1c62317c2f686191c5e00a207cc2050a6214ac292852f01f22dec22f8bf081f3117409440e78bc617ac5dd409787d2194414282e280eb039c0138421178e001403a8bc5012e009c2e383570a5614945e480f900522d4c00b802108ba10fc5e78bd30c3217b42db86d91c2e161c32083d308be195c5b686b701de329207ccbc7000a038c03a8bc5012e012401385c700da06740d1825b08aa036c129826f173e01cc21f87170e2a2f4c6fc8e370bde38d42c985c50bce0fc45e88b910e9e12e43428bcf1c16182c30c8e5f0465039e03a8bc501f2025e2028bc680eb01d41ff80e700c62db4013800505c22f3c2308bc680eb039c0318b6d06ba038c089836305422ebc02380270be2001403a8b530cbe080203ac0e706ba038c089836300c60a845d78047004e17c4002825b00ea1c546cf8097040318545e740e7804e0014229802881c7003401c802880f30d5c292859f044101ae023820100e61c546cf858f0d2e1d52013c00500d6009c1ff844e804f01ac0138bcb000a06840ce81a30ba200e422a844f07ce036c129826f1752009403c8bb703b6044c00e8bdf00820184032807316ee2e5c38b87151bf238dc71a84630fc617145fe8c0101c6039a03cc02500da011c03987170e2a37e46cf8e350b2617143f4820717fe2ddc13e84ad104210a2013c06b00da00140ce81a3004e09ec00f802508aa01e213dc027051a01ac13d82990072044a13dc04100d2018c5e3827b17690a665da8047178e1784529827b96e63a8c3f5402780d600e4035800508aa0a3414c806b033a068c06d825304f6009c258427b800a068c0ce80db04de044c5cf8b9d008e01cc38a8d9f0fd609ec653429980d6001433a825a84f709ec13e8820851b01ac036800505320a3400f8025004611540ce81a301b609bc5bf85d1089e0f9c257842880f3036c1378078851b19d401c8005033a068c5ed804900e61c5c6fc845501b6094c258828c853300140ce81a3178a012412d80730e2e37e414c8455053700e406d4299800a094c13784b1173d096e0ce81a304b50a3622a819d0346036c1378002850714c40ce852b0a4a14bc0d1822b174509ee0ce81a304562da212dc01f004a2e7c115c26f010f115406d406b80d6021c102c02906c60d7403082a30409021e0028619005201ac02f8061010e096c13d822b17be2edc5cb85c101c23002115c08700d6096c14d808700d6096c13d80050c3200a402f806101c208ac5d98b931d762f92115c02900d6017c03080410456008403987151c6e0a0c33a8bb5172a17045fa428397221f8c5e9427b80520184020827d04f62f7c5d9829b194d09ee014804104f62d745db80210bd63a9213dc029008209ec14d8ca70cea2eba13dcb59176a00847518ca684b7) (ReplayFast.packedGroup 6 0xd2e1a58b0d0c622a3a1a5c62d069501f61c6807c8e330e341b24707871a1bea30cc2730c32174c320460d8e0e183467d46dd95e21b7456f42c385860c72381c20d074e3722380c0190022035237ec39f197d1b7e1ba8284805b00b406a46dd864e2b42089c2c102251b361b28617852e185a362c33307911aae06e80af1b12038218fc793103e1b12149c7cf02c20c7c055428f85260d2414746978b9a09da17cc5f305f10a360ac82c484c7194c14641fb86d6098a017c02f046500c60fd803105e1054609c81510b9d1a462d6860a8d17092c05e8cac8d0316c42d586be8bfb38cc37185710bfa1afa32fc1dd03b60a8a32cce8d0d89175e2b886e883f70bc42eb81fa84cb3a3413246518b8e182c324c5ab0c8517e62fc8065054117e615282a10bf2399a31ac5b915e118861d8846081f7003407d4617814224322f6c55d19e2185c30c80dc82a3175c0a882f08baf0bc42eb82f48bd70de41318e8d0d95163e09e858e8bcb0e8c6c7431f8bca0c7a174c5ed0bd5016e2ae8e0f05d21b5a02bc05700b60a8230ec16519a5185e05780dd0bea385a306c65919ed0f161d183c48c0714a405d80a48bef070c02f8d9a82870e140a180cb03590bce34f82f28bd717bc37445e786be09ca2f2c5fd00c2086a2e2c5ef0dbd0b7e16f8364887f15d421f45c180b6399a2dfc3ff0c050d161d783448b731bbc58f43f98aea0ec41fc43098aea037405781c31b361934354814901be0c222cfc36f0d8d16760b1818e8b2707a413b43458caa194c1a2458f83de0bda2c5c64d0d520a622c3c181038513960b383f309c915f621683eb00d514c60ef83468a5f147c625452b84920d92195c15f0655025602b809489eb18bc120825e89d3056440344d589fa122474944cb83420af46d844c38a06064a258c4eb03250ed607a83b488cf1bec05744638dd6339a230cd9b01360b7222dc0650435114e2ba8da2887f0d94219cd9b01420b7220ec395072e27e220ac43505b90fe63fa806114990eee2d18efa849b0d7c1aa836304990ed6079801c86c304c400e435d857e1a421a5c62f15010d1e15e801c868b0e146d88dc3057e16da182c2a305f20a92126cdc3049a0d92177c39505dd0bfe030861685f3018473342ef87262a5a171c2bf06c90b862d385a30d7d0b760e18d9b00be03ea16bc03907cd0ac634585b684a3028412842998aea0ec4374428d8caa16da143c24908650a163168db28507092c069427b8f2a1d9a12dc24504e908be0838c9e829704a40a540e38abe038a014c5c5005108ae1d58cfc844311cc50b421180463012103c413198508160158cbc8403015417141fd8a8233120f3c3830e9107962fb895e83af0de469141d587160b720e7c54f0b15071626b861c834736f47164197870206c203cc5d300f101362ea804c82a715741da406980d220420a6c03f0e39052e2ba80dd015e368c2fa86be82530e8c1334123875e19541088dc88227083473e410987161dda083c0c50b9d03f60638afa81f30d4413a40e7870e06c2071c4ed0995034e1d381ce815f15d41d886e4815705841d4831a81330a8c152809b0c41025e01e8635181501fe2ad81b280fb18fc70c4079806e09bc0ff4075889a11442994073868e0d143eb406b8aca121c23384c8809b00f463e402985ae079a013c05f020100860e38ae4800b00140108027024601340148453166d00a60138021167200a422f8b28809b008401381d480530084013802900c62cdc0268b3b00be2cb425f8061166214ac29784e10a4a2ce4200845d0b822d045a286d90b0e2d1c2be8b188053013401080271676048c2958525167216242bf802880b30cfc1194029834206740d1819f0072381400e81db015d009e014802700ae052a013c005009a01ac013805d00b22f745ba845f17d10166002802900d6009c02d807d00b20174295852f009a13841ae8363054201cc5ed8079172a12fc520407387fe0014200840d16e22f7c170846117c5009e1ff802680d71a04014c107000a01ac01484551cd901ae040804d06c614ac1ae852f00e600a402e805b00ae016415084e100d601d403f8bcb178a2e445e480970e6901fe026807300520d7402d836300ae0a8403a806b00ba192404b807f1249025e03c8403081a2f7203ac07f123d01ae039802900ba14ac297804d00b213841ae805b06c6015c150800505c201ac1428075045e247a035c05d00d501d6014805d00ae0d7402d836305420a14069893f12860fac0a9404d80ea013402e841d020e0fe2043c0c90c8101d60268415012d013601080050132021c04c8005004e01d405581fd013201d402b819f009a2dcc20182b2809b026403a80ab06ba016c1b1805705420164020819f01c60f340028403176a2e542e88e47089e075c02684af16b21d5c6678b8681c71c9c03e834b127d02ae02b8bc5178e117c5b6407580ea2f7c0108b3d013200145f580ab004d026621180988157015c22f8b768133008400281230ba200e422a850907cd01e60e28bc680eb108400285c70f4600142e38e2b000a171c010836306ba0a8c03a8079012e015c142807301560264069c36306ae24b448f822f04e502ae1ab835d04a6184403e82310155026603e8610812f00840028087889e048a03cc027000901d6599806b005200b4143860880d72f145e7805708c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a943a8807f1086191402d46a58d4a0ec402c86f50781016e02d88b68c1b1a941a88059107a16cc2d785a907621bd436d8857078215743a8807f0c8a1b5c349805b101a182c306405b8aba1b5c2d485b500b5215e42b887a90e316bc2d481db03b202342858a7890af0c944064843855e21c23bac875055a21ca352c3510762243c02c883d0b5216d41e0854f0da61dd4406833d0d491dd643a8843038e215a02dc05b0ee9254e2d985af1489243e41e85b30b52254a16cc327056a0b62254c3a109511676280859c904b209441d81cb105d214e4358853039a23aa435c85310d6252c53f486b90a6071c43585af0b6a166435f890f10792056120864f102a1e7a487c5b30b5e243c14c4491892223e2540c64f052129fe0e3886a8283077c0ec81409107152c2838e7085e71534738414185e20504179484f909e220a4b0c53b12c129de0cf8a7691c3076c0ee83ad11c123ce37788f294f3182411b4a778762370a49ac93511d500a60148c84836b15740da4829905e0abc41446a58d4a299e283859094a7090471e48b7901a20f2427c62f116d2086479882111590166427805910f5238607882a0909f21ec046883c90431a54470405983b6076402c44a983ba077c1bf88f909220d921e0c8210952213a1a4c81b103e1d943ce81fb06920f02451c8a30dbe22ea526c5b30b5203441c5864111f129164bc865701b92036046880c948320bc0e38822947f06741c78dc29277232449ac6f111e51c2623a8708923302240f58232854b17c439040d5923224d4316893a81670a9405982a08027004c00680d4943b004c0068a1c94731b042a0878c946f0fac2364a35875a03c40df4a33855238ea50ec56f065603b40e0477b8b921dea35dc5110dc91ade35d86b70b6d285e2b686f9074a1b92370c5710dc1282e2b6854f0dca1444373468d8bde1a342db40818116020400e41a7813600d40d349ed9b3627ae1a881b28a2317d428840f9848a03e46e449e980c60fda4f3c4870abe13224f2c54d0b191fd63fa86be8bab00e416b83e70baa1b5a4e8c4870b1f15042c745c180660f82114c5f3045217024e6c049081231920d2c1a51349264613c8275013637ca4bdc35f06aa0bc22cbc97b0b2e266c0e389f4818702e4061472b817e1caa161c2c304c500863f88a1d004227324bdc97b0392072c4c8497b92f607344f949bb81e21f3a4cac56d0dc1264e1bd81a8873f15d437f432f873e0cba4c6c0c504e51bfe37b8e1a865f0cbc37f498b874a1b8a4c4c25d04ae343248ec91d0c81248e07889229307062408740f7867e03da4bfc3a50dee376a4bcc0f118a12586378859e92bf023c0864315875615d40e180af062a0f22173c475085a0b9a4a9c07f0ea2254a366c2c50d99256623a8cd692a7191467841b5871e06d24a5c3b104cd250e2ad8dec927f0cec1e4493d86ea36f40fe4933811e0652498c4730fbd247606886428b87170c48e49258a3e361a491c3ad1b3516ae2d185ab0c8924861bc862f0a761b2239ec73d0b05247e4c781c913dd1d662a585888d731ae43ac41b98372258a48ec2591c692466318862f12dd244e1c081ac921f125c32b4827819209da0d1c369055e18bc0d14777875a15d462881c302b20ed234dc2af0781197e19383c08c7718ec34d86d68b1f07f434a8cd489d30e6c3bb4113866e044a1e2c33d0b1d0d8e1c083c4805704cc2744029805600a20f2c06703c90d5e1b180050c4a0d5c13c40998cbe026228ec36f0a391e161c5878490432084413490d8026003406d42bd82620af2485c1cd142511562ea83e685af115416b49078646137a311c24f0c4524163cc83c087f7168c1fd490187121b5a47cc1d911f123ee2ae86d691f3077413a44918c4a001215ec491057923de12c825718b10f7e6fd83df1c2a175417b43cb879625a2446c5cb07c9222e1b6836b133921fe29e85390a6e272243eca2509da28a243cc389122a1b5a406c1d910190f2e23e896c8187030c00e42bd857a0f2a43bc1c910cf072c4e04849942607344c248458a7614f429c89d0908314ec29c896e906f25640e689049057248c0e688f88d731ae40e581cd12f1209e42e81c9109520860e581cd10812046048810c8d731ae44f34361806a0d82406c1db0465201e69e8d55081630e23f8c8070fe226ea403c1cb039a25fa35cc1c9131515ee1c2857a85af174416b42c387561ae416147f5857631aa172c18d05ca064a3c9c79315dd1e3e3c781cd039623da3f5c941055224d23f4c387033a0d1e6e1834706c91f8e2bb8ca485e707640ef82f280ff031c03f42f38b6a16a417947c395d613cc57147a38a7614e429b8b068f2713b457545578aae07523bbc567029e06ea353c08d0219098631880ad04c1074635381d103591dd60d886a48ec7171c6e547578caa1afa3aac0fb06c91d1e3348d128bdb0ec40ce838f1b8617b218bc0cb026e06b207dc3170e8d003e00780fa85630ac4299474f846a08cc049860885a70b4c1688c828e9315c4719474782321cd239dc33d03de022411947358d1a0b1224dc3730a86126a396c1990336260a391c55b026e1c8a089c15b02251ca61b7832703fa1c9e6d78e3a863f0cd41e4425586e2095416982c9063d0b661b482d88e4703340d7471d86de1b2220ac52908291b2e1ba86ca859f1d8c39182cf04bd) (q (ReplayFast.packedGroup 6 0x130445244d7875a09640df44c78a822082260c6c107a20f3c2a0869509810fee1958ece82df03b40b743a38c66112209ac1350ebd06d629486b6809b0e3c2ae85d5036a00f402683e70ba21b9202ec05d07f6139a014c3a30052202a255c34311d911a67678dcd1c1e069c628434390521ddc2348343076e2132234c4c70eee167c1a188d1101e0d0c25584c70a860f443ec8468895720a42638777024a36dc454446989560d0c3bb88290896193426b87b7079a0f3c234856901be314443244ab86861ddc41484ab11d2112c326819909ae131c1e883cd079e28e43db84648687167c46984c709ae20a42778342907b090414844d78b3e11e446944c789ae232c47186f914cd0d0e50b86a9089619341e883cd079e15942328343098d1e361e883cd0f191dde28084d70eed20be2b58c8c9053135c465480d87a20f34406482585d21822237c34308dd1fee1ed801c89af135c46d854d0ada16242cf88d3104a2154283850111c6239c3fd84eb079a0f3c6288ecf01be052423c806a904b15b441f84d711b615342c686eb1c2623d427583d1128601fc0908387115e163c07e88e285f713842fd82fa90430f440fe86951c95203e27788e68ff7071c436478d8e56259a26bce1311ea0f3c31686ef0a8a0dbc142881b0f5e11d422044a78dea037405785f501c2185406e861f0b620ec476780af0ade067c2a781cf1bde1b446dc84d7094e124a138c3af04e11d06156836f0dde11d43fd459f8b3e21b42b68e130a1620fc491878d0e82164464686eb10aa23d445088db08ea0db415687fb8c9e1fea115c2bb066208aa406c72b0f9a1322402cce70c66206c3d784488fb31a1c24f459f8b3e142c0e7459f8b3e1e3628587778eee16422cfc50b0b2215a42cf4759811e043a3a7c62d0a39167e37588f50d82142c0cd83d1079e1d3c3c888130b3e1a4c3ac88e303fa22bc712878c8eb31d642938e930f1b071c42a47778df2232a3bac62d0ea51d3e47a85450a82236c1e988e2898313043ec472b879e0f443c646bb80c6203a35bc4b718c2029231dc8f70c751a9609784b68d432b4458a8695163d1a6e1b5869a8b6f19343a44281874a0e0c2ac82808b6b0ebc6e445ab8ea238742d58cf0800310440004017802e1aea140c01705010b3600b82cc8783005c1e041a7802e069a2d9c0171439020600b80808b5f005c35b4511802e1442138c01704e116a600b8990896f005c39540c3802e030a161c0170585124600b8776876b005c43c42b1802e0ac21b0c01706c10cae00b832a84c7005c1314259802e0ed20eec0171bcd076e00b8914826b005c09a41d9802e31da084c0170211061e00b88048283005c7114087802e385a02dc0170b6d007600b801c80a301444784059835a06bc1a880298a3e070a00dc56d0aa2162200bc82f002e016c043883d005215dc02c81dd03b2210c4708187003500a6043857700b6016437d85a900b616d443d882f010e20f40a086a1011a15dc02c877503b6076465d8cef184a34a4012804700de208438b813b1bf200a20c3c8c90552227a043c01710f620bc4758551010e0d446c38259030e1d0212cc1db03b208cc0c28740810f15bc0ed81d9038639c42c3817f0465016e02d882e8037221c44b88910de2021a00bc87b105e096402c85af0b52076c2da81d90922016c3a786fb02820cdc2a886a1096e208400b882910e23a2a00bc5a90b66190c690884f1bd6076c67685af002e006c2da81750d7e32641838d2684b3203412c85a90b6a050435084d5027601642d781db002e006c0ec874f066e12dc0ba8825011a08dc3ee818c84b316a42da81410d4201642d981d91042124432186a51b0233ac12c8d28896f1544283813b01ae12da425c0c7021d096612c808680b7016c51f48478aa237aa41dc5070eb120be02c8853119120b61c3807e904718bc23d853b1b2d20361c7890e8f0b14ec2ec81fc82830e1c0a04775927624d446147199de2241a298c4ff1d2d07ce0f985308e0f24940e146af89721aba37fc19d0ae2122414a46e5871e23ea36bc1c1037e147c4f546bb834231dc1ab468d94a2263c0e389ee8c77262462a4639820e1e12248c491149917f627689e689530aac25441df83be1a321adc5590c7509361ad824c850f18e414343098dda2482167c399061109761b882ce84ab097412a44f5875e17f2254c37909e90f062b886b70dc90b362b88383074a0a0637b86bb0dfd09fe2308afa84e31bd45054087912a12441388895149a09fc0438281095220b2140ca7710ad09fe526837f04fe0a0452682cd107620bc0e68822859b293436b4281949a238436b83c084ff211c44c81cd10d6226a138c89503b607740ec827d00b21c1c41e8843055a212c0cc87750922021c4668367070a1b042a488ad04e209dc05380c91176228c3168813103a33cc674871104fe0a040d482cd0f1509c6248808703b2077442185b30b5209c4320871912a60f0238cc54d101a260c7454491871a124438c47078e0e20f242bc825148221ac42e470780b207740ec88430e0e0f040ec81dd10861b5a383c1d903ba210c02c86d7033e1c6404380590e0d1c660ee81df00b61c620a0c33d0281210e1c5898c8daf21ac46440878b6616a40ee81d904e6021c47c46a591e62322306c50b1ce1016e02c88c906a220f42d985a90c1a) (ReplayFast.packedGroup 6 0x5cc0b6801c8a872b0457a869515d514a6239896a8a27253c0fe897089ab25c44bb8695129d12ae3d484d4812f025c22b40cb82ce12aa05dc0bb0195144629b85391431139628184e48a1f1a5450c44c792360724484446f898e0724237890889cf11ec3c244cf944a132634a8a04898f252c48d44c188fa3882255c15d0039128e3768a30893f12044b6446f88de0e9407b892a891f140c00e80811c8111be4a5846592c6118e0e5891a8893158423987848887258c1fec1cd12110f4611f81fa8197032c00e43cf8c9e3a1a1e6c64f0e110e8e1d6824507160c5c1d084d704b20cac3018d9a874305640978706873f169c3c443798a1632321a8c351159d0c5e1c5831686cf3a343f743518d2a2c42014c35100510d8e2d685b10cae0a621aec11f003900a601485a086a300a4385430b87420dfc122830b0d690d0e2a086950d950cbe4b28e1518a509766c986c10e3a38e4289825c85db096434542e386f2208a16cc2e30fe9052e1d8819f07060e7c37b814b0c2e3a9c05741bf8f3e36bc34d41b58c66339c176822080e717ec16c405b80e6016a014c029095607340e4853d03320f441e788cb10da20fc09488e70abe25e47678c511142052406f81bf0dee23d432786c108f6189c0da41418aaa050436842d987fa37940318ce0837f15941e883cd079e02bc06e86a90c9a11bc2674073891e0d72014c34311da00a442a402b9a9e0132014c029005601cc47a81bf06a1033605e80cd003905c636c851080e700ac66f88f4805714ec360802907a20f3c2bc807306c6204c3c8819b0056110c23184ed065e252c0b8402b8a760f3c1e886c1005215e41b188130f22066c039849515f600ac37f80fd065e13c416c436380e6160429d8363032e06c41b386c70d2613541d188bd11820f4c27888b887470d8c29d858103620d9c363869309aa125403981cb005603f41e983a286c701cc2c083630396110c663844908c7218c0d98834889313b40fe88a91296216a221c86111aa252c27688d680e715fc2c085790a7618b403943fb9c92128a1b1c35112960d8c2b1886c86c7232c4a588e30a761b041e883cf10da236c0cd855b198e1e4440588af0f820d8a1d1c83909e220c21a8c8e709da238a015c8d510c220cc0d88afb06a60d4405f80b500550b6616c83d3106106ce4a180c70ab606ca197c53b0d820f441e788130f22066c432832f018e20e21b1c1210d2a128a197c55b19b620e40d9c723025e06ca039c3d1079e11043d7881b00e61b2216cc83909da20d213dc139057a173c25b816700f606320b8c19b10d904d61c5873e805312ac0148855026a05c447a81bf837e11a443641bf8aba0b340e588ca82e300a44734135826a239a0b5c561126104d6255853b0d8204d40cd856303961cac3f3883f0dda160c4658d4f0902236a09ac4ab10da20fc767817102d6314425b80e90b3e04d4471803d0a76244c0d688cb070e1bc441088ae836b0f341e7856108c906be67382a90e4d016623d85828053215441f81b5068600a40cb8cdf028a06c457d835306a202fc05a802b00b206bc46e853911dd06be1a1853b0a8a236202cc0a706860f441e7805911de236443488930d82066c2b3863300d71e443d5844880b3029c1e883cf0abe01640cd88f50d82072c3c887ab08c501662a1886e805700ac2cf832b037d00a60da832f0052016403581af08d2218a0d7ce0f1b9a048405383d1093e1f1c3d7846908862182035c34308d221a202cc3430982237c29f88d880530d0c01485350a1e144c3d18dad0a5223ba014c029026e04bc035805910dd01ae014812f026e04841e883cf00d6127c3e087c70f921eec3d7871304f6029c06281af10c20e8c42c41af818a02d405383430b3e0cac5d2854308c606bc46c427b827204bc09b8121068609ec43488ab0baa075c2638695116a05e437582d906c6231213dc12f026e0f342fe814910da075e2cf86d680d7218c02cc59f18a100a61a183d1079a01ac46f88e510c623542af8029122606b402c88bf07160524378888f0992375c6734029817e02d4014854280d70d0c03588ef11b221a40eb80bf016a06bc01488c483af0d0c1e885cf035a22ac1c586951126127472481d6835f0d0c1e780a7017e02d4062832b112628d4319889d089209ec40b406b89ce1a1c43788dd00d602fc05a83fa80d70f341e781af035a016428f83510292366c06f847300d51a1e2af83d1079a150c2e781ad07161a1c3e684c90292016442f885b0de2131a343c3d10d0e364c24e8695114e229444086f119cd150e05380bf016a03141fd83cf10be216443086f11009139e48980bf016a21b4014c32b00510cbe0da832f009a23d2260c5370a722352197c56703360d0c1e883cf0d8213046d685cf020e14d405387910f1a20343d588130d5205240a7832f08c6072c44983a311b1118e1e78889074622f2197c32f127e22c4231888489831b0c3608567033614a43d184e7101a053c2a184c1115d150e13588b28a530d0c46f84c1115506d61a1855b107e03f46a780c71b5a37344a18723025e06cc0da886911de159446f88ab033613020dac1210a5223d442f86f10a8506ce0d983510b3e06fc4f6815f036a0caa2cfc0ed0b3d17563e7816f0b3f03a400e454387a2218c2c7885a8a53157c27381cb119d139e0cd81cb117e))) (q (ReplayFast.packedGroup 6 0x147c310457d801e39e2295ce090925130e1b8839d04a90d860cf83b101ba02bc62883611d9d0db627e86b484cb15243608371015a09946738813103a1e2c3888d7c8547031c706424d849a0a8a132c633015a099467341d1870207421aec08303060d72164c6150b46372a12fc76510361e7a072c0e5079d0956120862f0d82097c164825506d90b2e2ad81d484bf1b043b082cb0cb2097a203c353023d0046008800d02e90d8630b8754854330ec40384071859075e2be8a4e82cb05940ad81d880fb075c1b082a100fa1bdc57841d792fe075a1b0c5b10d36130c150863f01920d842c98a5e86c33b3c0ac857505420ec42fb894b071a18fc0648dc10ab2013c0cf86890a560d8431c890286c3195c39341c18656148428f81c303820d64076859f06c2047a34dc5b10542130c064863f0a5e368a018c18b011a00c231cc0c308ad0a861508a5e8c0f023c284819485430a842fcc33f03cd16e60468da88b6f0ddc31880ad079a376469b436d855636aa0a5c14b18a10a8657882a115190bbe23c8a3685430db415085b108a63b3c62880e90656020c1d885750bee0fe417780df059e1bac2db81310bf21a6c2dc8ab68bf30ec42ba8325032a297c6cc82e90fb916e63cb876b0b7116de17782af07661b7434d87970ed616da2dcc2af079d16de1e78ab68b630db4516445788ae0e3e1ed843500390db61c7836c80e30ffc038438f871e01fc261cb0b076610ec0eb43c7811e130a1afc2fb0e1d0afe1ac80b386be0afc05943b5885a12821a2c0e9011a04c40c54275848a09d431c41fb86de0c9c12e890483af07ec58540f1848a03c205dc0c50b3e075c0af80ba84eb0e2c18b80c5035a1d2c097870a845f0314117810e83f707ec57841f5871a091413a8dc1075e132c0fa80990caa194c1a2852507690a1619e8d8483f707ec1e382850c5a2c7a078ca3513760eb4078815902be17e40ec874a869b083408980d3066e0d322aec6fb059d0db60e389de850b297c31a836d12f202342ae85b1145a02342ae86fb0b720dbc2a282851026206c3a287b50f5e071c4da856912b2029c3a580df09d21c242db89d88b73071c4f045b18716041c38e83ef018a16c408b81ac8abb048c19b820d1cb61c0c2fe860705850db631a855d0df60db22aec5b90aba0ab455b455d838e1bec2ae8741134516e655c82ad0df6071c4f0855d8aae041c1dfc6a11c9d0ef61df83bc890b121469243c783f60f1a1dec3bd19f112161dc8d38888f01ec00e43d188ea1f2a1e3c34b0c8e16e437d8a8d055e34921b6ca2d059f15d41d886aa83f70b3c0fd434d81de03ac48c801c859f0b3c4bc8a2d038e0d32167c34d07a20b3c0e38a2d15a215d46288ecf076217dc0748159026207643498a5e859f2adc16386dd06da0ab40e38a2d15be252c6288b1901be15941e687b90f7e1e043ce8773078e0b3a1e8c453038e28b21a6c75113bd0ca62b4821781ca0f320fdc1fb042e071c150c9791459085e54681fb13be0ebc6e68e0f19be1a9423a842d01de029c31882af162a14fc2238a5f0f66083c3b483d1054107ee23a842d042e15d44a5846918a2368c06f80e905de0ca4546836d0a8e066462880df0762252c2ba819f085a02b4157863112b21eac3d987af0f6a1da469b81fb15620d342b284a10fae1c2455684850c9a155429982991b1210e2194c9d91336268c2b282af0c9e20f210bca8d156e0ca45164131826204f400e41538aba36b466f8cf1042e054a349c1e9067a1a4a2bec2ad1485112e277857c862b125c2258a170df217d425983150d7d1cd6275858889431594250432988ea15a4194472b8aca0f321f7c19d071601da1bac54506e90fb656486f1157d00a61f683ef005116ae37689e288670abc4f8430d8aea0ec4219409d87020e940ce86f719e2383c6e6859503ce16ac30a809d13160d941868d9c8e4f37dc14c45f981e217e451a40918122043a25dc3830dee12ea38ec38b018a3704320838b048a03141394713848a210a385c0eb01de0072383c7bd0ee10b8e32782ab05c51bfe2408561085a2a02363c48107321584216864f0d8d1b9e24086e50ece34da194c2ab04820e74216864f06511b9629c87bd0f2a35da370c4f30f090b362ae82cc8d97021408740bb9cd202ea171c6ed05c506fe37781be86eb1bbc36542eb8cde0dd216fc2eb05bd18d62fd863486e70da41b9405d88320172069c24501a50b3e1d882ce8daf0aac40a42558d8209521a4c36b0691068e37781a28da30e541cb89fa8d9718b438e46c986d628ca0d7c36f035d1b1e12082ab0521188e21b8622824f1cd409346b78cd635aa11dc33f047500de122837f006d1ad60ee81948d2f171c34b469392f636ea345c27904e61902343c65d1ab1189e21480390c0e0f9a2fec23b0bfa08ca30fc23b0466173471540379ba200dc13a43d987b207da301c5a318f5174e68783751aba198c6b243758cba19ac6af41f783ee09da139c2790ba609ca05dc01d017602921b9c37506e6270a2fdc6f30dda2bd22f7c5fb0bde10a22d7c5af0dc115ce29b89d4899f133c51844df89c6137c0b387f885f7058c2b982fb1d2917f62e68608806f00dc73745d58852172c1f34077848a01da2d6c5a307cd16862d185a70b4a0b1471445818716361a2bcc237068105ce30f80a30871038607086e682db) (q (ReplayFast.packedGroup 6 0x5641d885750bee252c234819f0366156c13d8415019a14cc6e98da708cd0bb627682ed06af25dc224896c85db00a4497894d02d6254213dc72304f60564176832a84f70eb426b81c3025e0e84293840684cf00a45344265864e26da0edc26504ce24dc0ed80d904f607344b5852912ba02b40a5864701aa3162133cecf0292314406f894b04ca076c43f827b039a25cc13382978abe038c4ad427b921209960ed897908a6252c00f827b052e06640e68b0506ae2b6c5428ae915560e640a5824104ca2c4a1abc01f160a0664229855f078a052c58b844506ae2abc56e824107320992222c16b150d0f1662880df14de16dc54c429784f625e44a5845303b627244cb899f13620a5c4de814b13ae04d40b5427b98a2037c4bc801f1296076c43f827b039a0f14584844502962c743a18357089111165388a9b0ac216da1e2c9791d9e31440a480df0abe038c00f812509da121c2c78ae702962c3a13dc9791296114c0ed887f0ac209ec4d089b3139626642398297137e052c4ee81350fbd0a5e1cc824118a2037c15486fe84f71584767814918a2037c4e780e389da11cc21685830fca1ed43dd846b0b16038a0edc5730bda25c42f681db039a252c4b9896304cf052c24384ed0abe09ec014826708f6176213dc1250b1e25da133c9510f3e24ba11cc1cd12c5076e2f68908836f13b44e840e789661b32018c1cb109100a61638031003e25e40144031836e00c4073802903b613ac13d887c83b711140188cc715fa06dc518816b143d07162408a20806306dc018884881d700444868df101b5022e50a81cd130d02260c9810501d6032a03fc13d01160652014c1b7058e164c01881b70aee0ebc014838715fa1bec48d8267052e3142014c5770f1e20ac2298491075e099c1e280290df6119c06e86850ead00a6628849101120cf401481ef078a04f47678575075e1a6434e8263053236240ed81c5047100c62f281b70a7618744fb833b058e36d403f84c50abe00c41b38151014e1d64159453b8bca06dc29d8a30898b12e427584f110fa13146d2461d836e246a222c1b713ed0f3e2b184810c5a160c3f387ad088906de0e588090caa039c0db861d12c618841e7867b02d62b9a310c4eb0c4119ee0e5880914e91876404861d03962bd232ac80910ed146e05c851b01de030c665801c8c73037c274461d95fa14ec43b42bb811a395a141c33d05760834089861d0e76007407582828c4309ec3c943898126064a09ac13513b50d5e54584ed150d0ba67788e670be610a20efc17f1d9d076e1c48575075a0ba40ef81da84e713c4403402981e603d4014424d84c60932059c3af09960e1406480b306ae01da059c385048a032405c85c504f209cc059801c8173092c075843501720292059c0ef0165185e170864285eb10146a442d98906356a14bc3ad033e037405782970caa0b62017c1ef005e25ea0edc3ad033e1ac40ed82f48b8b09141c287ec8b63019c0394593803e246a29dc33b03cd146e086810b00f6030a03fc80900fd14663868308888f020c22344318a060ae40478759021a10be0d3819286cf0904155836706110fe629d853d130d0f3e4168cc70f1d01fe00f83cf07f2072c51483f9039a072c03f898487f32bbc50981c9138201fe1c380e700fe173c13d80bf0a060f821f6ca13039227021bbc3770c6202b437343d9855a0aac4f943cf88de25ca1a2c03115250c5e3768930848712044a0416f811a316a018c01f02de27ec0e489a5128a041c01841518a760c2424185d88063363c1ac891706760df409c831702a200c4046824302190c5e19d837d0272244c01880b5017e032a15cc503126505be00f89fb03962a7a014c1310329007e00f80291526179454f4029803e00a415c83b10aea314476785f701d205641958083068a2b0416786f702de0c5a1d4c03f07b10c5e62880df08a60c5c5648abd0d8e29aa1a2c5ed05710c5e1718a68857300a44a742b78d1e0b12014c01f07620adc6c7802880e701cc7858298805300a41fc82b884a331442ba83b104a2185c6c4829885733b3c62880e906561cec52842b78bca007c4b142938aea0ec42e2829905d23bf2148c7bd0f6236442c1413589da275200fc135003e2a4a09ac593003e314406f83950766073409a82930dd61bc406e864d056e26b423480bb14d61584239842d05210ade1f6846913550a4e0e68ecf02b20ec42ba85f712960a4c4d68acf08d202ec25b8ad514d22bec0b584ed15950a4e5638135836626b205dc13503aa0c5c097852301750a46154883c803f007c2c985b1039a26920b7c1d9021d00a61d482bb0f9e0cc40b0829302de0d1200fc593076215d431c84691296114c6288ecf0bee0fe4074815902620cac16786eb003e076434981cd131d007e00f80df0c4207344458561072a267442889db136e0904327847b079e0a443b8876f0ed6146428d842f08621ec43fe872508da19f433d82b7057216ec01446398c721bc42d881cd13c518e62ba83b10c72314476785f70cb303a40ac81d919960caa31cc575076216c46288ecf0bee03a4098832b010617b40e689e3133a273c0d7816b064a35ba310c2a90e7628f22f6cecf18a203a4195808302b20ec42ba85f70186043a2d8cdad0b9e02fc05a81c08b27164c4a743fd8bda0ff22b9c53d0ae5164e1fe85cf1b5a) (ReplayFast.packedGroup 6 0xcc5128059009a028401984f305660334218405980b201340e4813480b30134019887c809b013405083a5006601646a780f713de158c18b8a5880b30134050809d006603d419f8059027605040e489d48283158c273413b930a2894092858f086214540a882b280b300cc0148058809b028402683a5027603dc531413b806601340a08a3081eb00cc48f40e5806627ba02cc0f514090136050804d01ca15cc0e480a1027601644d2413b870637144c740e581420394026cd4f0099039604e80a1006615c437b82810b2a287c4c2837713f5027604e80a102760e9407b814b01ca158c18b8a62829702740728033029605ce2af8a2882970c5c518413b813a03940198029029604ec2b181c9062e278a09dc13b0abe26045118743145504ee09d8317130d04ee29c843b062e071409d8a268297052c2b181c9062e26ba0a5ca010abe0c5c503409d8052028404e814b02e3072405081e702cf0cfc4c7414b81ca00cc0148a051452157c29c8985144a120409dc73d09690396072814b02ce00a4050813b1a9e2c142b180a11a9e139c5874167829602840728d4f0f4600cc01489ff1432288450d8695090e392c184414b81ca0284014809c8277353c56340e581ca00cc014813b039203940148033027603d40a0856309ce27520a0c1c913c504ee5028a25145226145188125036d039605080e503ce0cfc0e4898e81eb07244d640e5814200cc0f380cd867e27ba050c0cd14ea03344b180cd01ca028401980290aee052c36181730c6603d409d808f0282192c2a181670afe359c16b810e82770acc09d81b50f8504ee673881b0f5e20743de863302e211f43ef86e50ac6029c57d8a0c81eb00cc066814b02e603d4673881b0f5e18cc05083170f2604ec0ef875e836b04ec3af80bf0955059e32386fb0c6235c427e816682e703340728ae6829703340a58af482cf192c2a18d8081eb157c2b18a0e819b072c07a80cc828304ec0b9875f07ae02d406540f5839603d4019891a81eb072c05080f50066059c0b98a25006605040da89ef19ce20743de881b0f5e18cc0ed81df814e08820b3c033014203d40a081b513de339c40e87bd10361ebc319815d02ce12dc57d8a2503b705c404882b2836b052c0714173827613f424481b10ebe063c0c68353016a01ec1ae417188fa14e426085170881052e05080e5009b337c0264141806603940e58a1e82270e4c32f40f58142039401981cb01ea04ec66f875f014e28c40da8a1e81eb072c01980e50052144407a887d1462044c40c87c5144a132424e84871451044e67389610a1e27fa07ac0e5009a0282079c4770dc10396072896301ca00cc23140e581420a8c52880a1054600cc0e589ee81c700cc51840dd8226146a06ac193031614240a340cd806627da02cc39d0556016438380e4815f0f6421940598ac20162055c03300522812050c0a100660fb2050c0330061025604a89fd039226a204ac1cb039a25f2019c0330366028406681970296127c32380d901aa18ac62c40739cee0a62019c3b10aea06cc066803304fe076a019c0cd015e0a34066803307ae1242019c0cd01563144019848905f500ce06680a10aaa06cc62880dd053203d403980e30066025412c83e302260b82071c1b30142127c05589730532114c170861304e620da06ec575033e05cc299848d091609641ee8262815702840d980cd18a203742be8afb0155037606680ab015f2bec01c84908157033428480a103660f2c05080ab108a03340d984fd12e6157c27585830fca1eec05581b30aee033423386a909fa25cc2af850909d63b3c0a484cd07d620da055c0ab003e06cc05080cd0aea0ec42c38029093e134c67a814d095a12bc1698002815703342aa84690aea0ec42c384fd0a1231440ef80a1036602bc07180dd02e217d4329829d06a6050432280ab05c1038e06681b30142077c62885090aea0ec42c38469015e127c0798555033e1b6425285330872169430d86130ba502be14c829d0c3e20aa050c0a11d9e05642ba83b10bee3144229814b025203340d980af033e0bb429683db09223a0470082c90532362430b40a1819a06cc2ba83b1015e028411c8c50815f2bec13d84608143038c057802901420e440d98ecf0762067c07d843e81c702bc01480a1072203341d88ecf033e03ec1b2824b01c50a3601483910aee1bec1b040af814202ba0b0c161051902be05785770df5028676781b3058a0334014816101f61a0417082970aa60ec42ba819f082a0b7415885f501420372162c0cd036600a416242ed8aa60e3c29942c5815e0a641d885751d9e114c0ac829705ba12cc16280a0852f0f6c248423989fa12241e982fa83b7076c0d98238814310d40cf8d9b08c202843678e0083b724240d9cc5101d23b3c195816b810600e4087415f89e2054208bc9cf19ce2672071c15f02b21fea066c1db129605ac4b9855f08d215dc06687a301c606cc5828117103a1ef43f185290b0506ce2348b16822f339c54340e38aee076c0668453129606cc128816b12e63b3c0a48c5101be0ec42348575033e00a423080e30702244c1b2811701f60d8a0b5c1db076215d42fb8ecf02b212dc6288ccb0b3d038e276855f003e14dc14b816b01c625bc4aa87eb0e5105ae4a3892d02d625020d9c57703b603344a5846912f20bb44b940cd9d9e)))) (q (q (ReplayFast.packedGroup 6 0x110a018c0a10062003c232402b814200c401b800f014202ec055802b006e0e8c00f40ab806e003c05540bb91fe07344a440ab9292072c4884037806e02ec00784690156119205dc0bb014200c42378037071606c406887e306ae25c201bc0a1001e00c4221400f8156003c6da894f001e0e9416380e3033e15d44bf8ecf18a202ec1bf80770616013c07d8119053209642d083a30ca6033c3208036819f033c03a8dd081c7003c25d80e3093e1584050802b08de25cc420896d098e051464a85830fce364c36f897681c702ec06884c6817b0ccc6b486fc801f25fc05e801f058e02ec1bf83a5014200c42298ecf02b215d42fb8c51033e0c340078365024e0d8c0b040bd817602f407180a10062246c050803108de065c3f180d10f4625cc2af896d093e25c43c2894f0b9e029c1e740e3814200c44bb40bd814200c426340bb814200aa055c031014302ac05086eb08b224aa055c0ab0142258a055c5fb01421bac1fe84630143028405580bd12f202ac37585950175028605580bd01421bac2ca85aa817b02ac05089790de60fb2055c0ab0dd60b3c050897f0b5602ee0e484a281571bcc05083ed0dd60b3a050c0a10ea23874375815281431bac1a785fa811710b425087ab0f9500fe3a48653078100c601f81c9006100fe015803f01420e940458de313dd0286015803f011e02845098c511d9e043c07480c10655022e1bf897f18a23b3c074832b01820f541d440278656009a01fc03f0056022c1d28de314a900fe01881c90056022c1d28de3007e13c4055403f811600ac1d28de3007e02ae4f783a51bc6252c52e403f811600ac4bf83a51bc6298c24180310a7a157c2c187e71b261d4c31289ef18a23b3c07680e902b20cac0ec803f04ed022e0158031039a022c0198a5081430734018408b8392242a019cc511d9e03b40ac81d91c1900c6015822f005600c41d28de3131d00c604580330062028405d856300561d44083827503aa14d40558ae7017a2bd436f88130f6a085a05ec481154218b406686de817700cc0508a1281572afc4fe8ac3068a18b42b18481042e1edc3d687ca814300c4019808b00561d4413a81cb143e27ec3a08a30806300c44e0404d86de301a002c3af0112132c0fa870b0c4a18f415f80051b6100c60188033805602ec4e0802b0176314406f845301e20134019856104ca0da44d282ad1c761e5c3da83cc806700ac05d80328117022c01580d11381022e04581cb005603444c2408b887600ac068803380661b0c2bb808a813b0da40894095867a05ba044c0c10b89013e08e82b6806700cc0e68ae70392073401585770112013c50a808b81e21572027c1c9009d022601582c7009a2122019c033139e00ac044808b06e6270c0e5898701e2269c2b0847b0c9e0ab44a5845318a23b3c4ee89b901be052408987970f361dac3da877d05220a3c23682ef0fb613b410184bc8117219c027c849005618fc0648559071a3704027808b18a23b3c076815908ad022e47e83b11206252c22985750cae37dc3744089809a0252019c02b058e01343f880331386072c045404d81e2007a019c0c9070a0b1c31f8dc1003e219c4c2402b809a00cc01581c913ed00ae02680a10056065c4ce404d813a0724050802b011200ac02680a1032e023c4af810f01360f4c14d404d813a072402640998c76000a026c04d014200ac044c1971211013604e81c900660acc05080bd074a0cfc1e18355011a013404e85630056065c24180e5047a1804071862f061202ac0a88519103613ac1558801032a276c4d28679027e04cc044864d01310396014814c81c7065c4f1404d817a028419f802b032e00a41c186fd1cc2053402640bd8142027401581c9032e263a04ec033013a246a055c55f02bd027604e803301560b8c4fd40ab8142039422c86f701c5027607280a1067e00ac0cb803308b21bdc1fc80ab06e20274184881d0e221ef405e85091b0a048409f81330e161d2c05381a9130902f60508459074a0cfc1e18d69100600ac0cb80330dee0fe404682b3090602f40ca8193027e04cc0ee870b02ea387c36c84890ae2137a05ec4eb09fa05cc2c1409d88b21bdc518404d811a08f411985f31bd20054006806500c20354082860906b62432015c04d150e00ac0268938805702740508d4f005602f4026853715222a0c0fe84810c5a033640d87af0f9500ae04e802b014102f60268266813b02740e4804d1339027601989f7009b01344b8813502821a5404e80290142013407980cd01ea158c09d85030c9618bc05e8647093e359a05ec3810ab61c8c6ea8d87017a04bc00e80cb0efe24aa0a0c029009a253a09dc38112e61f8c4a781b70f0a0c5c090880b1226156c053836704863714493413581e601344bb40f58066013448d40f3814217e4026892a813b01344b4804d006600a404e891b129e158c0798976813b0284066804d1caa15dc166850d013903360268033098d027637b82d880b310bc0ca404d809a00a40508059067e00ac3258a5b01420cfc01480a103a2353c323809d14c618bc1848695103633946908a590f5e095c110409d8052291a02cc0a1009a0e046ee404d813a07244ea809d00b201340508033005213cc06682b30392158c4f1830910261d140b3808f078e0ae40a4815d02d2051c4db80350736390a066c171013b) (q (ReplayFast.packedGroup 6 0x166424b856f1296314476785b101d205640138447019a0b3c37c80fb0a0a1834285842915321544149803d050a00ca07dc497034a2a92066c49701f62aec24b82cf0df203340d280fb129616642b78aa506f22aa421d81ed0c5a1504243856508ea10b45f6874f153d03360d280fb1296125c2b78ab515460de4282850b18d22a9c5558a9b08ea03320d2c94b092e06941f58ab2834b07ac628849701d23b3c013894b0b6211e40ac85b3092e2aa439182f3018605ec62b81a5190d07ae07d8497157607ac23f843b1d9e125c07d894b0b6216642b7862d03da350441d83eb155507b61d886030c2a0a646c482e10c8107ae24b894b18a2037c767814908fe03ec0f582cf0df22a7c066c62d0a7e03341ba41eb88962ad2081c10300b1079e2d186488087010c0248c7483bf0cfc07641dd8c5e36543cf41db801625ca017c02f049e00720ebc07d0df503d61d78245059603141c580f50609016e0f8805a83930e141b2834703e603040e4416d80ee05040e3816c81e718d437d819701e50746015809d039b071c07141cb85d6174c33386751ae507261a985e6838b05f41ae41bf801e0dbc56c41b7884a39120dac56d1ce61622007c00f083906c600781d680fb003c03e41af801e1a820d4c00f1399068e007872c833f003c1a54197801e1b720b9c00f14c905c600789f882df003c55c416d801e27820b4c00f1615059e00784f682cb003c27c4161801e2b5a0afc00f15c1054e0078a8882a3003c576414d801e2c620a5c00f163505160078a028287003c5084141801e2bca09fc00f15c904ee0078acc826b003c569412d801e29b2093c00f13e904660078a72822f003c51d4113801e293a084c00f14c103be00789d281bb003c52b40d3801e2a7203bc00f145d004e009870300ee1a5c06e8277045a0834161407780ee07b4381820d066e0b0a03bc20d066e08d2009c013018a028a009c0d3041a004c136802d066e08ca016c09b020600b2009c70301a60834122801301de005c0ec82c100ed004e04d80130e0239bc01685a903d61cdc2e3823681eb091430c8dc0803f1af400f40e789fe20ba06ec5c70e6d02ee2e6821c815f17f4308409d801e277a045c0330055021e0cc8547011500ce007803304a601cc03e89df0722003c03e8b1f04a6071c516897908a60d842f68ab70dba1bac0d78b0a80e7384c0198253072201cc06e8109010e071c51885490dde0abc317879f103e1e7404e8a0901762074388881b0eca0abc1b580ad04c206a41688348810f06641b582530da2071c4fd8a31015e1bbc04340738b32125c767825102b201ca06ec56d135a278c07389a5092e26141cb80dd04ca068c41d86a281bb26b44f180e7134a0abc317825301ea03744c740f58dde273c08b881b1002263c0468e5b0c0211d433f40e78c5e1bbc1ca82a9048207ec12e89b70f32166436489850336130a05dca1f01ba27ba043c255037d01ce62883b1033e01ca019c00f00662a2c4ed8b19038e044c5144033801e021c4ef8a8d001e071c516803314bd021e04380bb092e16640cf83b11d9e31440ac811307220944039c0e700e502ee0438119024e03d40438119024e15b441d86ef0d82071c5128565024a121c05d858f0a9a1cd2093c99d13c615b43778127130a166424b89b7134a0ab4394883b13a9049e2b68127134a278c377883b13aa07f44c78813069a1a9c3a28639136d049e4f186ef055a0e5c4f1883b0d4627542a08487127a07f419282651032263c3e2808d021e0594258849c823b023c3084119801e26b45348ad1038e2814089c5b31d9e196462840bb8a9206645128a1f024a121c0fe8813103a1e4438880bb093503d60e38a30810f021c07a4109838e2812043c00f00fa021c28381ce810f003c1c6807d04e20e342a786f50daa1b4c31b8903010e18544ca4107811a292a07ac0f501f7003c03e8497094d03d64fb81c7133903ce007864b0d4234ea078c00f1601028e00589730143211c018409f801e0efa027c00f15bd002e0058e250061002e4a7800b0dd6006e01885511dbd002e01883b70062154470180310ada384c0058551014625dc4b1804f12e21a544ab891b07260e8c00d404f92e20e5c2b3819b0d82067424386950a8207f44098791085614cc02783ef0037255c49c83270345002e0188599123600c42b685510b1a00c400589630ace0284051893901e20d4c1aa809f0a0e006a04fc3970a26204c3a2809f125503c631782af0ace066c2b680a3074e154425c819d025a06c46c380a712e204bc24386950a8214742f5842b047e14ac299409f874e083419b831b063a052436c82a70375002e018856d01460e9c2a884b9033a0e2c12281090c0a03440a28d871c12005410a84930016027c6e440ed801e297a072c00f1519038e0078a2c814700c471280a3129d02ae0078ad0814712e405580311d9e05641d88c510aa215bc0ce846105ba2bec05185331b4e0d8c24940ab923600c42a88e03015600c42a880a101c6142c74540e3872e066c4b8894512d21bbc156848709de24f42c784c30242160449c40cf801e2ada05dc5410d2a10f41fd8342815700c41db8962814325dc7098030806f003c58a4031801e25d2015c00f15e100a60078b1e803f05b4271400f805602840148031076200dc00f84cb12f2003c62882590286) (ReplayFast.packedGroup 6 0xc34181e503b10156003804b0c0217842ee8ca31972028411e832280171804005800300d2328c033805480d3001c60b804b195e07ec00580030c02028411e83231972177401685bf00cf16ec0ec867119663b4c65d402d800e305c0258caf03f61fdc7588ea08017001c60b804b195e07ec3008cb70b7a002c6558067000600b411e805519460ba42ff829e80ab001c60b804b195e07ec2f080690b7d00b60038c17009632bc0fd80a1194617842df87f71d62081c0bc8c788017001c02c8c16800f01b420c8cab084a32c42ef80070006012c65781670fa238dc22f821d18c6117402a8cb51946024c144400780da023c0368007083232aa003c04b195e12fc64884b9016201b40bb8c790016020c09e80d7005a001c627402d805a026c0d0808081070884036c04b03d50176049807a80b3012c65782150276012c6578059192212fc0ac8049009616440ca8e511d4101661f4806d0096000c05b805d0b9600f40bc845f18c6016408781b500610176024804b195e31e401180710e361f4c041805d196e12640b2408398f2008c001813b07d201b40258caf1922064408d8ca308be020c17f8c6280bb04ec025806d0bde061c38a8e371b3e012402e8681097205640ca859080bb0bf418c805c82b304ec0248159009632bc0ca87a50fa6059a0cac21d0bc61b6465a4159819a32ea09dc04b195e06a465c405d8e72328a025c05d0a16012a034c7f71d620002025c05d0846012c65880030a1200c408782d70cd232ca02ec04b1962000c10581ed1956305c3d3817f031206143598cb9192232a463c8cb705ee0c0c16a806900ba140405540698a0e13f402780690641012e0e18c170096141c0db404b8386305c0ca81c3182e109c0258cab0d6632dc4638c79036e32a417b82d509fa056409d41c38006012c65584210419012e0258e6480a300341f2404b8cca324420d8ce30412089c65181c3197201443ad8e9b060e17a460b804b18c6231c35d86af18f1082676182328387106c356404b8cca324402582090eba3ac41188c170422231c63c4183819a01f437d8cba82fb33244f4810c823f31246b0820d1a9902d62b68c8c8107089411380b680e71404039407b831203b463480830d1a03b405181830aa2361c1a98c53031202d406b807a810705f40768183031224ac2b781c306b23344041859f01ae047a110c08f006107ae657800303d607f46588ce31955059e1ff816682cb0ffc0b2421d87fe0fc2013c40f004d085e2058026842b1024013420d880a009a105c403004d07f6200802683f7104c01341ed8822009a0f5c40d004d01ce1d9807283b331bc106401f8ae2007a019c3b30065030606086ca817717cc05d41b78b9606da0e5c16f120103be2a0854901dd07261bd86c114a61e7a0d0c1a10a9a14cc2b78e4c838b0434018419d8396174c0ce81fc82e739cc0b941b984be12a203ac4d909b601d20cec5d30cc219a468f410b83b21c2c085401980320054080419b88fe009a0cac42719b905be0fd854f00610336018807d019a18d20a8c14f02a1033637580cc82b30fac0134155836e212c1f340b78852065401340a1814205f408780b702ba0194086809b00720072050c0b7014202dc0b18311006215ac06b81550e31029613480a482ab0cfc08141378cea35e2098c6711a2d040e0dc891a816f3784105817d085202dc013c2b3004e25a205bc20b02fa0652059c10f021a02dc3f040978206043a044c1df010f0e946e3406b8a9205ba02bc06b035e150c04484cf010e015c2a88e8b0a160cba043c1af0a86022426784d503362b5456585410a9a37ac01980c7128607547458351033a1c8c534850b090e159c0ac862f0a3a1614215809680d706bc56a8acb0d8201ac4d680b302620d443c1856d0df229a44f28ac70c66021a098c50118d102ce0d7856d18d21be428589e5158a11c4563406b929e02242678569033606bc56a8acb0a821b040aa85511a9e07540538deb158e29a41a8842d0c66121c03540898366253a02bc1c71359005e03181310af5001604483af09961c2c122800501660e1409b8057002e07220a5c14f029506f60f88028827304e41c385cf05e225ec0c580b5017e0d6403287e8834b0ebc126407b80f607120cac19503d606940f68c2e810b02140de405780ae04320fac1f514c502f605e86f9063d08366498cb08407142c3ac808f0207040c08640bd81da02f436241fd9a2e196c68c41fb8a9e01f20faca5b0d2a291a0f9c20d01d907c603e8030815b1524056816e83db07ac2018c4483d706540d2840d080230c20d2c411081e0bd20cac2a1100e104c2048d3e81af148406b417389f614c41f2416f8c5a0b9c3ba415993ca302c297413d8a46336209bc247016e029421b868a82530ef424240f181e20464156817281f70504156816e81e30aac15780d281d334943a38d1c819b1164076402781e203ec57180f11c2603c42b783b10bee3b3c0138159025212dc629402781e2009c0d280cd1d9e314407480df02b2111c5818395138a1b5c5258a7a804f03c44a580fb006631440748ecf092e009c09e8159088e07ac4e380cd026e06041ef4137834a0ab406f8195064a38ec3cb87b5026e1d0457b41eb910603c20d2c6ef160504de57f872b15f104a62d9856f0aa21a9409b859f13d903ee0948314819b))) (q (q (ReplayFast.packedGroup 6 0x11607c8045055e050c0a88160808b03e4093812d029e054a021c009001e08a40668043008a31343378c42808b01041d7803f0b9600140f880608087002401f80411bc2003c1d7806b044e172c00280cd03e2010c69880490106018469c404381f200240358041041e00fc0ba8115001e0ebc2e58005019a07c40218049008a020c64780618ec606843214043801200fc0208de1001e0014066806100860a746a986671a8d018600480cd03e2020c0328d50808b0b440128e990e2e1c6c6fc8e07040a0abc196400f801201ac020820f007e088c11380050452033407c803103e200040078175022a01c467f8c851bc20b446838c25008a04d409c8054808b033400482230002009474c8717008a37e40308d24808b00240f88064801f002403582230002010401f8005045203340f88071184a326c022802500de003c38b8df900c23494032c763073e13d2030c6290c5e38d2020c03f001201ac1118005045217cc300803101fe37a4078804100ca01840008067013a022c16381d701e203346128d07193631cc012806f001e1c5c6fc81e308be077201fc00900d6088c11385cb000a08a42f980cd006207c42b8803f0c12075c07f8de901e2140c2728c2519fe010403280010eda1dec0498d2880d7002411482f90389019e066803103e20414063819f0c8e01660eb8d2480ab03e40f8816c800b00242f9803103e20014113821901ea02fa002c03100aa09d40028186807f00c40eb803e800b00c40838059001201541078031000a08a40188275013a03340f8810f0182042c053815d00662bd4035813e80b30024114818b00aa083c018800503e20304085813301e5015601880090452013607c80b280130024023c031011a0472007c0f903e201dc0a5815e801300240ef800e80430aac072400f808e002419280cd01f207c4038800f00b203c4010804d013a165c2a4862f037e00aa026c84b0061008619280cd01f207c4018810902da03f40b8400f801201c40238325019a03e401881f1001e042407d816d0aae05c2007c00900e2011c192800f0c4a008404e8187009a03e40a180d3013a171c0668031012a022c02a85db0b5e0a1c09f404d8a92033407c81bf055a046a010c5c700620e2c06280210109003e018800f0716031413b802198e206b2007c32501f200c40078827045a1ae2007c09d01f2019c007802102360ab40264067813a033407c803101a6050c02a813e808f002406680f9006207c403380ed045a011c41382770e26096c053809d06fe05b4035802080e3075c018404783e200a402380e4807f0ebc01f4047801203b411685cb00ce0334317807919d203346268cf304fa011c30485f102cd011e02380cd00e21c546cf8201043e354203cc03101da002419f81d680cf171c033808718be16d2033c5c7006207c404381230b6a1cdc06480910c11002600485c700f2019c043c1f103ce021a033c0790062019c119800904de048c04880ae810f07c41cf81a480f300c40338233001201e4137810e80f301e400481f103ce191c01880670466078406680f9015e0244063809d02da165c0dc811a80f300c40338233001207c404381e7067202bc03c809080cf0024018806702ae043a033c0090b8e03e401881f100ce025c323884b0d71025e07c86b9010b07c4018891d0492210a033c08703860022009c1f1021200c4316862f01ba209c08b4009801208cc07640098062004c5258067010a002419c8610801300c40eb80f90062004c033882d0d7202140f08141013a033407c803103e205b42cb81b90c5e046c69c8cf302520024141830102c1021621080970061019e2e680850061004e2e680310026019c1d283c306fa02160d5808503fd019e00981f1033e033401881d702522bd409f81190a8a339c40d87af07a1004e066803103e2021c0eb81690026044c084862d0909004e04381690062075c06680f903e2316c00980f3032e155c0e68d38802700c40f880670756004c1c580c503aa09e428f8e8f049203820e6c62d02d9070e0f88650836b180c63641a18d021b8a0cac09d01f207320c8c2d70a12113a0c3c0f90d7105560aa859a82f3000c610820d1a0505de145895e809b1514066804c82e307c467f833d013d059e6268d6b041a35420b2c16b111905662818388828b05140928a2482ab1ffc4c9414785aa015a0a0c5cb0c2504ee2e58824826f02341b640bf800a02fa08dc0d3038e05c207cc1b3006102fe033834080fb043c05f810d031a1a94031807c8163142c28383de80e30094038409b8d0e3422049c0250e5e1c12041c0250e5e170a040c6f518cd01f605b85cb02a901d6609820b181d01b66238d5903da08346b6821f1a9501a64b285c1021d0166066805880cf114c0e84059833e191c0788d2480ab01f40a0877510261ed4194404b8cde04da016c227045a03e2005c7f30479001e16f81468007000c60f82151a01000e0fe8027183900060168cb1000600040ec86710db232ea000c007182e012c657802d196207ec0058c9103a6059c3ea871f000e305c0008cb0805b012c6578007182e00b401380028017002c6588007182e012c6578055042a1ccc6554055801632c4016c007182e105c02c8caa801700b402a8007182e012c65781fb00160f4c3008b9f0b7e16f42dd8cb7196610a403a844d08a2) (ReplayFast.packedGroup 6 0xac34082e112fe0164035864303f2006400480d9009900160428095000901de042802b03b6353c002407580ea1724038869e80eb169c348404d813224e2015c02b009901ce01583c880e3011c02b40618122000a010c021018e01dc030406d8eb20104040817702d60702019c03314a1017608f805d042e082c620405d986e07b46a2403d816e00f402e406981b200d40bb80da80c316b4390405180820142025c061009634b40f68d2e8097085c1068d32804f012c0138c89041a322a013c04b004e07b46434067925605fc0238053821e00e41f285a709a22594086805f00a600fc14a40619852309c1058c2a806300c4012405b82d60f92007c047008205ac6058da10fe6061417b8000800b011c0208068800301040008005033a1fcc0078237047a00ee19b8dde801f0104000810f00d2016c063807300b22942002c04102c9000600081b7000a003c01d8677026100ee68686731ab900160db819d00821acc0008a490056003401d800500ce359a01dc1b70d66345c6ba85430772062469a4005841619d468240018d660004002866b1a2200340334005800206dc35980611a1619b4007802b001a150c1dc81891a6500060db80410fe61acc3378669000200140c481850075019e04681f480c3346c3378d6080a30114023806707ee168c028404b80ea3042013c21704163042001c081021e016c02580b7089e3174001810f00b6012c05b8c5d089e01b4013809b1aad009e087805b0096199c0bc40038006009c0308215187e197461e40619a8219746a14027804e07f461a865d1865016e021801912c9012e011804b02f9015e021804e809b0114014403b9902346c67b82d100ad00be0518102800f01c403d841f07e617c415e804d002a024c02280610052149403f82e50176173426e860b067a0a140f781e9091e00ec02d8623005e1b6c003407f80960114115807b00f2021c03883f30be20af400a8093011603fc73383af067a0564048807f091e13746c680d9049602942eb408b929601ec038841f01261d34346407b80e217c402285cb0c1e0cf403d8ce300e101ee399819280e3024c022804b011213840b1805d02d6040a02ec5cb01150056030804d014e011404280ab00ba01c4022804b002a024c081405d8096011400a8089012601ec02e833f06be040a055c045031a058c02680611bfa05ac00c816f0126191c2e8804d05ae24a4081837f03ed029e01e8dfc810300fc00a40058102001204fc0b1000901ce0398004813b02d4002409781ce001204ac3130009024e42380048123080c002408f9b7e0012045c1730009022606b8004810f04f4002408598d20012041c32f000901e6646800480ef14c400240718b3a0012037ca17000901ae3c1800480cf0fd400240659c4a0012030cdeb000901666bf800480ab073c002404f9d160012026c4fb0009012e2b580048093161400240478a0e0012022c5010009010e2a580048083142c002403f8ada001201bc6f5000900c62b7800480571be400240298b220012012c58d0009008e2c480048043154400240198a9a001200ac005191a0014047883b00d1004e0c7818d011a01ea007c0e900961adc6b1400d9c260012004c19b12d900160048031001e03f439180c712861d640978005001a041438583bb07c900360188943025e0344063855b03e2111c05c82c90f4100160048031001e331c07e800d000a033401881f103ae06bc325809f1af6198c6c1400f801200c411781f10c8e067c00680cd006201640f88647033e003400280cd0062075c0258d6a801b00241d280f701d9002604e80f9034600340448005019a00c40f8802901ca002419a80bd019e06e40f08a7d01d90026004833901d9002607c80e3009e0e6c066808901ca07c401480ab056a0724067804f01f2038c066808901ca07c4014879f10261d1401880ad02d200240a684e901be1a9c0764009809e02ac15a80cd011203940f880290f3e20643bc837b0062001405c80ed011a0cfc004823d041e078409b8037035e049416d400d832a00aa004c0050062023411d4005800a00242f98ee103e6011c00280090be6003c48b826b066a004c10d845b002a003406a4013800a003c004804703e20cd4109801301120ecc17e8019033e191c67c8c231d421e1c38d401981f200c404888110032030a009c0cf01120082007c009008e003c078804d0061003e004800f044e00c40eb80bb008e17cc0668183184a33fc0128ea10e2e37e43828d290fba345400984171a5606a468340138b96001400481f100620c643bd82bb061d003e01881d7001202ec2f980cd18da06c40098d24800b00c40048229021e008c00485f300d6172c3048031000a0e946c7822701ee003c30381a70d4d003e0f881af014e052404e80cd01f200c440880df037a166c0078813028a1d142b481bb0736013a011c0090be601ac2e58609000a00c40f883a501ee089c6c782290316064c0908509021e06bc0538029001f027406680ef02a900160048229019a03e40f88031000a01ac2e58227044600fc020820f001e011403880431bc2306c64b8cc1199a05d4088811518fe008c74c87170e62065c163813905ee04ac02a80e5092a18bc34f839f19d1010e002803f001e011402083af0012172c11480cd03e237840218c15193a012404180611941)) (q (ReplayFast.packedGroup 4 0x24a416b8016800f000402b80010012004c040800300fa1d64003809d00d1001e00380010102000c00480130eb200d408680c9054a1752003c00100061d640048013006a020403e81770052043403080051296025c00a808f007a001c06d86bd0db2018c080802d068100260008081000605dc004816b0195002600080090016015403a400b8002000c3ac800b001e0b5c0e5400f80020184005833100ca00240018759010204340d3804f003201b40da801101d615ec2ea85cd0151002e00480010102043402f8061000605dc002834102b605ac00e40098002000c3ac8081021a027415286268003011c020800f0002014c0058037001605bc004400b8002010402380450016006c62e8141111a0a64008401b80020104023802e8017011c00081810082006c02483ab0276003c00580668037006c00c803f0049006e02080471c220144000818102f6003c0208047004e027c025864b028e0172000c0010082172c0238ecf00b600aa000c00f0082011c002801b0062043c063819103661a34005833d0001006e0208047000a020c1f0816b003500c6767802a805f019c0bf81810015003e0bf800e80570014017400f800a003c051801b9d9e040a007c0810312003a004c031000a006c081400580e601bc0428041066a0cfc19d800500ee) (ReplayFast.packedGroup 3 0x2800312c6003400189770006002c0008043129625c40018973000600244b68375102615143608007000600244b683b503322422000c03f0002008a005c0030146000c4848003038e246a004c03f000201e2003c0a300070004040810d00061d6400380b7007201c401081770112001402780190012002c00785b9003e00ca007c001000a013c00c80090102001c038892900061d6405b82d700c20d04735803b0339002e0028001009e00640048081000e01c449480030eb200e40bb810d016e018c00e80610142056c2bc40098002000c3ac8081021a001c05b803900e200840bb80db08aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24556 : (runProg 6 (evenMask 217) (s24556,get4 s24556 0) p24556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h56 h60 h76 h80 h88 h98 h103 h104 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z5241,Z936,Z936⟩,⟨Z1823,Z6666,Z1823,Z1823⟩,Z2628⟩,⟨⟨(R u76 Z176 76),Z4319,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1153,Z5476,Z1153,Z1153⟩,⟨(R u56 Z2044 56),(R Z7232 u88 88),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2893⟩,⟨⟨(R Z352 u103 103),(R Z4756 u8 8),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1369,(R (R Z5780 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u76 Z2275 76),(R (R Z7652 u88 88) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3319⟩,⟨⟨(R u76 Z601 76),Z5067,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1529 93),Z6182,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u16 Z2454 16),Z7847,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,Z5283,Z1018,Z1018⟩,⟨(R u98 Z1858 98),(R Z6822 u88 88),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4411 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),Z5540,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2159,Z7391,Z2159,Z2159⟩,(R Z2994 u124 124)⟩,⟨⟨Z459,(R (R Z4787 u8 8) u20 20),Z459,Z459⟩,⟨Z1410,(R Z5907 u88 88),Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R Z7679 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3363⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5109,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z6366,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2505 49),Z3642⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,⟨(R u29 Z1044 29),(R Z5334 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1945 u34 34),(R Z6860 u104 104),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R Z2781 u120 120)⟩,⟨⟨Z285,Z4531,Z285,Z285⟩,⟨(R u93 Z1292 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z7521,Z2199,Z2199⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u76 Z501 76),(R Z4817 u8 8),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1461 u124 124),Z6014,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2335 45),(R Z7771 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3456⟩,⟨⟨(R Z772 u80 80),(R (R Z5145 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1628,Z6446,Z1628,Z1628⟩,(R u49 Z2527 49),Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4219,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1118,(R Z5410 u20 20),Z1118,Z1118⟩,⟨(R u39 Z1987 39),Z7082,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u56 Z2846 56)⟩,⟨⟨Z314,(R (R Z4662 u60 60) u124 124),Z314,Z314⟩,⟨Z1342,Z5700,Z1342,Z1342⟩,⟨Z2237,Z7552,Z2237,Z2237⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u76 Z544 76),(R Z4854 u8 8),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1494 93),Z6086,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7805 u104 104),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3527⟩,⟨⟨Z883,Z5185,Z883,Z883⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6582,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u49 Z2579 49),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3856,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z960 u20 20),(R (R Z5255 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1827,Z6682,Z1827,Z1827⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u76 Z181 76),Z4327,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1160,Z5494,Z1160,Z1160⟩,⟨(R u109 Z2110 109),Z7259,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4765 u8 8) u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1383,(R (R Z5804 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u76 Z2283 76),(R (R Z7660 u88 88) u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3324⟩,⟨⟨(R u76 Z611 76),(R Z5073 u20 20),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1533 93),Z6210,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2483 u80 80) u104 104),Z3586⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3990 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R (R Z5300 u60 60) u124 124),Z1025,Z1025⟩,⟨(R Z1869 u104 104),(R Z6831 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u56 Z2745 56)⟩,⟨⟨Z256,Z4447,Z256,Z256⟩,⟨Z1203,(R (R Z5556 u60 60) u124 124),Z1203,Z1203⟩,⟨(R u98 Z2170 98),(R Z7501 u88 88),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z2999⟩,⟨⟨(R Z481 u12 12),(R (R Z4793 u8 8) u20 20),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5958,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2319 109),(R Z7686 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3375⟩,⟨⟨Z696,Z5116,Z696,Z696⟩,⟨(R u93 Z1591 93),Z6378,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2510 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R Z5353 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1949 u34 34),Z6871,(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z2785⟩,⟨⟨Z289,(R (R Z4542 u60 60) u124 124),Z289,Z289⟩,⟨Z1309,Z5623,Z1309,Z1309⟩,⟨Z2211,Z7534,Z2211,Z2211⟩,Z3182⟩,⟨⟨Z512,(R Z4827 u8 8),Z512,Z512⟩,⟨(R u29 Z1474 29),Z6030,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2339 45),Z7776,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3472⟩,⟨⟨(R u16 Z781 16),Z5158,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6466 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2550 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4235,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,(R (R Z5440 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u39 Z2000 39),(R Z7087 u104 104),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u56 Z2852 56)⟩,⟨⟨Z328,Z4687,Z328,Z328⟩,⟨Z1349,Z5732,Z1349,Z1349⟩,⟨Z2241,Z7560,Z2241,Z2241⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u76 Z548 76),(R (R (R Z4865 u8 8) u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1501 29),Z6114,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7810 u104 104),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3534⟩,⟨⟨Z920,(R Z5198 u20 20),Z920,Z920⟩,⟨Z1765,(R Z6602 u104 104),Z1765,Z1765⟩,(R u49 Z2590 49),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5263,Z969,Z969⟩,⟨Z1837,(R Z6756 u104 104),Z1837,Z1837⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z186,Z4350,Z186,Z186⟩,⟨Z1172,(R (R Z5506 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R Z7308 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2942 u125 125)⟩,⟨⟨Z406,(R Z4771 u8 8),Z406,Z406⟩,⟨Z1394,(R (R Z5840 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u45 Z2299 45),(R (R Z7664 u88 88) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3337⟩,⟨⟨(R u76 Z615 76),Z5091,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1552,(R Z6246 u88 88),Z1552,Z1552⟩,(R (R Z2487 u80 80) u104 104),Z3595⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4011 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,(R (R Z5310 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6850,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u56 Z2750 56)⟩,⟨⟨(R Z269 u8 8),Z4479,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5572,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u98 Z2179 98),(R Z7506 u88 88),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨(R u76 Z488 76),(R Z4802 u8 8),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1442 76),Z5978,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2326 109),Z7704,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3413⟩,⟨⟨(R Z720 u80 80),Z5131,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6406,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2515 113),Z3677⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4177 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1091,(R (R (R Z5370 u20 20) u60 60) u124 124),Z1091,Z1091⟩,⟨(R u98 Z1967 98),Z6950,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u39 Z2803 39)⟩,⟨⟨Z293,Z4567,Z293,Z293⟩,⟨Z1321,(R (R Z5644 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2219,(R Z7540 u104 104),Z2219,Z2219⟩,(R Z3205 u125 125)⟩,⟨⟨(R Z533 u12 12),(R Z4836 u8 8),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1484 93),Z6050,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z7790,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3493⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z5163,(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6482 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 (R u98 Z2554 98) 113),Z3725⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4254 u20 20),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1141,Z5458,Z1141,Z1141⟩,⟨(R u39 Z2031 39),Z7092,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u56 Z2857 56)⟩,⟨⟨Z334,(R (R Z4721 u60 60) u124 124),Z334,Z334⟩,⟨Z1354,(R (R Z5744 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2247,Z7625,Z2247,Z2247⟩,Z3280⟩,⟨⟨Z556,(R (R (R Z4886 u8 8) u60 60) u124 124),Z556,Z556⟩,⟨(R u29 Z1505 29),Z6134,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7826,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3542⟩,⟨⟨Z924,Z5208,Z924,Z924⟩,⟨Z1789,(R Z6614 u104 104),Z1789,Z1789⟩,(R u113 Z2604 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,Z5278,Z984,Z984⟩,⟨(R u98 Z1848 98),(R Z6798 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u113 Z2708 113)⟩,⟨⟨Z218,Z4378,Z218,Z218⟩,⟨Z1191,Z5535,Z1191,Z1191⟩,⟨Z2152,(R Z7340 u88 88),Z2152,Z2152⟩,Z2979⟩,⟨⟨(R u65 Z446 65),(R Z4779 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R (R Z5854 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2309 45),(R Z7674 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3353⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5096,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),Z6274,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2494 49),Z3615⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4027 u8 8),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1039,(R Z5321 u20 20),Z1039,Z1039⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6856 u104 104),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2770⟩,⟨⟨Z277,Z4515,Z277,Z277⟩,⟨(R u29 Z1267 29),Z5579,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2189,(R Z7510 u88 88),Z2189,Z2189⟩,(R u127 Z3038 127)⟩,⟨⟨(R u76 Z497 76),(R (R (R Z4810 u8 8) u60 60) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1450,(R Z5998 u104 104),Z1450,Z1450⟩,⟨(R u45 Z2331 45),Z7726,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3428⟩,⟨⟨(R u16 Z729 16),Z5136,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u16 Z1623 16),Z6430,(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2522,Z3683⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4195,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,(R (R (R Z5387 u20 20) u60 60) u124 124),Z1108,Z1108⟩,⟨(R u39 Z1978 39),(R Z7011 u104 104),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u56 Z2841 56)⟩,⟨⟨Z297,Z4603,Z297,Z297⟩,⟨Z1330,(R (R Z5669 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2230,(R Z7544 u104 104),Z2230,Z2230⟩,(R u127 Z3242 127)⟩,⟨⟨(R u76 Z539 76),(R Z4849 u8 8),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1489 93),(R Z6070 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z7799 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5178,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1754 98),Z6514,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u113 (R u98 Z2558 98) 113),Z3735⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4294 u20 20),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1145 u88 88),Z5466,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z7203 u88 88),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u56 Z2861 56)⟩,⟨⟨(R Z348 u103 103),(R (R Z4752 u8 8) u20 20),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1358,Z5759,Z1358,Z1358⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7638 u88 88),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u76 Z594 76),(R Z5057 u20 20),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1509 29),Z6150,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2442 16),Z7836,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3566⟩,⟨⟨Z931,Z5230,Z931,Z931⟩,⟨(R (R Z1814 u97 97) u103 103),Z6634,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2614 113),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z953,Z5242,Z953,Z953⟩,⟨Z1824,Z6674,Z1824,Z1824⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨(R u76 Z178 76),Z4322,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1154,(R (R Z5478 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u56 Z2047 56),(R Z7235 u88 88),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u49 Z2895 49)⟩,⟨⟨Z380,(R Z4757 u8 8),Z380,Z380⟩,⟨Z1370,(R (R Z5786 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u76 Z2277 76),(R Z7653 u88 88),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3320⟩,⟨⟨(R u76 Z605 76),Z5068,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1530 93),(R Z6186 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2456,Z7850,Z2456,Z2456⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3978 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1019,Z5292,Z1019,Z1019⟩,⟨(R u98 Z1859 98),(R Z6824 u88 88),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z233 65),Z4426,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),Z5545,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2161 u34 34),(R Z7489 u88 88),(R Z2161 u34 34),(R Z2161 u34 34)⟩,(R Z2995 u124 124)⟩,⟨⟨Z466,(R (R Z4788 u8 8) u20 20),Z466,Z466⟩,⟨Z1411,Z5935,Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R Z7680 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3368⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5110,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),(R Z6369 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2506 113),Z3645⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4126 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1056 29),(R Z5335 u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1946 u34 34),(R Z6862 u104 104),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R Z2782 u120 120)⟩,⟨⟨Z286,Z4534,Z286,Z286⟩,⟨(R u93 Z1293 93),Z5606,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,(R Z7531 u104 104),Z2204,Z2204⟩,Z3158⟩,⟨⟨Z502,(R Z4820 u8 8),Z502,Z502⟩,⟨(R u29 Z1470 29),Z6018,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),(R Z7772 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3458⟩,⟨⟨(R Z773 u80 80),Z5146,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6450 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2529 49),Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4227,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1119,(R (R (R Z5415 u20 20) u60 60) u124 124),Z1119,Z1119⟩,⟨(R u39 Z1996 39),(R Z7083 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u56 Z2847 56)⟩,⟨⟨(R u39 Z315 39),(R (R Z4663 u60 60) u124 124),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1344,(R (R Z5714 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2238,Z7553,Z2238,Z2238⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u76 Z545 76),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1496 93),Z6094,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z7807 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3528⟩,⟨⟨(R Z904 u20 20),(R (R Z5190 u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6586,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u49 Z2587 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3857,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,Z5259,Z962,Z962⟩,⟨Z1828,Z6683,Z1828,Z1828⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u76 Z182 76),Z4334,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1165,(R (R Z5496 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u109 Z2115 109),(R Z7266 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4768 u8 8) u20 20),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1389,(R (R Z5808 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u76 Z2286 76),(R (R Z7661 u88 88) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3325⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5077 u20 20),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1534 93),Z6214,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2484 u80 80),Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3991 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,Z5301,Z1029,Z1029⟩,⟨Z1871,Z6833,Z1871,Z1871⟩,(R u56 Z2746 56)⟩,⟨⟨Z265,Z4451,Z265,Z265⟩,⟨(R u56 Z1205 56),Z5566,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u98 Z2171 98),(R Z7503 u88 88),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3015⟩,⟨⟨(R Z483 u12 12),(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5962,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2321 109),(R Z7687 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3376⟩,⟨⟨Z715,Z5118,Z715,Z715⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6382,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2511 113),Z3671⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4146,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5360 u20 20) u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1950 u34 34),Z6876,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R Z2786 u120 120)⟩,⟨⟨Z290,(R (R Z4543 u60 60) u124 124),Z290,Z290⟩,⟨Z1311,(R (R Z5635 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2212,Z7535,Z2212,Z2212⟩,Z3183⟩,⟨⟨Z524,(R Z4828 u8 8),Z524,Z524⟩,⟨(R u29 Z1477 29),Z6034,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z7778,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨(R u16 Z787 16),Z5159,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6470 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 (R u98 Z2551 98) 113),Z3716⟩⟩,⟨⟨⟨Z139,(R (R Z4242 u60 60) u124 124),Z139,Z139⟩,⟨Z1131,Z5441,Z1131,Z1131⟩,⟨(R u39 Z2001 39),Z7088,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u56 Z2853 56)⟩,⟨⟨Z329,(R (R Z4698 u60 60) u124 124),Z329,Z329⟩,⟨Z1350,(R (R Z5735 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2242,Z7565,Z2242,Z2242⟩,Z3264⟩,⟨⟨Z551,(R Z4869 u8 8),Z551,Z551⟩,⟨(R u29 Z1502 29),Z6118,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R Z7811 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3536⟩,⟨⟨Z921,(R Z5199 u20 20),Z921,Z921⟩,⟨(R u39 Z1770 39),(R Z6606 u104 104),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2591 49),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5265 u60 60) u124 124),Z970,Z970⟩,⟨Z1838,Z6758,Z1838,Z1838⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u76 Z187 76),Z4351,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1173,(R (R Z5518 u60 60) u124 124),Z1173,Z1173⟩,⟨(R Z2133 u97 97),Z7311,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2946⟩,⟨⟨(R u1 Z408 1),(R Z4772 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,Z5841,Z1395,Z1395⟩,⟨(R u45 Z2301 45),(R (R Z7666 u88 88) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3339⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5092,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1554 29),Z6258,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2490 49),Z3596⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4015 u8 8),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1036 u88 88),(R Z5314 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1905 109),Z6851,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2754⟩,⟨⟨(R Z270 u8 8),Z4487,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,(R (R Z5574 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u98 Z2180 98),(R Z7507 u88 88),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u76 Z489 76),(R Z4803 u8 8),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1444,(R Z5982 u88 88),Z1444,Z1444⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7706 u104 104),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3417⟩,⟨⟨(R Z721 u80 80),Z5132,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,Z6414,Z1606,Z1606⟩,(R u113 Z2517 113),Z3679⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4178 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R Z5376 u20 20),Z1095,Z1095⟩,⟨(R u98 Z1968 98),(R Z6951 u104 104),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u127 Z2828 127)⟩,⟨⟨Z294,(R (R Z4579 u60 60) u124 124),Z294,Z294⟩,⟨Z1322,Z5645,Z1322,Z1322⟩,⟨Z2223,(R Z7541 u104 104),Z2223,Z2223⟩,(R Z3207 u125 125)⟩,⟨⟨(R Z534 u12 12),(R Z4839 u8 8),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),(R Z6054 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z7793,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z5173,(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u98 Z1749 98),(R Z6486 u88 88),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u113 Z2555 113),Z3729⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4258 u20 20),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1142 u88 88),Z5459,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2032 39),(R Z7117 u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u56 Z2858 56)⟩,⟨⟨Z340,(R (R Z4722 u60 60) u124 124),Z340,Z340⟩,⟨Z1355,Z5745,Z1355,Z1355⟩,⟨Z2253,Z7626,Z2253,Z2253⟩,(R u56 Z3284 56)⟩,⟨⟨Z558,(R (R (R Z4891 u8 8) u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1506 29),(R Z6138 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z7833,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3543⟩,⟨⟨Z926,Z5211,Z926,Z926⟩,⟨Z1800,(R Z6618 u104 104),Z1800,Z1800⟩,(R u113 Z2605 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z5279,Z985,Z985⟩,⟨Z1852,Z6805,Z1852,Z1852⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z221 65),Z4402,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,Z5536,Z1192,Z1192⟩,⟨Z2155,(R Z7342 u88 88),Z2155,Z2155⟩,Z2989⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z5855,Z1407,Z1407⟩,⟨(R u45 Z2310 45),(R Z7675 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3355⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5097,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),Z6278,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2496 49),Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1040 u88 88),(R Z5322 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1924,(R Z6857 u104 104),Z1924,Z1924⟩,Z2777⟩,⟨⟨Z281,Z4518,Z281,Z281⟩,⟨(R u93 Z1281 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2191,(R Z7511 u88 88),Z2191,Z2191⟩,(R u127 Z3042 127)⟩,⟨⟨(R u76 Z498 76),(R Z4811 u8 8),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1451 76),Z6002,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2332 45),Z7731,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3430⟩,⟨⟨Z750,Z5139,Z750,Z750⟩,⟨Z1624,Z6434,Z1624,Z1624⟩,(R u49 Z2523 49),Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4203,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1111,Z1111⟩,⟨(R u39 Z1982 39),Z7029,(R u39 Z1982 39),(R u39 Z1982 39)⟩,(R u56 Z2843 56)⟩,⟨⟨Z298,(R (R Z4611 u60 60) u124 124),Z298,Z298⟩,⟨Z1332,Z5687,Z1332,Z1332⟩,⟨Z2233,(R Z7545 u104 104),Z2233,Z2233⟩,(R u127 Z3246 127)⟩,⟨⟨(R u76 Z541 76),(R Z4850 u8 8),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1490 93),Z6074,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z7802 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5180 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1756 98),(R Z6570 u104 104),(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2575,Z3737⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z4302 u20 20) u60 60) u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1147 u88 88),(R (R Z5470 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z7206,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u56 Z2864 56)⟩,⟨⟨(R Z349 u103 103),(R Z4753 u8 8),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1359,(R (R Z5771 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2269,(R Z7639 u88 88),Z2269,Z2269⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u76 Z595 76),Z5058,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1510 29),Z6154,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u16 Z2450 16),Z7841,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3570⟩,⟨⟨Z932,(R (R Z5232 u60 60) u124 124),Z932,Z932⟩,⟨(R Z1815 u97 97),Z6654,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2615 113),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3850,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z957 u20 20),(R (R Z5244 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1825,Z6678,Z1825,Z1825⟩,Z2664⟩,⟨⟨Z179,Z4323,Z179,Z179⟩,⟨Z1155,Z5488,Z1155,Z1155⟩,⟨Z2083,(R Z7237 u88 88),Z2083,Z2083⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4758 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1374,(R (R Z5799 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2279,(R Z7655 u88 88),Z2279,Z2279⟩,Z3321⟩,⟨⟨(R u76 Z606 76),(R (R Z5070 u60 60) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1531 93),Z6198,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2467,Z3582⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3982 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5295 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u98 Z1860 98),(R Z6828 u88 88),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2734⟩,⟨⟨Z244,Z4427,Z244,Z244⟩,⟨(R Z1198 u88 88),(R (R Z5548 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u98 Z2164 98),Z7492,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z2996 u124 124)⟩,⟨⟨Z478,(R (R Z4789 u8 8) u20 20),Z478,Z478⟩,⟨Z1413,Z5939,Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R Z7681 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3370⟩,⟨⟨(R u16 Z682 16),(R (R Z5112 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6370 u104 104),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2507 113),Z3647⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4130,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R Z5340 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1947 u34 34),Z6863,(R Z1947 u34 34),(R Z1947 u34 34)⟩,(R Z2783 u120 120)⟩,⟨⟨Z287,Z4535,Z287,Z287⟩,⟨Z1304,(R (R Z5614 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2209,Z7532,Z2209,Z2209⟩,Z3180⟩,⟨⟨Z503,(R (R (R Z4823 u8 8) u60 60) u124 124),Z503,Z503⟩,⟨(R u29 Z1471 29),Z6022,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),(R Z7773 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3460⟩,⟨⟨(R Z774 u80 80),(R (R Z5154 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),(R Z6458 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2531 49),Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4231,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1120,Z5426,Z1120,Z1120⟩,⟨(R u39 Z1998 39),Z7084,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u56 Z2849 56)⟩,⟨⟨(R u39 Z320 39),Z4667,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1347,Z5720,Z1347,Z1347⟩,⟨Z2239,Z7558,Z2239,Z2239⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u76 Z546 76),(R Z4862 u8 8),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6098,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7808 u104 104),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3531⟩,⟨⟨(R Z906 u20 20),(R Z5194 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6594,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u49 Z2588 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,Z5261,Z967,Z967⟩,⟨Z1835,Z6694,Z1835,Z1835⟩,(R Z2677 u120 120)⟩,⟨⟨(R u76 Z184 76),Z4342,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1167,(R (R Z5500 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u109 Z2116 109),Z7285,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4769 u8 8),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1390,Z5809,Z1390,Z1390⟩,⟨(R Z2289 u124 124),(R (R Z7662 u88 88) u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3331⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5083 u20 20),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1535 93),Z6218,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2485 u80 80) u104 104),Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3994 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,(R (R Z5304 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6848 u104 104),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u56 Z2748 56)⟩,⟨⟨Z267,(R (R Z4458 u60 60) u124 124),Z267,Z267⟩,⟨(R u56 Z1210 56),Z5567,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u98 Z2176 98),(R (R Z7504 u88 88) u104 104),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨(R Z485 u12 12),(R Z4799 u8 8),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5966,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2322 109),(R Z7697 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3382⟩,⟨⟨(R Z718 u80 80),(R (R Z5124 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),Z6386,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2512 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R Z5363 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1956 98),Z6877,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2787⟩,⟨⟨Z291,Z4546,Z291,Z291⟩,⟨Z1315,Z5638,Z1315,Z1315⟩,⟨Z2214,Z7538,Z2214,Z2214⟩,Z3195⟩,⟨⟨Z528,(R Z4829 u8 8),Z528,Z528⟩,⟨(R u29 Z1481 29),Z6038,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2357 109),Z7784,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3489⟩,⟨⟨(R u16 Z793 16),Z5160,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6474 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2552 113),Z3718⟩⟩,⟨⟨⟨Z141,(R (R Z4243 u60 60) u124 124),Z141,Z141⟩,⟨Z1138,Z5449,Z1138,Z1138⟩,⟨(R u39 Z2002 39),Z7089,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u56 Z2855 56)⟩,⟨⟨Z331,(R (R Z4699 u60 60) u124 124),Z331,Z331⟩,⟨Z1351,Z5738,Z1351,Z1351⟩,⟨Z2243,(R Z7575 u88 88),Z2243,Z2243⟩,(R u56 Z3278 56)⟩,⟨⟨Z554,(R (R (R Z4873 u8 8) u60 60) u124 124),Z554,Z554⟩,⟨(R u29 Z1503 29),(R Z6122 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7819,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3538⟩,⟨⟨Z922,(R Z5203 u20 20),Z922,Z922⟩,⟨(R u39 Z1782 39),(R Z6609 u104 104),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 Z2602 113),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5266,Z979,Z979⟩,⟨(R u98 Z1846 98),Z6778,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2681⟩,⟨⟨Z190,(R (R Z4358 u60 60) u124 124),Z190,Z190⟩,⟨Z1186,Z5522,Z1186,Z1186⟩,⟨Z2136,(R Z7312 u104 104),Z2136,Z2136⟩,Z2965⟩,⟨⟨(R u65 Z434 65),(R Z4773 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R (R Z5844 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R Z7672 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3351⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5093,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1555 29),(R Z6262 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2492 49),Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4023 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1037 u88 88),(R Z5317 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1906 109),Z6852,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2768⟩,⟨⟨Z275,Z4495,Z275,Z275⟩,⟨(R u29 Z1255 29),Z5575,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u98 Z2182 98),(R Z7508 u88 88),(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z492,(R Z4804 u8 8),Z492,Z492⟩,⟨(R u76 Z1445 76),Z5986,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2329,Z7718,Z2329,Z2329⟩,Z3422⟩,⟨⟨Z722,Z5133,Z722,Z722⟩,⟨(R u16 Z1618 16),(R Z6418 u104 104),(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u113 Z2519 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4179 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1101,(R (R (R Z5379 u20 20) u60 60) u124 124),Z1101,Z1101⟩,⟨(R u98 Z1969 98),(R (R Z6974 u88 88) u104 104),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u127 Z2831 127)⟩,⟨⟨Z295,Z4595,Z295,Z295⟩,⟨Z1323,(R (R Z5650 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2224,(R Z7542 u104 104),Z2224,Z2224⟩,(R Z3208 u125 125)⟩,⟨⟨(R Z536 u12 12),(R Z4840 u8 8),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),Z6058,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R Z7797 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5175 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1751 98),(R Z6490 u88 88),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u113 (R u98 Z2556 98) 113),Z3732⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4270 u20 20),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1143 u88 88),(R (R Z5461 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z7144,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u56 Z2859 56)⟩,⟨⟨Z343,(R (R Z4723 u60 60) u124 124),Z343,Z343⟩,⟨Z1356,(R (R Z5750 u60 60) u124 124),Z1356,Z1356⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7635 u88 88) u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u127 Z3293 127)⟩,⟨⟨Z564,(R (R (R Z4895 u8 8) u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1507 29),Z6142,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7834,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3547⟩,⟨⟨Z927,Z5217,Z927,Z927⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6622 u104 104),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2612 113),Z3797⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3878,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z986,Z5280,Z986,Z986⟩,⟨Z1853,(R Z6820 u88 88),Z1853,Z1853⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z226 65),Z4403,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,Z5537,Z1193,Z1193⟩,⟨(R Z2157 u34 34),Z7369,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z2990⟩,⟨⟨(R u65 Z452 65),(R (R Z4784 u8 8) u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1408,(R (R Z5860 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R Z7677 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3357⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5099 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),Z6350,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2497 49),Z3619⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4038 u8 8) u60 60) u124 124),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1041 u88 88),(R (R (R Z5324 u20 20) u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1934,(R Z6858 u104 104),Z1934,Z1934⟩,Z2778⟩,⟨⟨Z282,Z4519,Z282,Z282⟩,⟨(R u93 Z1286 93),Z5596,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z7513,Z2197,Z2197⟩,(R u127 Z3044 127)⟩,⟨⟨(R u76 Z499 76),(R Z4815 u8 8),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1453 76),Z6006,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2333 45),(R Z7769 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3452⟩,⟨⟨Z767,Z5141,Z767,Z767⟩,⟨(R u16 Z1625 16),Z6438,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u49 Z2524 49),Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4210,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R (R (R Z5405 u20 20) u60 60) u124 124),Z1114,Z1114⟩,⟨(R u39 Z1983 39),Z7039,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u56 Z2844 56)⟩,⟨⟨Z299,Z4615,Z299,Z299⟩,⟨Z1335,(R (R Z5690 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2235,Z7546,Z2235,Z2235⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z542 76),(R Z4852 u8 8),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1491 93),Z6078,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R Z7803 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5181,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1758 98),Z6574,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u49 Z2577 49),Z3738⟩⟩,⟨⟨⟨Z173,Z4314,Z173,Z173⟩,⟨Z1148,Z5471,Z1148,Z1148⟩,⟨Z2041,(R Z7207 u104 104),Z2041,Z2041⟩,(R u56 Z2865 56)⟩,⟨⟨(R Z350 u103 103),(R Z4754 u8 8),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1360,(R (R Z5776 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u76 Z2272 76),(R Z7640 u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3317⟩,⟨⟨(R u76 Z599 76),Z5060,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1527 93),Z6162,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2452,Z7844,Z2452,Z2452⟩,Z3572⟩,⟨⟨Z933,Z5236,Z933,Z933⟩,⟨(R (R Z1817 u97 97) u103 103),Z6658,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2616 113),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z959 u20 20),Z5245,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1826,Z6681,Z1826,Z1826⟩,Z2670⟩,⟨⟨Z180,Z4326,Z180,Z180⟩,⟨Z1158,(R (R Z5491 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u45 Z2084 45),(R Z7257 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4763 u8 8),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1380,Z5800,Z1380,Z1380⟩,⟨(R u76 Z2281 76),(R Z7659 u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3323⟩,⟨⟨(R u76 Z607 76),Z5071,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1532 93),(R Z6202 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2482 u104 104),Z3585⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3986 u8 8) u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,Z5296,Z1024,Z1024⟩,⟨Z1864,Z6830,Z1864,Z1864⟩,(R u56 Z2738 56)⟩,⟨⟨Z247,Z4435,Z247,Z247⟩,⟨Z1200,Z5553,Z1200,Z1200⟩,⟨Z2165,(R Z7493 u104 104),Z2165,Z2165⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z480 u12 12),(R (R Z4790 u8 8) u20 20),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1414,Z5954,Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R Z7685 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3373⟩,⟨⟨(R u16 Z684 16),Z5113,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1590 93),Z6374,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2508 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5349 u20 20) u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,Z6865,Z1948,Z1948⟩,(R Z2784 u120 120)⟩,⟨⟨Z288,(R (R Z4541 u60 60) u124 124),Z288,Z288⟩,⟨Z1307,(R (R Z5622 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2210,Z7533,Z2210,Z2210⟩,Z3181⟩,⟨⟨Z510,(R Z4824 u8 8),Z510,Z510⟩,⟨(R u29 Z1472 29),Z6026,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2338 45),(R Z7775 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3471⟩,⟨⟨(R u16 Z780 16),Z5155,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6462 u88 88) u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2549 113),Z3712⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4234,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1121,Z5434,Z1121,Z1121⟩,⟨(R u39 Z1999 39),Z7086,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u56 Z2850 56)⟩,⟨⟨(R Z321 u8 8),(R (R Z4683 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1348,(R (R Z5722 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2240,Z7559,Z2240,Z2240⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u76 Z547 76),(R Z4863 u8 8),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1500,Z6106,Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z7809 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3533⟩,⟨⟨(R Z907 u20 20),(R Z5197 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6598,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R u49 Z2589 49),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z968,Z5262,Z968,Z968⟩,⟨Z1836,Z6755,Z1836,Z1836⟩,(R Z2678 u124 124)⟩,⟨⟨(R u76 Z185 76),Z4343,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1171,Z5501,Z1171,Z1171⟩,⟨(R u109 Z2121 109),Z7286,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4770 u8 8),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1393,(R (R Z5814 u60 60) u124 124),Z1393,Z1393⟩,⟨(R u45 Z2297 45),(R (R Z7663 u88 88) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3335⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R (R Z5085 u20 20) u60 60) u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1536 93),Z6242,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R Z2486 u80 80) u104 104),Z3594⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4006 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,Z5305,Z1031,Z1031⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6849,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u56 Z2749 56)⟩,⟨⟨(R Z268 u8 8),(R (R Z4459 u60 60) u124 124),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u56 Z1216 56),(R (R Z5569 u60 60) u124 124),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u98 Z2177 98),(R Z7505 u88 88),(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R u76 Z486 76),(R Z4800 u8 8),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1440,Z5974,Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z7699,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3385⟩,⟨⟨(R Z719 u80 80),Z5125,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6402 u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2514 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4170,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1088 93),(R Z5368 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u98 Z1957 98),(R Z6947 u88 88),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨Z292,Z4547,Z292,Z292⟩,⟨Z1316,(R (R Z5640 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2215,(R Z7539 u104 104),Z2215,Z2215⟩,Z3199⟩,⟨⟨Z531,(R (R (R Z4835 u8 8) u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1483 29),Z6046,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),Z7789,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3491⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R (R Z5162 u60 60) u124 124),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6478 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2553 113),Z3721⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4247,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1140,Z5457,Z1140,Z1140⟩,⟨(R u39 Z2003 39),Z7091,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u56 Z2856 56)⟩,⟨⟨Z332,Z4703,Z332,Z332⟩,⟨Z1353,(R (R Z5740 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2244,(R Z7577 u88 88),Z2244,Z2244⟩,(R u56 Z3279 56)⟩,⟨⟨Z555,(R Z4874 u8 8),Z555,Z555⟩,⟨(R u29 Z1504 29),Z6126,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z7825,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3540⟩,⟨⟨Z923,(R (R (R Z5205 u20 20) u60 60) u124 124),Z923,Z923⟩,⟨(R u39 Z1783 39),(R Z6610 u104 104),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2603 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z983,(R (R Z5274 u60 60) u124 124),Z983,Z983⟩,⟨(R u98 Z1847 98),(R Z6794 u88 88),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z195 1),Z4362,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,Z5527,Z1190,Z1190⟩,⟨Z2146,Z7319,Z2146,Z2146⟩,Z2978⟩,⟨⟨(R u65 Z440 65),(R Z4774 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,(R (R Z5850 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u45 Z2303 45),(R Z7673 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3352⟩,⟨⟨Z618,Z5095,Z618,Z618⟩,⟨(R u29 Z1556 29),Z6270,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2493 49),Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4025 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),(R Z5318 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1917 109),Z6853,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2769⟩,⟨⟨Z276,Z4506,Z276,Z276⟩,⟨(R u29 Z1266 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2185,(R Z7509 u88 88),Z2185,Z2185⟩,(R u127 Z3037 127)⟩,⟨⟨(R u76 Z496 76),(R Z4806 u8 8),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1447 76),Z5994,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2330 45),Z7725,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3427⟩,⟨⟨Z724,(R (R Z5135 u60 60) u124 124),Z724,Z724⟩,⟨(R u16 Z1620 16),Z6426,(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u113 (R Z2521 u97 97) 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4190 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,(R Z5385 u20 20),Z1107,Z1107⟩,⟨(R Z1974 u104 104),(R Z7001 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z296,Z4599,Z296,Z296⟩,⟨Z1327,Z5658,Z1327,Z1327⟩,⟨Z2225,(R Z7543 u104 104),Z2225,Z2225⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4846 u8 8) u60 60) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1487 93),Z6066,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R Z7798 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5176,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1753 98),(R Z6502 u104 104),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u113 Z2557 113),Z3733⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4274 u20 20),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1144 u88 88),Z5464,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z2035 39),Z7165,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u56 Z2860 56)⟩,⟨⟨Z347,(R Z4751 u8 8),Z347,Z347⟩,⟨Z1357,(R (R Z5758 u60 60) u124 124),Z1357,Z1357⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7637 u88 88),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1508 29),Z6146,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z7835,Z2435,Z2435⟩,Z3550⟩,⟨⟨Z930,(R (R Z5219 u60 60) u124 124),Z930,Z930⟩,⟨(R (R Z1813 u97 97) u103 103),Z6630,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2613 113),Z3799⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z988,(R (R Z5282 u60 60) u124 124),Z988,Z988⟩,⟨Z1854,(R (R Z6821 u88 88) u104 104),Z1854,Z1854⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4410 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1194,(R (R Z5539 u60 60) u124 124),Z1194,Z1194⟩,⟨(R Z2158 u34 34),Z7390,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R Z2993 u124 124)⟩,⟨⟨Z455,(R (R Z4785 u8 8) u20 20),Z455,Z455⟩,⟨Z1409,(R (R Z5866 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R Z7678 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5108,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R Z6354 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2498 49),Z3620⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4039 u8 8) u60 60) u124 124),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1042,(R Z5330 u20 20),Z1042,Z1042⟩,⟨Z1940,(R Z6859 u104 104),Z1940,Z1940⟩,Z2780⟩,⟨⟨Z284,Z4527,Z284,Z284⟩,⟨(R u93 Z1287 93),Z5599,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,(R Z7514 u104 104),Z2198,Z2198⟩,(R Z3049 u124 124)⟩,⟨⟨(R u76 Z500 76),(R Z4816 u8 8),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1456 76),Z6010,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2334 45),(R Z7770 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3455⟩,⟨⟨(R Z771 u80 80),Z5142,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1626 16),Z6442,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u49 Z2526 49),Z3688⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4211,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1117,(R (R (R Z5409 u20 20) u60 60) u124 124),Z1117,Z1117⟩,⟨(R u39 Z1984 39),Z7054,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u56 Z2845 56)⟩,⟨⟨Z300,Z4655,Z300,Z300⟩,⟨Z1341,(R (R Z5699 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2236,Z7547,Z2236,Z2236⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z543 76),(R Z4853 u8 8),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1493 93),Z6082,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R Z7804 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5184 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6578,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u49 Z2578 49),Z3739⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4318,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1149,Z5474,Z1149,Z1149⟩,⟨(R u56 Z2042 56),Z7214,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u56 Z2866 56)⟩,⟨⟨(R Z351 u103 103),(R Z4755 u8 8),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1368,Z5777,Z1368,Z1368⟩,⟨Z2273,(R Z7642 u88 88),Z2273,Z2273⟩,Z3318⟩,⟨⟨(R u76 Z600 76),Z5064,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1528 93),Z6178,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2453 16),Z7846,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3574⟩,⟨⟨Z934,Z5238,Z934,Z934⟩,⟨Z1818,Z6662,Z1818,Z1818⟩,(R u113 Z2617 113),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24556 ok24556)
