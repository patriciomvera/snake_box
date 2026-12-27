import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s27868 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080947480969371672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122056462221454) (lf 783709903683698712) (lf 122056462221454) (lf 122056462221454)) (node (lf 98531217821732469624815622) (lf 12080218164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1049465172316979368)) (node (node (lf 79790579942186610048679940) (lf 107213927055404) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 98966515908636) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071978770662473870) (lf 81372987424776) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7986913337)) (node (node (lf 87420906365063) (lf 131952334995532) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583686673) (lf 10603823134) (lf 7583686673) (lf 7583686673)) (node (lf 123709622509721) (lf 82473304375316) (lf 123709622509721) (lf 123709622509721)) (lf 3195173)) (node (node (lf 47830433718279) (lf 783705505637187600) (lf 47830433718279) (lf 47830433718279)) (node (lf 1414164371881738282) (lf 8264925065921484406828) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1892515) (lf 1933420) (lf 1892515) (lf 1892515)) (lf 3490145))) (node (node (node (lf 1089541) (lf 85767544659996) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 864774696976515096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 1008905279020630068) (lf 57729259986953) (lf 57729259986953)) (lf 132507057873069)) (node (node (lf 110511187435657) (lf 1080959579020197934) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745468587) (lf 864776895999770652) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726246480931749908) (lf 6789149491433807593480) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1941693)) (node (node (lf 1140973581) (lf 83572547584016) (lf 1140973581) (lf 1140973581)) (node (lf 16308920467) (lf 1080950779504328734) (lf 16308920467) (lf 16308920467)) (node (lf 1810643) (lf 134150351650836) (lf 1810643) (lf 1810643)) (lf 3391797)) (node (node (lf 1253401) (lf 131951059927056) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 864785692092792876) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 8560118002699601379364) (lf 6778560549) (lf 6778560549)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 878307491057238046) (lf 11074117765) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 6420178592157042720796) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044953874296258756) (lf 15033172044) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1974385)) (node (node (lf 909820592747806859) (lf 1597524) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130304812884133) (lf 92369580261406) (lf 130304812884133) (lf 130304812884133)) (node (lf 135804250415303) (lf 8560262102494514708488) (lf 135804250415303) (lf 135804250415303)) (lf 3293443)) (node (node (lf 12013723795) (lf 6420178585559972954128) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 8264925063722461151272) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338135) (lf 107763145932836) (lf 6510338135) (lf 6510338135)) (lf 3342661)) (node (node (lf 101715094462613) (lf 85772107743256) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 7084360467899201519662) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 9002983986652628320312) (lf 7449927751) (lf 7449927751)) (lf 878294295977984016))) (node (node (node (lf 9597689991) (lf 11275624488) (lf 9597689991) (lf 9597689991)) (node (lf 7046766631) (lf 6420241642551826022428) (lf 7046766631) (lf 7046766631)) (node (lf 12249124496039062568972) (lf 1080969471202066496) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1108019665060905138)) (node (node (lf 95118293049477) (lf 1008913531800387648) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971407) (lf 7084333437505344225310) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288983) (lf 129751768203276) (lf 6510288983) (lf 6510288983)) (lf 3277079)) (node (node (lf 99516339626131) (lf 8264898028930557345808) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639449) (lf 8265042157312772997160) (lf 3825639449) (lf 3825639449)) (node (lf 193520556818524) (lf 127555697705016) (lf 193520556818524) (lf 193520556818524)) (lf 3539285)) (node (node (lf 1279072875734867988) (lf 92369177608216) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 46734143692805) (lf 8265006131814288850990) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908841) (lf 130856380121176) (lf 1908841) (lf 1908841)) (lf 774708756306296856)))) (node (node (node (node (lf 1335429) (lf 783715955829489692) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 98966247473176) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 131953475846196) (lf 13490512007) (lf 13490512007)) (lf 7449960491)) (node (node (lf 92918464454791) (lf 1080971124496269356) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168319113) (lf 7896017197248293535772) (lf 101716168319113) (lf 101716168319113)) (node (lf 16309215443) (lf 90169080578056) (lf 16309215443) (lf 16309215443)) (lf 7852597337)) (node (node (lf 10671497359) (lf 117660831105108) (lf 10671497359) (lf 10671497359)) (node (lf 4362444817) (lf 131951999451166) (lf 4362444817) (lf 4362444817)) (node (lf 123159866687640) (lf 108861583835156) (lf 123159866687640) (lf 123159866687640)) (lf 3326245)) (node (node (lf 118207768879251) (lf 7084360451406527102992) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 7379508371979579588652) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 127557845188696) (lf 1990851) (lf 1990851)) (lf 3178857))) (node (node (node (lf 4630585349) (lf 1080953531236483100) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 7896107267041817853976) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745161) (lf 12885524544) (lf 57730333745161) (lf 57730333745161)) (lf 16175177901)) (node (node (lf 7379382255801213173892) (lf 864790095440904244) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772016811) (lf 900805693018800156) (lf 15772016811) (lf 15772016811)) (node (lf 48934106488855) (lf 8560036922513145774088) (lf 48934106488855) (lf 48934106488855)) (lf 210014103650366)) (node (node (lf 79724123619464) (lf 684626313834856464) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987412517) (lf 8265105202209998159902) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728715) (lf 118757322850326) (lf 1728715) (lf 1728715)) (lf 3391803)) (node (node (lf 31337759301641) (lf 8265006115321614434320) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548469) (lf 900814489111822380) (lf 1548469) (lf 1548469)) (node (lf 15638241445) (lf 118758396592166) (lf 15638241445) (lf 15638241445)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 86867056287774) (lf 13221798021) (lf 13221798021)) (node (lf 783718705347707014) (lf 7379409283991684235292) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1044953874296258696) (lf 123159664394326) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584194665)) (node (node (lf 24740957921293) (lf 15033172003) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674276) (lf 756691604454309918) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135804116066455) (lf 90169349013516) (lf 135804116066455) (lf 135804116066455)) (lf 3514795)) (node (node (lf 29139004465171) (lf 7379409277394614468624) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 8264952085320225423400) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376054815) (lf 129753378816036) (lf 6376054815) (lf 6376054815)) (lf 3293511)) (node (node (lf 119309428007063) (lf 702645110390882328) (lf 119309428007063) (lf 119309428007063)) (node (lf 1441187619047702584) (lf 8264952088618760306734) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 129755526299716) (lf 6912794663) (lf 6912794663)) (lf 878297594512916496))) (node (node (node (lf 10134610055) (lf 92369916166184) (lf 10134610055) (lf 10134610055)) (node (lf 3825541157) (lf 774704902915325980) (lf 3825541157) (lf 3825541157)) (node (lf 16040681671) (lf 1080973869248512072) (lf 16040681671) (lf 16040681671)) (lf 16443662517)) (node (node (lf 774704907479523466) (lf 109964249694280) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071952929991475342) (lf 7895990176750040891422) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287332425) (lf 101164599672846) (lf 53332287332425) (lf 53332287332425)) (lf 3375389)) (node (node (lf 99516339626117) (lf 94567664025616) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825541145) (lf 1080956277062467624) (lf 3825541145) (lf 3825541145)) (node (lf 15101305049) (lf 108864805060676) (lf 15101305049) (lf 15101305049)) (lf 3178841)) (node (node (lf 121506572181645) (lf 6420241640352802766872) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 8265042160611307880494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047028777) (lf 130857453863016) (lf 7047028777) (lf 7047028777)) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 105563317338136) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 7896071253637961613364) (lf 15503777927) (lf 15503777927)) (lf 16040943787)) (node (node (lf 110512261111943) (lf 11677491246) (lf 110512261111943) (lf 110512261111943)) (node (lf 828755251310133384) (lf 109961632350236) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327403610181) (lf 108860778528776) (lf 64327403610181) (lf 64327403610181)) (lf 1693418338862825560)) (node (node (lf 11745222795) (lf 131948912214083) (lf 11745222795) (lf 11745222795)) (node (lf 7583834153) (lf 7896071241543333707806) (lf 7583834153) (lf 7583834153)) (node (lf 778333) (lf 91269397528596) (lf 778333) (lf 778333)) (lf 3309863)) (node (node (lf 118208171532435) (lf 8264952072126085890064) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 105564659515436) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 129757942218856) (lf 7315726437) (lf 7315726437)) (lf 3195245))) (node (node (node (lf 2483200005) (lf 774708756708950046) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 963853888912982040) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 131954281152576) (lf 110514274869385) (lf 110514274869385)) (lf 7584210991)) (node (node (lf 7379454317793767399556) (lf 1080962877555081268) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7315234859) (lf 1080949679992700956) (lf 7315234859) (lf 7315234859)) (node (lf 65426780905495) (lf 107761266884616) (lf 65426780905495) (lf 65426780905495)) (lf 1843393)) (node (node (lf 9731948680) (lf 6641530507245635469328) (lf 9731948680) (lf 9731948680)) (node (lf 93091568025198314593222676) (lf 7084324435803647606824) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510321741) (lf 107762206408726) (lf 6510321741) (lf 6510321741)) (lf 3408193)) (node (node (lf 48929945329673) (lf 79170474967056) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 963864884029259820) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 9002893914660080746552) (lf 16443547813) (lf 16443547813)) (lf 3441023))) (node (node (node (lf 2617319431) (lf 1008893184392585246) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583015338118) (lf 8264852999531353325596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996939) (lf 900825484228100160) (lf 5167996939) (lf 5167996939)) (lf 16175194345)) (node (node (lf 42333143932933) (lf 16107462768) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062952877763625100) (lf 6641602572536254922782) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076770979996205891734) (lf 118756651761676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293449)) (node (node (lf 46731190542357) (lf 6346436645261274316816) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 117659019165736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321375) (lf 1359910) (lf 15101321375) (lf 15101321375)) (lf 3391821)) (node (node (lf 119309428007049) (lf 7084261376612771282968) (lf 119309428007049) (lf 119309428007049)) (node (lf 581699) (lf 11677630510) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 118760544075846) (lf 15638257831) (lf 15638257831)) (lf 89619861962768))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 95667980976156) (lf 57728185999397) (lf 57728185999397)) (node (lf 14966907023) (lf 8855446071655795523656) (lf 14966907023) (lf 14966907023)) (lf 974963)) (node (node (lf 17043571204107) (lf 10939433036) (lf 17043571204107) (lf 17043571204107)) (node (lf 4362461229) (lf 7084360459103108497438) (lf 4362461229) (lf 4362461229)) (node (lf 48933972287513) (lf 130851414065166) (lf 48933972287513) (lf 48933972287513)) (lf 3490077)) (node (node (lf 810731505810817156) (lf 774698306382430224) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288604825) (lf 8855401018067335692328) (lf 106115288604825) (lf 106115288604825)) (node (lf 1892581) (lf 129755526299716) (lf 1892581) (lf 1892581)) (lf 3473755)) (node (node (lf 120958896808076) (lf 774702703892070424) (lf 120958896808076) (lf 120958896808076)) (node (lf 109964384813188) (lf 1008901980485681198) (lf 109964384813188) (lf 109964384813188)) (lf 128108608430249) (lf 900827138058944536)))) (node (node (node (node (lf 1597579) (lf 900827138327379996) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8855337974269622157364) (lf 57729259987013) (lf 57729259987013)) (lf 110016382146554406048989228)) (node (node (lf 92919001325701) (lf 900815587818102830) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962468488) (lf 123155772080156) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102762974726248130400632900) (lf 6125057697579801018376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007277)) (node (node (lf 11745353871) (lf 6198790635077291409424) (lf 11745353871) (lf 11745353871)) (node (lf 11216124825265393434640) (lf 900806792530427934) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 778315) (lf 108861583835156) (lf 778315) (lf 778315)) (lf 3178801)) (node (node (lf 963857191877664914) (lf 9664299024) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094074909) (lf 117659287601196) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 135255903092846) (lf 7315693637) (lf 7315693637)) (lf 3457393))) (node (node (node (lf 10000343173) (lf 10603749406) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 1080947480969510936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906181) (lf 123158724870216) (lf 128107668906181) (lf 128107668906181)) (lf 16175194287)) (node (node (lf 11476770955) (lf 13087801408) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 8855401011470265925660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311441748119) (lf 129751499767816) (lf 119311441748119) (lf 119311441748119)) (lf 3195139)) (node (node (lf 3422740499) (lf 8264843985735028801552) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573477) (lf 7084333443002902364200) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241755165) (lf 129752439291926) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 84628054252196339615170568) (lf 1008885487811330064) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4228243487) (lf 1080958476085788716) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 129754720993336) (lf 7449944167) (lf 7449944167)) (lf 878285499884830736))) (node (node (node (lf 4764852231) (lf 774711505823563816) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 92369446043676) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 963875879145537600) (lf 42336231399437) (lf 42336231399437)) (lf 16443662547)) (node (node (lf 95118293049483) (lf 105564055699520) (lf 95118293049483) (lf 95118293049483)) (node (lf 7449468943) (lf 774706002963824670) (lf 7449468943) (lf 7449468943)) (node (lf 53332287348821) (lf 91268860657676) (lf 53332287348821) (lf 53332287348821)) (lf 3326223)) (node (node (lf 83418980840614172431630340) (lf 7084306408210998558736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 864783493069537320) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843297) (lf 135251071254566) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 972878684850667656) (lf 8855148807692109463576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1630403) (lf 7379562416274619760686) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 134153707094086) (lf 16577781959) (lf 16577781959)) (lf 1080953530431176720))) (node (node (node (lf 40133852209159) (lf 13087637548) (lf 40133852209159) (lf 40133852209159)) (node (lf 7046766601) (lf 783712102706954268) (lf 7046766601) (lf 7046766601)) (node (lf 122059348295822) (lf 1008923970718318676) (lf 122059348295822) (lf 122059348295822)) (lf 16577872102)) (node (node (lf 9961448974183116652550) (lf 117660831105100) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3154452497) (lf 7896017198347805163550) (lf 3154452497) (lf 3154452497)) (node (lf 6510288921) (lf 107761669537806) (lf 6510288921) (lf 6510288921)) (lf 3440927)) (node (node (lf 17044108140563) (lf 95667175669776) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716906541208) (lf 7084333445201925619756) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876131) (lf 127556637229126) (lf 1876131) (lf 1876131)) (lf 3375457)) (node (node (lf 1288081174635470870) (lf 95667712540696) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (lf 132506789159081) (lf 107212584943640))))) (node (node (node (node (node (lf 1106053) (lf 1080971123154092056) (lf 1106053) (lf 1106053)) (node (lf 122058542669974) (lf 7895990173451506008088) (lf 122058542669974) (lf 122058542669974)) (node (lf 12027736550504384708614) (lf 12080283700) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1080992019110232232)) (node (node (lf 79791760605864921497911300) (lf 1008900885470511148) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 7084360458003596869660) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 6124994647185017716744) (lf 1728595) (lf 1728595)) (lf 7986815065)) (node (node (lf 96216999387271) (lf 131954482479180) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362444841) (lf 10603888670) (lf 4362444841) (lf 4362444841)) (node (lf 119311441666201) (lf 82473304375316) (lf 119311441666201) (lf 119311441666201)) (lf 3227941)) (node (node (lf 84023517438318590189256710) (lf 8264925050528321617936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564861) (lf 8855220876281263800364) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 1949806) (lf 1990891) (lf 1990891)) (lf 3514795))) (node (node (node (lf 872488965) (lf 963859940924637212) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 7896071238244798824472) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745221) (lf 1080962874132299828) (lf 57730333745221) (lf 57730333745221)) (lf 15906726061)) (node (node (lf 110512261177481) (lf 1080971124630487086) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611234443) (lf 7896071240443822080028) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400518164) (lf 7305658325498614562824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 134156258083004)) (node (node (lf 1140973577) (lf 7084234350616960499728) (lf 1140973577) (lf 1140973577)) (node (lf 1089970077883973778) (lf 963857187447930910) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1810635) (lf 135249863294996) (lf 1810635) (lf 1810635)) (lf 3424565)) (node (node (lf 13745439023113) (lf 7379562399781945344016) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581245) (lf 7896071249239915102252) (lf 1581245) (lf 1581245)) (node (lf 15906709733) (lf 8560118003799113007142) (lf 15906709733) (lf 15906709733)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 900806791725080606) (lf 13221601413) (lf 13221601413)) (node (lf 96218610196615) (lf 6641539521041959993372) (lf 96218610196615) (lf 96218610196615)) (node (lf 972888033719779464) (lf 16107044940) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129856946281)) (node (node (lf 1155085) (lf 14362001443) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 7084306415907579953182) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441649815) (lf 78074720927756) (lf 119311441649815) (lf 119311441649815)) (lf 3350935)) (node (node (lf 14161207443) (lf 6641539514444890226704) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 98967321215016) (lf 134702591025317) (lf 134702591025317)) (node (lf 794719) (lf 1343524) (lf 794719) (lf 794719)) (lf 3162439)) (node (node (lf 119307280507029) (lf 7084252369413516525592) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226783) (lf 7379508373079091216430) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 108864805060676) (lf 7449927719) (lf 7449927719)) (lf 774708755769425936))) (node (node (node (lf 10134560903) (lf 13087604776) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 6641602571436743295004) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285601153036) (lf 8265105220901695832128) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2007157)) (node (node (lf 6346382602072256233604) (lf 1080969474624847936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 7379481342685233922078) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287348761) (lf 130851279847436) (lf 53332287348761) (lf 53332287348761)) (lf 3408153)) (node (node (lf 86321931657349) (lf 8855193839290336739344) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953443865) (lf 8855337967672552390696) (lf 35737953443865) (lf 35737953443865)) (node (lf 193520556818520) (lf 129754720993336) (lf 193520556818520) (lf 193520556818520)) (lf 3359063)) (node (node (lf 1279072875734867980) (lf 7084306412609045069848) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 55531042086981) (lf 8855301942174068244526) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161865) (lf 134154915053656) (lf 7584161865) (lf 7584161865)) (lf 878296495538143256)))) (node (node (node (node (lf 1597573) (lf 878297595318222876) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 7379562419573154644020) (lf 118210990497927) (lf 118210990497927)) (lf 16040960235)) (node (node (lf 110510650499207) (lf 810743601377476654) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160357) (lf 8264952078723155656732) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430134419) (lf 91268592222216) (lf 14430134419) (lf 14430134419)) (lf 7852597305)) (node (node (lf 11745239183) (lf 123156241842260) (lf 11745239183) (lf 11745239183)) (node (lf 7583834157) (lf 7379562407478526738462) (lf 7583834157) (lf 7583834157)) (node (lf 119311374549144) (lf 1212436) (lf 119311374549144) (lf 119311374549144)) (lf 3162407)) (node (node (lf 87421443301511) (lf 7379508356586416799760) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 810742496027377708) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 130856380121176) (lf 1990819) (lf 1990819)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 1080949679992627228) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 8265042148516679974936) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532535098123534404) (lf 12885590080) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15906676909)) (node (node (lf 7379454313395251101828) (lf 1008905279020367907) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8633859947400709554314) (lf 85767544733724) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 65426915254295) (lf 101164197019656) (lf 65426915254295) (lf 65426915254295)) (lf 1720439936224313406)) (node (node (lf 79724123619464) (lf 7895891089861657165840) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638464533) (lf 8855401012569777553438) (lf 31339638464533) (lf 31339638464533)) (node (lf 122060556353738) (lf 7305658333195195957270) (lf 122060556353738) (lf 122060556353738)) (lf 3522875)) (node (node (lf 48929945346057) (lf 8855301925681393827856) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 8265042159511796252716) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 129753513033766) (lf 15906676933) (lf 15906676933)) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 107212987596830) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035923583082487970) (lf 711654508132024348) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1044953874296242312) (lf 131955757547606) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1657386792662171752)) (node (node (lf 42333143965709) (lf 15033720928) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 7895963155152276619294) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571270) (lf 91268860657676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567)) (node (node (lf 46731190509587) (lf 711647911062257680) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 8855247895680004816936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778271) (lf 134151425392676) (lf 778271) (lf 778271)) (lf 3342663)) (node (node (lf 101715094446217) (lf 7895909108658213191704) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575609) (lf 105564793733166) (lf 12953575609) (lf 12953575609)) (node (lf 16040927463) (lf 130855037943876) (lf 16040927463) (lf 16040927463)) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 963877533915988008) (lf 11208351879) (lf 11208351879)) (node (lf 2751766537) (lf 7895981168451274506268) (lf 2751766537) (lf 2751766537)) (node (lf 13624729743) (lf 963880277192114248) (lf 13624729743) (lf 13624729743)) (lf 16443547829)) (node (node (lf 774704907278172292) (lf 963880284506996808) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664260750) (lf 8264925058224903012382) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510288981) (lf 1163278) (lf 6510288981) (lf 6510288981)) (lf 3391773)) (node (node (lf 6641530511650192507012) (lf 7084324422609508073488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703145) (lf 963862685006069800) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709958095064) (lf 1605700) (lf 123709958095064) (lf 123709958095064)) (lf 3211609)) (node (node (lf 103364630315148) (lf 6641602569237720039448) (lf 103364630315148) (lf 103364630315148)) (node (lf 97926681115943859833552900) (lf 8855337970971087274030) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807456308923179341512744) (lf 134155988795496) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 8265006135112823734324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071986469458493610)) (node (node (lf 84122371432581) (lf 13087653934) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044936279962468516) (lf 10469605404) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933972254741) (lf 1114120) (lf 48933972254741) (lf 48933972254741)) (lf 1693418338862694456)) (node (node (lf 96217938911367) (lf 1008923970718318659) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583637521) (lf 8265006123018195828766) (lf 7583637521) (lf 7583637521)) (node (lf 761939) (lf 101165002326036) (lf 761939) (lf 761939)) (lf 3326247)) (node (node (lf 118208171532423) (lf 8855247882485865283600) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 109962706092076) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 134155988795496) (lf 7852597349) (lf 7852597349)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 783715955963707422) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 1008889885857775640) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906183) (lf 13422395464) (lf 128107668906183) (lf 128107668906183)) (lf 13503521126143666995246)) (node (node (lf 1138699) (lf 1080962874132160564) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 963856087936303132) (lf 3020201997) (lf 3020201997)) (node (lf 103367511432038939215151174) (lf 108860778528776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16107962560)) (node (node (lf 9731932296) (lf 85771570872336) (lf 9731932296) (lf 9731932296)) (node (lf 101716973740197) (lf 7895981175048344272936) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510321693) (lf 108861718052886) (lf 6510321693) (lf 6510321693)) (lf 3440961)) (node (node (lf 48932092846101) (lf 1008885487811264528) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592303) (lf 1008900880974053420) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 108863999754296) (lf 15369543845) (lf 15369543845)) (lf 3473791))) (node (node (node (lf 4764803079) (lf 1080953531370700830) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 8855148809891132719132) (lf 1384489) (lf 1384489)) (node (lf 1925323) (lf 7896107289032050409536) (lf 1925323) (lf 1925323)) (lf 16175177961)) (node (node (lf 42334217805837) (lf 16107724912) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 94568603549726) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 127552744914956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326217)) (node (node (lf 46732801155093) (lf 6420223621556246741008) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 123156577386536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827031) (lf 118758396592166) (lf 1827031) (lf 1827031)) (lf 3440973)) (node (node (lf 828746454143238280) (lf 711652309108768792) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 614467) (lf 117659421818926) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 127556637229126) (lf 16577847527) (lf 16577847527)) (lf 107212048007184))) (node (node (node (lf 13356032135) (lf 878297596391964716) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 7084333436405832597532) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040648847) (lf 117653516222540) (lf 16040648847) (lf 16040648847)) (lf 974951)) (node (node (lf 17043571204103) (lf 5637767235) (lf 17043571204103) (lf 17043571204103)) (node (lf 3154485265) (lf 7379508364282998194206) (lf 3154485265) (lf 3154485265)) (node (lf 5973385241) (lf 134149948997646) (lf 5973385241) (lf 5973385241)) (lf 3522845)) (node (node (lf 810733704834072708) (lf 8264916043329066860560) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 864792845361676440) (lf 8855446054063609479208) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1925349) (lf 134153572876356) (lf 1925349) (lf 1925349)) (lf 3490139)) (node (node (lf 990895282651824268) (lf 774702704428941336) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1026930679425286276) (lf 963865983540953134) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132506789388489) (lf 89620398833688)))) (node (node (node (node (lf 1335443) (lf 89620667269148) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 131951596797976) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 98961684267060) (lf 40136939708425) (lf 40136939708425)) (lf 13429734148749316948012)) (node (node (lf 110511187370117) (lf 95668450983982) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936279962452104) (lf 131951865233436) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 102762089264516544363790356) (lf 6789140484234552836104) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007261)) (node (node (lf 6420178585566483398790) (lf 6346364587667236257808) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11289920812058490978322) (lf 8855337962174994251806) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 680011) (lf 118757188632596) (lf 680011) (lf 680011)) (lf 3211569)) (node (node (lf 963853893275631750) (lf 9664364560) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094009373) (lf 123156845821996) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 6789149506826970382372) (lf 7315693605) (lf 7315693605)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 8265105198911463276568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 131954818023496) (lf 119310502109321) (lf 119310502109321)) (lf 16040943791)) (node (node (lf 13624254603) (lf 13423370312) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 6346436652957855711262) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881991) (lf 130851011411976) (lf 122610110881991) (lf 122610110881991)) (lf 3219847)) (node (node (lf 10134659219) (lf 8855139796094808195088) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 7379481348182792060968) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843421) (lf 134150485868566) (lf 1843421) (lf 1843421)) (lf 3178821)) (node (node (lf 10330573028832560988168) (lf 1080943082922999824) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516143) (lf 8855401020266358947884) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 130854232637496) (lf 7986815079) (lf 7986815079)) (lf 734172510832263184))) (node (node (node (lf 2617434119) (lf 878296496611885096) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241189) (lf 756690504942682140) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 1008911876090331200) (lf 59928551661581) (lf 59928551661581)) (lf 16443662515)) (node (node (lf 86321394720901) (lf 963875884313002048) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 7895981169550786134046) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401685) (lf 108861046964236) (lf 5973401685) (lf 5973401685)) (lf 3277077)) (node (node (lf 83418980840616371454885892) (lf 7379454313390888255504) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 7896071247040891846696) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457348696) (lf 108863999754296) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391829)) (node (node (lf 972878684850651272) (lf 6346436649659320827928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1663171) (lf 864786791067549742) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 135253218738246) (lf 16577781927) (lf 16577781927)) (lf 1080971122617221136))) (node (node (node (lf 22541666230281) (lf 864785697394393132) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 7895990175650529263644) (lf 57728185999369) (lf 57728185999369)) (node (lf 130855441318030) (lf 1080981565829988436) (lf 130855441318030) (lf 130855441318030)) (lf 16577872086)) (node (node (lf 87420906365067) (lf 123156241842252) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583686697) (lf 8855247890182446678046) (lf 7583686697) (lf 7583686697)) (node (lf 5973286937) (lf 108861181181966) (lf 5973286937) (lf 5973286937)) (lf 3490079)) (node (node (lf 47830433718291) (lf 7084333429808762830864) (lf 47830433718291) (lf 47830433718291)) (node (lf 105565532782744) (lf 783720898263105580) (lf 105565532782744) (lf 105565532782744)) (node (lf 1925351) (lf 129755660517446) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 1288081174635470862) (lf 7084333434206809341976) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12027736550504451858498) (lf 8855446057362144362542) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1080992019110461640) (lf 963877532842246168))))) (node (node (node (node (node (lf 1138821) (lf 878288799225069596) (lf 1138821) (lf 1138821)) (node (lf 122058542669966) (lf 8264925054926368129048) (lf 122058542669966) (lf 122058542669966)) (node (lf 14430052551) (lf 117659824472116) (lf 14430052551) (lf 14430052551)) (lf 1080992018976014504)) (node (node (lf 79791760605869320014209030) (lf 1080958479508570156) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128105521160359) (lf 7379508363183486566428) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839167571) (lf 7305586267904576503816) (lf 5839167571) (lf 5839167571)) (lf 7986815033)) (node (node (lf 9731956871) (lf 117653516222499) (lf 9731956871) (lf 9731956871)) (node (lf 3020234769) (lf 117658348077086) (lf 3020234769) (lf 3020234769)) (node (lf 123709622395033) (lf 91269397528596) (lf 123709622395033) (lf 123709622395033)) (lf 3260709)) (node (node (lf 10256777027746147745798) (lf 8855220860888101011472) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548467) (lf 98967589650476) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 1998964) (lf 1925315) (lf 1925315)) (lf 3539297))) (node (node (node (lf 1409359877) (lf 1008895937198424092) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 8265006119719660945432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 8855401024664405458996) (lf 48933166948361) (lf 48933166948361)) (lf 16175177957)) (node (node (lf 110512261243017) (lf 12080930868) (lf 110512261243017) (lf 110512261243017)) (node (lf 15772000427) (lf 8265006121918684200988) (lf 15772000427) (lf 15772000427)) (node (lf 1761367) (lf 91268592222216) (lf 1761367) (lf 1761367)) (lf 210014640652382)) (node (node (lf 1140957193) (lf 7379382255796850196496) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 1008893184392724510) (lf 1482805) (lf 1482805)) (node (lf 1827027) (lf 101165136543766) (lf 1827027) (lf 1827027)) (lf 3522869)) (node (node (lf 31337759301653) (lf 864770298393133072) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 8265006130714777223212) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 107763280150566) (lf 16443580645) (lf 16443580645)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 900827138461597726) (lf 11074183301) (lf 11074183301)) (node (lf 127005338443943) (lf 86871887822876) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044945627757707400) (lf 15033172052) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7584211053)) (node (node (lf 24740957888523) (lf 14362001475) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884109) (lf 7379454321087469649950) (lf 130304812884109) (lf 130304812884109)) (node (lf 135804250415255) (lf 81373255860236) (lf 135804250415255) (lf 135804250415255)) (lf 3449251)) (node (node (lf 945853788350218387) (lf 86871082516496) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702591025301) (lf 7084360464600666636328) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510338079) (lf 118758262374436) (lf 6510338079) (lf 6510338079)) (lf 3211591)) (node (node (lf 101715094462601) (lf 7379400274593406222360) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565935485086) (lf 810743595539005486) (lf 105565935485086) (lf 105565935485086)) (node (lf 7986798663) (lf 118760409858116) (lf 7986798663) (lf 7986798663)) (lf 878296495001272336))) (node (node (node (lf 11208302727) (lf 864783498371137576) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999399) (lf 94568469331996) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939107644646129676) (lf 8855401031261475225664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7852679253)) (node (node (lf 702640716170477700) (lf 109964249628744) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 783713201681711134) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973401673) (lf 81373390077966) (lf 5973401673) (lf 5973401673)) (lf 3424537)) (node (node (lf 99516339658901) (lf 6420241635954756255760) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543145) (lf 963862685006004264) (lf 4362543145) (lf 4362543145)) (node (lf 193520556802136) (lf 130854232637496) (lf 193520556802136) (lf 193520556802136)) (lf 3424599)) (node (node (lf 10478164998020038557708) (lf 7379454317788934766616) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 46734412128261) (lf 900815588086579246) (lf 46734412128261) (lf 46734412128261)) (node (lf 7584161833) (lf 135254426697816) (lf 7584161833) (lf 7584161833)) (lf 783715955561054232)))) (node (node (node (node (lf 1138823) (lf 810737553593761820) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 7379508360984463310872) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 864790089602433076) (lf 15503909063) (lf 15503909063)) (lf 15906726059)) (node (node (lf 92919001325703) (lf 11677319203) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447385737) (lf 8855247889082935050268) (lf 128104447385737) (lf 128104447385737)) (node (lf 16309182611) (lf 101164197019656) (lf 16309182611) (lf 16309182611)) (lf 7852466233)) (node (node (lf 96217938911371) (lf 123151745450051) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583670289) (lf 864777994974527518) (lf 7583670289) (lf 7583670289)) (node (lf 1008925627905540248) (lf 118757188632596) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211559)) (node (node (lf 118208171548823) (lf 810727102864588816) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466539) (lf 810742496564248620) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 134154915053656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 1080971123422527516) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 8855337958876459368472) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532535098123534344) (lf 117660629778496) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1080994218402152620)) (node (node (lf 7379454317793297612932) (lf 1008905279020490804) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 963856087936237596) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 7969822176946659196936) (lf 47834326425623) (lf 47834326425623)) (lf 1974497)) (node (node (lf 79724123619464) (lf 5829873768000938803216) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864357) (lf 6420241649148895789096) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 91269531746326) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 48932092846103) (lf 900799095949033488) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548461) (lf 8855337969871575646252) (lf 1548461) (lf 1548461)) (node (lf 15906676901) (lf 8560262118987189125158) (lf 15906676901) (lf 15906676901)) (lf 3383707))) (node (node (node (lf 1006706695) (lf 963859941058854942) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 711654508668895260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 131956428636256) (lf 1663051) (lf 1663051)) (lf 132507192107241)) (node (node (lf 42334217707533) (lf 15033172035) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763674252) (lf 8855193846986918133790) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8191327264458147414166) (lf 101164465455116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178761)) (node (node (lf 46732801122323) (lf 711647911599128592) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 105564391079976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101321431) (lf 101166210285606) (lf 15101321431) (lf 15101321431)) (lf 3457353)) (node (node (lf 119307280490633) (lf 6420178589958019465240) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115624304824) (lf 109962840309806) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577798375) (lf 134153572876356) (lf 16577798375) (lf 16577798375)) (lf 864780748316999696))) (node (node (node (lf 13355835527) (lf 1080956280485314600) (lf 13355835527) (lf 13355835527)) (node (lf 7046766629) (lf 8264916049926136627228) (lf 7046766629) (lf 7046766629)) (node (lf 16040681615) (lf 1008916274136907848) (lf 16040681615) (lf 16040681615)) (lf 134706416615604)) (node (node (lf 774704907479523460) (lf 1080973869248479299) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071961176664227982) (lf 8855220868584682405918) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287332377) (lf 118756785979406) (lf 53332287332377) (lf 53332287332377)) (lf 3440925)) (node (node (lf 702645114753925252) (lf 7379472327789397770256) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288703129) (lf 1008898681950863400) (lf 106115288703129) (lf 106115288703129)) (node (lf 876645) (lf 118760409858116) (lf 876645) (lf 876645)) (lf 3359067)) (node (node (lf 120956816359564) (lf 94568200896536) (lf 120956816359564) (lf 120956816359564)) (node (lf 125907571875973) (lf 95663149383726) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404873) (lf 130857722298476) (lf 132506789404873) (lf 132506789404873)) (lf 864780748853870616)))) (node (node (node (node (lf 1204363) (lf 864780749122306076) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 10201169944) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 8855301945472603127860) (lf 1646665) (lf 1646665)) (lf 1941613)) (node (node (lf 92918464454789) (lf 864786796906020910) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 10469670940) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327403610133) (lf 118756383326216) (lf 64327403610133) (lf 64327403610133)) (lf 1693418338057388088)) (node (node (lf 10671480967) (lf 5756068777307456864272) (lf 10671480967) (lf 10671480967)) (node (lf 7583834129) (lf 8855301933377975222302) (lf 7583834129) (lf 7583834129)) (node (lf 761931) (lf 7969822183543728963604) (lf 761931) (lf 761931)) (lf 3244331)) (node (node (lf 711652314142883974) (lf 105562780467216) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362575901) (lf 11543347244) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 134156257230956) (lf 7047258181) (lf 7047258181)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 878297595452440606) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 963853888913047576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119310502125705) (lf 13422461000) (lf 119310502125705) (lf 119310502125705)) (lf 16175194347)) (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (node (lf 7315234853) (lf 1008892084881096732) (lf 7315234853) (lf 7315234853)) (node (lf 103367511432038939215151126) (lf 118756383326216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162371)) (node (node (lf 1204243) (lf 7084252365015470014480) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 8264916056523206393896) (lf 101716973740181) (lf 101716973740181)) (node (lf 6241820749) (lf 118757322850326) (lf 6241820749) (lf 6241820749)) (lf 3506497)) (node (node (lf 10330573011789929414664) (lf 1080943082922934288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592287) (lf 1080958476085723180) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041038983332) (lf 118759604551736) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506559))) (node (node (node (lf 1543626759) (lf 1080950779504255006) (lf 1543626759) (lf 1543626759)) (node (lf 2751782949) (lf 6420223628153316507676) (lf 2751782949) (lf 2751782949)) (node (lf 1663115) (lf 8265042170506912530496) (lf 1663115) (lf 1663115)) (lf 132507124990184)) (node (node (lf 86321394720907) (lf 900827140743299136) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154436111) (lf 7084324430306089467934) (lf 3154436111) (lf 3154436111)) (node (lf 9076798001593970114710) (lf 129751768203276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211535)) (node (node (lf 46731190509573) (lf 6641584550441164013584) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515577) (lf 131952670539816) (lf 1515577) (lf 1515577)) (node (lf 14967038111) (lf 127554489745446) (lf 14967038111) (lf 14967038111)) (lf 3457357)) (node (node (lf 972861642219094152) (lf 711652309645639704) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 680003) (lf 123156980039726) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 129755660517446) (lf 16040911047) (lf 16040911047)) (lf 107212048072720))) (node (node (node (lf 7305658333200028598407) (lf 11543085091) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825541129) (lf 7379481341585722294300) (lf 3825541129) (lf 3825541129)) (node (lf 16040845455) (lf 123151745450060) (lf 16040845455) (lf 16040845455)) (lf 974935)) (node (node (lf 25840603766799) (lf 13086916684) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583686701) (lf 810734799445983262) (lf 7583686701) (lf 7583686701)) (node (lf 6510288969) (lf 135249460641806) (lf 6510288969) (lf 6510288969)) (lf 3359007)) (node (node (lf 810733705035423876) (lf 8855211853688846254096) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105565532881064) (lf 6641611587432091074604) (lf 105565532881064) (lf 105565532881064)) (node (lf 1990885) (lf 1622086) (lf 1990885) (lf 1990885)) (lf 3539291)) (node (node (lf 1302559) (lf 7895981166252251250712) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 1008901980485746734) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132506789388457) (lf 107212584878104)))) (node (node (node (node (lf 1597587) (lf 107212853313564) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 7379562404179991855128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745223) (lf 1080962874132234292) (lf 57730333745223) (lf 57730333745223)) (lf 13429734148748914294828)) (node (node (lf 110512261111941) (lf 963877534318641198) (lf 110512261111941) (lf 110512261111941)) (node (lf 1400875) (lf 7379562406379015110684) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632852) (lf 7969732104954111623176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007229)) (node (node (lf 1187857) (lf 6420151563962208682000) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 86867056361502) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154291384394) (lf 127553281785876) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3244337)) (node (node (lf 963857191877664902) (lf 117657408552976) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953559221) (lf 131952938975276) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 7969741127546529169444) (lf 7852564549) (lf 7852564549)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 864777994168983582) (lf 13221568645) (lf 13221568645)) (node (lf 10846892702916925472774) (lf 8855446045267516456984) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 128106595131529) (lf 688204) (lf 128106595131529) (lf 128106595131529)) (lf 16040911023)) (node (node (lf 11476787339) (lf 622659) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 6420223629252828135454) (lf 130303739125925) (lf 130303739125925)) (node (lf 135804653084887) (lf 134149546344456) (lf 135804653084887) (lf 135804653084887)) (lf 3227907)) (node (node (lf 12013707411) (lf 6198817656675055681552) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 783718699776720936) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101304989) (lf 91270471270436) (lf 15101304989) (lf 15101304989)) (lf 3195205)) (node (node (lf 10330573028832560971784) (lf 6420169582758764707864) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516127) (lf 8855446056262632734764) (lf 516127) (lf 516127)) (node (lf 7047274567) (lf 134152767569976) (lf 7047274567) (lf 7047274567)) (lf 878287698908119056))) (node (node (node (lf 4764917767) (lf 783718705078321192) (lf 4764917767) (lf 4764917767)) (node (lf 3825541159) (lf 7895963154052764991516) (lf 3825541159) (lf 3825541159)) (node (lf 12249124504285601153092) (lf 963875879145603136) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16577880243)) (node (node (lf 95117487743109) (lf 963877535526600768) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218744414351) (lf 8855211861385427648542) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106603545) (lf 118756651761676) (lf 48934106603545) (lf 48934106603545)) (lf 3162391)) (node (node (lf 86321931657363) (lf 756683907336044560) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638497305) (lf 8265006128515753967656) (lf 31339638497305) (lf 31339638497305)) (node (lf 1585320401457348696) (lf 1507384) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424597)) (node (node (lf 1286173) (lf 6420223625954293252120) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 864786791604420654) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 127557845188696) (lf 15503777959) (lf 15503777959)) (lf 734172511369134104))) (node (node (node (lf 40133852274697) (lf 900827139401121836) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168335525) (lf 8264925057125391384604) (lf 101716168335525) (lf 101716168335525)) (node (lf 130856783528078) (lf 76974940848136) (lf 130856783528078) (lf 130856783528078)) (lf 16577773782)) (node (node (lf 96216999387275) (lf 123151745384515) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362461201) (lf 105563719991326) (lf 4362461201) (lf 4362461201)) (node (lf 103971162662587912732344344) (lf 118756785979406) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3522847)) (node (node (lf 17044108140551) (lf 7379481334988652527632) (lf 17044108140551) (lf 17044108140551)) (node (lf 864792845361676440) (lf 783720898799976492) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1990887) (lf 1769560) (lf 1990887) (lf 1990887)) (lf 3440993)) (node (node (lf 105014031999119) (lf 7379481339386699038744) (lf 105014031999119) (lf 105014031999119)) (node (lf 12027664485213765386246) (lf 105565196386356) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1080992019110461608) (lf 1008889885857701912))))) (node (node (node (node (node (lf 1204357) (lf 774708756574732316) (lf 1204357) (lf 1204357)) (node (lf 999903581552427150) (lf 8855220865286147522584) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15503794375) (lf 123157382692916) (lf 15503794375) (lf 15503794375)) (lf 7449976939)) (node (node (lf 84122371432583) (lf 1080958476085649452) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 810733699934355484) (lf 128104447402121) (lf 128104447402121)) (node (lf 5704933395) (lf 82472499068936) (lf 5704933395) (lf 5704933395)) (lf 7986683961)) (node (node (lf 96217938927759) (lf 117653516222531) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583670313) (lf 123155906297886) (lf 7583670313) (lf 7583670313)) (node (lf 123159866687688) (lf 101165002326036) (lf 123159866687688) (lf 123159866687688)) (lf 3309861)) (node (node (lf 87421443301523) (lf 98965710602256) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548459) (lf 7084360466799689891884) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 2015350) (lf 1925283) (lf 1925283)) (lf 3309923))) (node (node (node (lf 2483101701) (lf 1008892084880957468) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 900803493995544600) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 109964048269376) (lf 57729259970569) (lf 57729259970569)) (lf 132507057823917)) (node (node (lf 6198790635083801870468) (lf 13087703092) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745452171) (lf 900805692481929244) (lf 11745452171) (lf 11745452171)) (node (lf 65426915254343) (lf 7969741112153366380552) (lf 65426915254343) (lf 65426915254343)) (lf 210014640521278)) (node (node (lf 79724190736521) (lf 684626313297985552) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 1080950779504394270) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827019) (lf 1228822) (lf 1827019) (lf 1827019)) (lf 3359035)) (node (node (lf 48929945346069) (lf 864770298930003984) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 8855301941074556616748) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 108862791794726) (lf 15638241477) (lf 15638241477)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 107212987531294) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774343) (lf 7084261378811794538524) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262138234951729288) (lf 16107044948) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7584211049)) (node (node (lf 42333143932939) (lf 14362894422) (lf 42333143932939) (lf 42333143932939)) (node (lf 846771849111306380) (lf 756691603917439006) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 118211661586583) (lf 82472767504396) (lf 118211661586583) (lf 118211661586583)) (lf 3482023)) (node (node (lf 1220629) (lf 7084261372214724771856) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 810740297540993064) (lf 134702322458773) (lf 134702322458773)) (node (lf 778327) (lf 127554355527716) (lf 778327) (lf 778327)) (lf 3260743)) (node (node (lf 119307280507017) (lf 702645109854011416) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 7896017207143898185774) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 127556503011396) (lf 7986798631) (lf 7986798631)) (lf 783705504496336912))) (node (node (node (lf 13355786375) (lf 878307491728326696) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 7084324429206577840156) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601103884) (lf 109956800544840) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7852433461)) (node (node (lf 774698310208405636) (lf 109962102210632) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 783713202218582046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973401625) (lf 91268994875406) (lf 5973401625) (lf 5973401625)) (lf 3490073)) (node (node (lf 99516071190661) (lf 6641602564839673528336) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543129) (lf 1008898681950797864) (lf 4362543129) (lf 4362543129)) (node (lf 15101321433) (lf 134152767569976) (lf 15101321433) (lf 15101321433)) (lf 3490135)) (node (node (lf 103914386137229) (lf 8264898033328603856920) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 900815588623450158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 129757942218856) (lf 62129453998121) (lf 62129453998121)) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 7896017195049270280216) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 864790090139303988) (lf 14430036103) (lf 14430036103)) (lf 16040943819)) (node (node (lf 110511187370119) (lf 11678277678) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160329) (lf 105563585773596) (lf 128105521160329) (lf 128105521160329)) (node (lf 1089988771729391762) (lf 107761266884616) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7047159865)) (node (node (lf 10671480971) (lf 131948912214051) (lf 10671480971) (lf 10671480971)) (node (lf 4362412049) (lf 864777995511398430) (lf 4362412049) (lf 4362412049)) (node (lf 123159866572952) (lf 127553281785876) (lf 123159866572952) (lf 123159866572952)) (lf 3260711)) (node (node (lf 118207768879239) (lf 810727103401459728) (lf 118207768879239) (lf 118207768879239)) (node (lf 104466222563498) (lf 7896017206044386557996) (lf 104466222563498) (lf 104466222563498)) (node (lf 1876069) (lf 135254426697816) (lf 1876069) (lf 1876069)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 878294296917508126) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 83568521478168) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147973) (lf 123158187999296) (lf 128106595147973) (lf 128106595147973)) (lf 1957999)) (node (node (lf 7379454317793767399558) (lf 1080962874132037667) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3020251149) (lf 1008892084881031196) (lf 3020251149) (lf 3020251149)) (node (lf 52232641372183) (lf 8560117987306438590472) (lf 52232641372183) (lf 52232641372183)) (lf 1974465)) (node (node (lf 9731948684) (lf 6420169578360718196752) (lf 9731948684) (lf 9731948684)) (node (lf 64324987297813) (lf 6641602578033813061672) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321749) (lf 101165136543766) (lf 6510321749) (lf 6510321749)) (lf 3375425)) (node (node (lf 31337759285257) (lf 8855337954478412857360) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548445) (lf 94563637755948) (lf 1548445) (lf 1548445)) (node (lf 16443547845) (lf 107764488110136) (lf 16443547845) (lf 16443547845)) (lf 3408255))) (node (node (node (lf 1543577607) (lf 963877533244899358) (lf 1543577607) (lf 1543577607)) (node (lf 1035920284480454790) (lf 7895918118056491204636) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7181279307) (lf 900825483691229248) (lf 7181279307) (lf 7181279307)) (lf 16175194349)) (node (node (lf 24740957888517) (lf 15033983072) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709974640019669132) (lf 6420241643651337650206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798002144061571222) (lf 1146892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529)) (node (node (lf 29139004497941) (lf 8855148803294062952464) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 11274911784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843423) (lf 108862791794726) (lf 1843423) (lf 1843423)) (lf 3375437)) (node (node (lf 119309428007061) (lf 86871619387416) (lf 119309428007061) (lf 119309428007061)) (node (lf 565315) (lf 11677564974) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 135253084520516) (lf 15638257863) (lf 15638257863)) (lf 878307490117713936))) (node (node (node (lf 11208417415) (lf 1080971124227833896) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 8855211860285916020764) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040845511) (lf 1080973869248577608) (lf 16040845511) (lf 16040845511)) (lf 2023543)) (node (node (lf 1171471) (lf 1080973874818842696) (lf 1171471) (lf 1171471)) (node (lf 3154485289) (lf 98966650126366) (lf 3154485289) (lf 3154485289)) (node (lf 5973385289) (lf 127552879132686) (lf 5973385289) (lf 5973385289)) (lf 3473693)) (node (node (lf 810733705035423890) (lf 774698305845559312) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973658265) (lf 1080956277062533160) (lf 101716973658265) (lf 101716973658265)) (node (lf 106994141370981130044981282) (lf 127556503011396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835)) (node (node (lf 120958896808084) (lf 7084324427007554584600) (lf 120958896808084) (lf 120958896808084)) (node (lf 125357748953282) (lf 963865983540887598) (lf 125357748953282) (lf 125357748953282)) (node (lf 132506789404841) (lf 134156257230956) (lf 132506789404841) (lf 132506789404841)) (lf 878307490654584856)))) (node (node (node (node (lf 1335435) (lf 878307490923020316) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 117657945423896) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 900818887158333492) (lf 48933166964805) (lf 48933166964805)) (lf 62129722466349)) (node (node (lf 110510650499205) (lf 878307492130979886) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118005452542083208) (lf 117658213859356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 64327135043605) (lf 127552476479496) (lf 64327135043605) (lf 64327135043605)) (lf 1693417238545760312)) (node (node (lf 11745222791) (lf 5829855753602429288464) (lf 11745222791) (lf 11745222791)) (node (lf 11215908652483279650832) (lf 900806791993557022) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 778323) (lf 107762072190996) (lf 778323) (lf 778323)) (lf 3457325)) (node (node (lf 7895918115861830975622) (lf 109960827043856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 11543412780) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 135255768875116) (lf 7047258149) (lf 7047258149)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 10940039198) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 1008889885857841176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 117661166649416) (lf 128106595147913) (lf 128106595147913)) (lf 16175194343)) (node (node (lf 9597722763) (lf 12885450816) (lf 9597722763) (lf 9597722763)) (node (lf 7315234829) (lf 1080949679992766492) (lf 7315234829) (lf 7315234829)) (node (lf 119311441748167) (lf 127552476479496) (lf 119311441748167) (lf 119311441748167)) (lf 3187075)) (node (node (lf 1543675923) (lf 702640712344371216) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 95668786282536) (lf 134702591025331) (lf 134702591025331)) (node (lf 6241820701) (lf 127553416003606) (lf 6241820701) (lf 6241820701)) (lf 3522881)) (node (node (lf 10330573028832560988180) (lf 963849490866536464) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 532543) (lf 963864884029325356) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 127555697705016) (lf 1892455) (lf 1892455)) (lf 3539327))) (node (node (node (lf 2617368583) (lf 1080971123556745246) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 6641584557038233780252) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 105558754033728) (lf 59928551710789) (lf 59928551710789)) (lf 16577896691)) (node (node (lf 95117487743115) (lf 107215269232704) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449468967) (lf 774706002426953758) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 134149814779916) (lf 1777753) (lf 1777753)) (lf 3244303)) (node (node (lf 46732801187861) (lf 92368640737296) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 7379562412976084877352) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826975) (lf 130853024677926) (lf 1826975) (lf 1826975)) (lf 3490125)) (node (node (lf 972878684850667668) (lf 7895918115857467949080) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1614019) (lf 131953073193006) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 130855172161606) (lf 16040911015) (lf 16040911015)) (lf 963877532305375248))) (node (node (node (lf 1122313) (lf 11544059948) (lf 1122313) (lf 1122313)) (node (lf 7046897705) (lf 783712102170083356) (lf 7046897705) (lf 7046897705)) (node (lf 130856783528134) (lf 131948912214092) (lf 130856783528134) (lf 130856783528134)) (lf 135805928259798)) (node (node (lf 25840603750407) (lf 117653516156963) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362461225) (lf 810734799982854174) (lf 4362461225) (lf 4362461225)) (node (lf 53332287234073) (lf 91268994875406) (lf 53332287234073) (lf 53332287234073)) (lf 3408159)) (node (node (lf 1237015) (lf 6641611572038928285712) (lf 1237015) (lf 1237015)) (node (lf 105565532881048) (lf 95669054717996) (lf 105565532881048) (lf 105565532881048)) (node (lf 1876163) (lf 118760544075846) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 1288081172555022350) (lf 6641611576436974796824) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 125357547602052) (lf 1080959575597416494) (lf 125357547602052) (lf 125357547602052)) (lf 128108474212521) (lf 83568521404440)))) (node (node (node (node (lf 7158066364012550996100) (lf 89620667334684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 864774696439644184) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933166964745) (lf 963869282075836468) (lf 48933166964745) (lf 48933166964745)) (lf 16175177963)) (node (node (lf 92919001391241) (lf 1008901984982138926) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884478223274941366282) (lf 864776895462899740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974708232082422267924) (lf 8560027915313891016712) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1941725)) (node (node (lf 9346855575561) (lf 6641512492847125954576) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 963857187447865374) (lf 16308936883) (lf 16308936883)) (node (lf 1827037) (lf 129752305074196) (lf 1827037) (lf 1827037)) (lf 3195187)) (node (node (lf 963857191810515078) (lf 123154966773776) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559213) (lf 864785691555921964) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 8560036937906308562980) (lf 7852564517) (lf 7852564517)) (lf 3424633))) (node (node (node (lf 10000375941) (lf 864780749256523806) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 6346391615862070296604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906121) (lf 14362001484) (lf 128107668906121) (lf 128107668906121)) (lf 1080995317913796782)) (node (node (lf 13624270987) (lf 688195) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 6641584558137745408030) (lf 130303739125901) (lf 130303739125901)) (node (lf 122610110881943) (lf 135249057988616) (lf 122610110881943) (lf 122610110881943)) (lf 3260675)) (node (node (lf 14161191059) (lf 6346391609265000529936) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 7895990182247599030312) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810589) (lf 101166076067876) (lf 1810589) (lf 1810589)) (lf 3293509)) (node (node (lf 84122774184073) (lf 6641530511643681980440) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 98967723868206) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 8560262128882793775160) (lf 7047274535) (lf 7047274535)) (lf 878288798419763216))) (node (node (node (lf 4765048839) (lf 878297596123529256) (lf 4765048839) (lf 4765048839)) (node (lf 2751782921) (lf 8264898035527627112476) (lf 2751782921) (lf 2751782921)) (node (lf 12249052438445024641036) (lf 1008911876090396736) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16309182643)) (node (node (lf 95118293082253) (lf 1008911880586788928) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971431) (lf 95668115193886) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348809) (lf 127552744914956) (lf 53332287348809) (lf 53332287348809)) (lf 3211543)) (node (node (lf 99516071190675) (lf 756683907872915472) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639465) (lf 7896107275837910876200) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401457348696) (lf 118759604551736) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490133)) (node (node (lf 1279072873654419468) (lf 6641584554839210524696) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 46734412161093) (lf 7896071250339426730030) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 129756868477016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 756694357796782104))) (node (node (node (lf 40134926016521) (lf 94568939356204) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 8855220867485170778140) (lf 92919941079177) (lf 92919941079177)) (node (lf 130856783495310) (lf 81372987424776) (lf 130856783495310) (lf 130856783495310)) (lf 7986913385)) (node (node (lf 9731956875) (lf 123158389325900) (lf 9731956875) (lf 9731956875)) (node (lf 7583834159) (lf 109961766567966) (lf 7583834159) (lf 7583834159)) (node (lf 123709622509769) (lf 127552879132686) (lf 123709622509769) (lf 123709622509769)) (lf 3178789)) (node (node (lf 47830836387863) (lf 783705505100316688) (lf 47830836387863) (lf 47830836387863)) (node (lf 516157) (lf 7895990184446622285868) (lf 516157) (lf 516157)) (node (lf 1892547) (lf 1900648) (lf 1892547) (lf 1892547)) (lf 3473761)) (node (node (lf 104464276177038) (lf 783709903146827800) (lf 104464276177038) (lf 104464276177038)) (node (lf 12027736542807803314182) (lf 109963242962996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 8855486620552901755048) (lf 1080953530968047640))))))
set_option maxRecDepth 524288 in
private def p27868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39a2722c0731c8939861eb8e609e37061c00f42d181f6007a165c2cb070e0b4278cc52308f93b6631c8654806700cc76c478984c21e2278bc43507b213047684f158a3e3c4e291847887e716ac1f9424f8506019410985d7049d3c4603282831cb11c4e39687128f13082c16b86470f113c3e3058df09ce3150c7384f0d842609440ff4f0b8a521352784c2130bb6092a72cc2131cb11d6e3d4875a9db30f3c2ca8ed89e0f39d42958143091d0fa61e783e88483082c1204f0580de3aa23c7c111003d134e10584d28da71b4c3c785ea9e0704dc0d381849dfb072c77e4ecb80e23b2a3c8c4710a5513261ec80710992104a23fc7a70f2111ee23d852708fd186615b859908b61862780c70b0631181e2e4805f04160b5c3034eff839a3bf601c80ac8c0f181c11f86330e261cb43cb47278f5a1c9c1c0442f8b9e10ba1fec3d107f93bee0e68ef9807202a20cec21303393bde2d286511d090fd61eb83f48e3314a429384ca8e171c6438546dd8f4a1b721f9c3d700860fca19fc33f066a0e3a30cc6070c313bd632e86789d97173c1ec84331d953b561e88ed51dc23b6e76d8748885f169c2174ef3807e0392778c53b1ced3bbe109824e9ddb0d143364eeb802a03aa217c42f0bf53ba62e48e8c9dcf042c0984e8f8dd61bda39ece8f0e793b960f381729dc7082c2e382409dc3082c2e482409cd3174473444a787a2171425384009dbf390c3a24edd868a05c276dc7770e213a1e2e98799097f160c31f44b9897e12e429544d385ae08fa218c3d908623a1a268c4d10a4a134a76cc49307d11d1e1e7805d083212c476a874703093b5e28784050a11383e1eb8e0e8e8f0d4c3a34ed58b8a12c420046d18eee1b42769c06301593b462ec806708253b3e01b81270cf93b362d286008daf1e7436b4ecb8986104a3cac00700060652370c1850e1e0d4e3ca86e0869f0d4c1c2834e9d93150c1de86a71d8f380c0fc4e418aa61014265419d80e639020ccc19d001e06626a3cec71d92351c1378d609d9309cc13d8d3e9d8f325c646827119113b16108804104693b0e1ae83571421282e1b4836514151c5e3cd87169d8311fc23b80bf02353afe2d9823a9d7b182c31f4ebb816e038a75cc3831d6f15441024eb5821e007a128c3c304a1065e09d81969d6715c4758c5730c7d1e3e396878e82d70cec0b54eaf8cae1e62756c13b02e13aae05b811a8cfb02dc073467b8cf615f433e4e6587ae3992754c2130bb60942753c3bf1c953a9628f852308ed0fde1eb83f68e570e0439c872a9d470f5c2d783f69d430b2416882a301c9391e1e18e469d3f15442b54e8b816e03921ffc2150546007a042c5c500a60ffc74580849d1b014c7464e9d877e0f323a1c10502611ade35b874307fd3a6e008858c9d3317241ffc3d107fd0fbe1eb83ee9d2f0f4402f84009d2b084c2eb858c9d27050c25c848e9d23018473947018e023a3e3d386ce8e3b1e7438e47898bd608fc70587888e331e9438c4e8d87a20ffc0418e8b8e861e9436647ab8f561eb43ac4e8985420b923aec7a10eb93a1e01e83f49d0b172c2fe4e8386ce309a112c2091c760892740c77b0abd1e7e1ca83c88d8b1b143cf43e7879e0f9a1fdc3d107f539fe3d287429cfb39f46aa82551a8d39f613682611a79088610482209cf7018c0544e798426175c2c68013049d39de2a7856a9ceb19642954e73854202f408d4515999e048467540ed827605b2074c0e9000a03b2233c6750d4911863c087830e690d0e230851508cd05d625a87650df105be0b7800702e902c6108803b0b620d0c1448238815f02c400180ae8d77011c1f846b980021aec35c4e718ac239be3548e6d9c021de2372c7a10dc939ae2d383ee9cd3084c142824e85bb02f416e811a9ccf16ac1f74e658b560fda731c2a1058d39862d9804907e51cfe3bb873e9cbf1e9c3804e5d8926289a384c13d071d1b0e361870894df032c0668a6e9c9b08a400f46cb8dfa158436587848deb393437a4e5b8c5e0baa72cc5db049d395e10982509cab05040ca4e5382760652728c53d0de1393e08c82ea9c9b1eb43bc4e4b85420baa724c3711c55391e2ab81190409391610985dd04a11b6e3ca86da8e4b1b2c3924e438f4e1cf2720c5dd049d1d8e3d687629c7f1bac3bd47678f061d9a3b2c6c50ec938f61d081f09c771cfc3bb87069c730e7c7114e378e7a1e9c3b54e358e461e843764e2f8a7e38ba719c73d0f4e1e2a718c31505fe25f2717c3af03e138b61db83bb17b1363615082e69acf17342fd468d8ae219e2302c6050d121a2c6af46059ac21a346c446038c0615c4302468f9ace36343478d928f33174c33c46c78d8e1e62715c39f079938a61b883cc9c4f0db46fe4e25842a085c1c74e2385420b32710c7310dd71ea43754e1f844e0e9416347218f521c8270ec3db07ba14aa70dc4db090a127270cc4850969385e1998e1585420e941c74e13874e05940f74e1183e207b41d381709c1f16bc1fa4e0d8dfe382e3d2870a8e6f1b2c39b4e098276007a703c72f1c0b1eb437a4e038f6a1bee3c186fa9c031eb43d54dff86d637f61ce83cc9bf70e941644df98f561eb439746f1875607c2364c6c90de137de670864519c537d62c18573075e14fc0f786a302ca19b26f9c533072a07822b2c545076a07e22b1c5650a22158a6f8c45308ed) (ReplayFast.packedGroup 6 0xba6176838b05d140161d39004a053042c31c82eaa04f39d42474bff86b62ffa812c5012001408e0c781d8a04316a411d4fb38d4e3e541ad8fb2a03f19d425a501d8a7a384a80dc3af03dd40660ae90178916051280ac3bf1c51404e0358248a023067423d500f8c6240361de854b0d51402e0af8167003d40263d1869684370e5c10d835f0661401e22a80c0a00b05940f55003877e389a25fc57d097d400629e8e769fff090c1bc4ffd89d6289a7fdc65d1ef53fe63498f950d4d396e0778e5a9fef01bc1244ff588c614642ad4ff38ba618fa7f8c52f09d6156a7f7c5b10b5a1a8a7f6c4eb09393fae08181309fd318e4085847c9fcf05dc25ac48509b612d23d1c7250f453f5622a8fd48c43189c310858c9fcb024c0994fcb8a8e3f2a7f1c6751fc30edc3534fdf844e0c741a44fc58756037c0f5815d02c6021c04f83ff1f893f7624284db0cea12743d586a69faf03747eb4fdb8ba217ea7ecc6310d513f5e06b801e9fab03fc0604fd3844e0a427e8c53d1ca207bc01f80d902ba007a7e7c5d704953f261d58fc89f9b1bcc3b04fcb8cea1a9a7e4c53d1f013f1e2758aa89f8b037c0f582cd058e058c7e04fc3858e3f062d682389f7f0dc404681d89f7b05941a64fbb844e3edc7dcc69905913ede113834a9f6b037c7174fb38cce1a4a7d8c40d0b193ebe2908e769f5b140473b4fab80d6007a7d4c501081e063c2684f8585123e127c6c3c31f193e9e27085629f4b0ef43538fa39c0607ea7d0c14f03c13e7e0bf8c4a9f3b0d447cdc38d05913e663178bd701de3a9a7cbc6931f2b1b143d84f938e5a1ed27c3cf8708bd3e461cb853501a63e3e0ab81e49f1b041c75b4f8b820e0baa7c4c5d104953e1e3aa86ee9f0b00ec05647678ece1ed27c1c6c50d2d3e0606f81f09a571bac3714ca39c6a0cc2642c53d03e1320e6958c8500be01746414c859a56328c02d8c849a57013c02880531a5500b62d0802c9eff16a47bec03b046d1dd621b8774809b0134091808083d300fc0b981e90a5538260348e0889431d642504f7b827a0c8a171c06b05c53de62aa82029eef01040994f31892e3cc23c1c06b0f053dd670582409ee709ac2cf832f01021c041114f65808a3d927b8c55504093dbe32d83229dcb00fc7724f6d80de3bba7b5c04307e13da62cb802c9ecf16cc02483f68e830aac1c746118c220aaa2b9c5830ae619b22dcc5970b72191c3a0802c8da709f40ce44bb8da6020a25bc4bb096e14aa0acc15904453cee0238e0e8e53118c3aa872885030a0479d479188d61e42269c5c309a53d9614585a91ec70d0411c4f618b4a17ea7a2c5a107cd05667a281589ebf04ec1014f5d8bba09327adc06501593d660e38e7a805b00b415982209eaf16c411c4f55874a388a7a9c18902893d462d482368f170efc6ff47419cbe1e2c2f546c38e821b0c1114f4f80be1724269473b806a165c7a783e90e76390c705878b047e0bd42f54f4f84da108c71d4f258b963c927a6c03b059538ee2d082211c760fa248dc2f112353d2e1cf83cd07160b327a4c5b3046d3d1e2a984ca9e8b1b6c3824f438ab21aca7a0c5c900be0b5c3ce42e385c60b462eb8e56832f04ec16881968f070b8c3c14f37857e18363068f369e7f157c35f877a9e7b176c12645258a4a14a423e4f3b8ba23bba79cc6111e6f02e4155478187821e02326c5cb0b4619342fe49b789c213ac4db4f358b4617f2799c6eb1be524ae27c84e112553cc62ce83e89e5f30dc0bf8afe9e5b0b5411f46d78dae03e2795c63908f53ca61d081ee9e4f0c740a24f258ca217ea3c4c7891b4209846cd46d78dae1af2791c5270ad53c862a882009e3f00f41f8477580ce1dd2789c557040128a627084f914513c1e22a847c9dbb015c16a85bf047d3a662ca85ea8bab175420947a59db63b82193c3270701016602c87a48f3b1e7474c4ed58b560fd23d6c5250a5211e23d4c455003d1e9e06a801e8f4b3a642e482d50f391e8629e81ec8f3b1d2c389823e8f371944301478984ee09746cf47879cee153c78c47838bae09323c0c55704091dde2ee84128eeb173c20947739cee153c78947719c3a3c1a3b7c5db0cf11a3e2df87888c0b1814347476d839e3b7230cc6450c311ce602f8ed482d704f40b544678a8e119a10fc209043d0876104821c8447082411143eb879e0faa11ec20b047910061e88400847f082c11f440387a2100a019c42300651bf639c86fc8de71ce437947158f061c523afc7830f011d5e3c1875e8e5b1e0c3ab46e78f061b9a36cc72d0db11b063bb86c08e931ddc3a447558f361d523a6c79b0e991c8e3d087228d7f1ea435f43818f520e023a8c7a90ea11c7e3d6871e853f1e7414f431b8f4e0c6a35ac7a50d6915be3c3856e8a3b1dd428e47298ee2147238fc76d0a391c563b9851c8d7f1dbc28e43818e520e0218dc71f06350a7e38a829e80031afc00046bd8d7a000235ac6b500011b0636080009e3b14f474f4ee180be3b82768c3d91da1094610982509d7f084475f4e9387ba3a4a74cc05f1d311aee1eb86ba9cd70efc7154e6787ae399a2ecc3d71cd50b7603582dc85570854155424d84260932125c213049508ee108823a8473084411c4237842208da124c21304910fc61eb83f088270f642094323842e0c8a247c3dd091d08d61088234899317642644e6980de)) (q (ReplayFast.packedGroup 6 0x380e31891011c064032869c2a1229d189e31390d2a29f0f0c8a7517781c20b1a70cc4dd1c3145b67e7916ca2eb3c247e78e450492404c037903aa2e7000c12451718f5a13328b7cf091c8a092403784d0a2db3914809847aa2d70c7409d8348a2d30e341a8516780be100a5b3d02d16ce45961848b9aa29f18e472750f78cde42fa5b3c3b7061e2d9c1aa836f14be0e541e487310dd643da5b3c315189a0c3c1db811d229e297c5b38395213a1bac398912f079118761c4831d0c373ad4102456d8c3a15b430d51638c523eaa8b0c1e30a6e311286ec3a521ba0d228afc227059545760c38eb485530aa4309515ba22a13328acc50322af1014221515587523eea8a9c69b1c3a414a8a8c53721fd453e1d482270c5245367508fab2297059c1a45149872a42723dbd0e90f6d451e202847aa28b063c20584d0a2870f7c1a14f9b87120e347cd5141842e445a72dd00d1cb6421a89fc18d213544062a59100a27b18bc32a4f1b83163c6a89dc06101553ad608a8eb4a2730ee40fd478f822e1e3a089c31d1c290436089810ca26f08c40b3834ea26b0a4c032829aa26733a48098d4ca263149c871512f86ca2d4a896c2311d1544ae0b08169003d44a61b38a1893cf0d941b389e6a24f4174101460b8c160b22892c2fd062a2fea891c5d704261634152838ea2430e341c3834a821b043400f511f845e029414d511d82be007a835c3db20d5446e18f8660a2330d2c1a68045046d1b9e37387348c27114c3095117863a007a88ac52908ed442e173910b05d5444e1da8b06a2230bf41848b80a21f0ecc5ea510d80d63962885c06b1ddd44260f881ef007e19f2883c227052944161fb844aa2070c7c1c7510181ea07ea87fcab5213a31d287ec31f06a143ee86e8350a1f30e3c71282a50b1942061ed9080a1df0e9487750f796ce427452f50f5861e0bf45a04e1785420e9470b82c6a1e702f415550f184620b2a877c2c921db0ccc1c750eb874a0bf418a90eb17f6089c86850eb861e0c545b950e98e6e0f22873c6eb213943961138fab0691438e1528612a1c308bc14d50df9e9208dc01d844aa1bb0e3416750db8c6a18dc2c6421984320a6a86cc3a703dd435e113829aa1ab154c23e50d3874a08cc868c2a105913f1685b8fc49ee700c47b9491f884a247a7f6c52f1fd9433e2d783ee9fb30eec7ec50a18a8242824bac2fd12e93ef608190349f6f0e9c7de4fa187323e82796c3a51f6d16e613685b89c7700d471d4a2989ea28a202bc0571e590c6e107831a853f083414f50678736419a85fc54b217d3d1601a8f44a11b174c8464f8187563e0276ec2611db942ee1e08eb6a137155c85d4ee58b5a3b9219dc33b213542662d790989e9301247a44f7f851a3dfa3bbc0730eed3afe0248ebea1970ef47028e01219543361e0904aa197152c85f81f90cde05dc26750c9848a3632863c5310ac1419e29c9066a18b14e41e48e2120cd4186299839909f2157c71f9060a18739841f982c6a18307c482f80e6a17f0ef435350bd8a6e40e284ec539213942ee1e18119040d42e62a1855e9fa30eac7e84f9b863a3e6a85bc0df200942d63bc855ea1671504299855e82eb05d40fc50b1871642be1c182c8a15b15240bf81f88257042409550ab8a8a158473887790c5e381475380ef03f542a62ab90a782120812852c55f214739b435350a189b238627d5c38d070a089c1644f9b85ce0bac05b8faa989f0e947cd834a953b2a740658c4ea13f1b2c0fd509d8196078a775c4eb18a13b9602082c304750946128820283cf00fc0f38eeb1dc9426e09e8f6ea133011c1fb5097806a16841f4509580c604ec0df819a9e63130433d46c38b4200d4361479d80be1e72361cf31065e1b0a74dc0350b42088272ec0131d351e762e4879c923f06c472e4915922a247c0a88930922b055c0a98914a12716ac848c04307ed423e0a982229dd3008c77443e78b2a0f9a846c60b0c9e18fa845c1bf014d05662cf832f02b142267068220a10f152c0fd4e079c0e0f227aec0731eb9421616a89529e030b5c78084d2a107191c477508187b211da774c25f1dd141fe1b78290a0fb17442fe4fa58a963e9283dc5d120f526ae83e897512d60bd44d5497585e20bfc4ba507d92ca2614185897aa0f70a142fe50798b4618b42bd85faa0ef3834269502f808a40ba83ac0d312c91a3e02f868e9ed309b47b450738c163a52838c231058d41be3a484028f271e4c39f83e68e37397c38d506d8a8a40fa385c5d10499170e16b85c300a20c64385823ea0d70f6424046b7882a1ada834c3b50791419e06981e2a0cb2604274897c9e57101408c8f2a8c1f183c2955063842a084c17250618a663e8282fce2f007e406a82ec1910326007a82dc5430a661afa82cc50f09a140be1a3902ea0af0a9c17550558c4a187c2c650538cd219ac2c650518afa15c4336504f9c5e14fc1d781ef007e0fdc75186250d4541362aa818d0401412e2aa818d040541262999039208f38fc2af50458a6640e4821ce3f0ac141062948527099d40fe0fd86f58dea157a81ece011c0a0ef480681fb0c5e03bc240503b8aa63c2c2404ec98cde05dc7645039873603240f15037820a103c23d5035811204c2819c48509ba127280dc53f203540c604f8132a05f16c411d502d8a7e384a815c24305210bb62a9840f0901) (ReplayFast.packedGroup 6 0x1554893523180de3952880c3bb22012ad60a78ab4999b33347628d3ea45f160c316522d881e01d2915c59f044148a6244852aa3933ad48e4801ea44f054c819522581de11ea911c4530c5944d61de91351f95488680d905f02e1487e1d6838ea43b16bc336519d8bea467290dc5e31afd486600b80110235485e2f080770529197e32f848b06454856603835b185d3c6628f8f188f6f0edc3db4661891a1982909c321071d484600a800701c9483e00a80e48857178c1ef842a9cb738147008e5aa41b0464753509b82ee426a905c39123f948262028448a40f18a41644ab582a62ad2902c3591c423e82901c21104260a4a900c16f02a2341a8ffc03701c938a61e08e28a3fb0edc17051fb8e5e47e67008fca9843054461051f78f5e3f2a5b6c66716d947d6242849a8caf195c8288678a2fb45f437642e186b60f2205ec2e1017947ae2d691eaa3e718bc23351f1808247be2d48238a3db381484351eb807608e28f4c3990a6e055c0f04e5b877a396a1abcc0706ae30ba8b2c2cd059201047ab464d808200fc1a446118c2219345b3d165185d29b68898b671531184632686af0c220dac53651e7833e07528f2c5571c39478e001816ca3c300e4148514b845a452a8efc54b077a07e2843c3bd210d3d162f68407088931b68b0803b069128de20a8f44945728ac27d84f318d928ae51b84ef145539ee3ca8e7aa25344a461746118c2247761ce8e9ca3b7440c2c651d981ce07ca8ebc5a90b4a0d3a8eac40522e3154c8b851d38c5e03bc1745011a0220ba23dbc7b70d510b9e10a821305cd45861a49161046d474631d863d0b19473e317900ca36f1dbc1744e7991c201bc1724b35807e01041a74a6d94da2cd41868b7294db0c141898bbc91c339e4175461194da193447040bd817a1842470c8e106d62e9263cc4f318f1464e3759038944b28942738c6294db29b48c947678ece12ca8c5c48b0a5529b6536918a8c37155c70e861aa317462c8c9c64d1749462637c917d8dca06da7d8c47d08f6114c7d848ff91f623fc00f4a6d94da0e9c8be5161869216c41a651518cde135230ec5570c3945363a8875b08be444628d8498974b44445d28be0a233051c80d41758a9213740ba4b5d869616b488c4a6d8c9a2d7453682f314f92e9617e82f3174944d63da86fb2159449670090bea1ff17e422550eb80d2065203dc36900f606f2654c061014d2d76654864d21fe2d748758c2f076603248948b66a1ff19348888ba4a1d744445f04f759eea1bfa85ec3c1040937f61e08dfc99530e748be8ca917aa2a641dd90bd0dd243ac58350bd873642f487f4ca98c9a2e6a364c6c90f6932661e08e268e8302fc229874084e3328464c8271195143ae7029100946746246468d4d04ce3582470c8e105e60be459a48e196820c145c0464d91c228cc32683a50a7e1a8c70ac6290d65322606c9135003d28ce1d28e15044e28cc34c90d0946728cc8928c88946728cc17e8bd4946723845198345203528ce3148a3291c323846448629062a31325b3c39507921cc4375916091c30e9470a822721a22382519c3a51c2a089c164838b232523866448b67221e0d544708a99072a28cc710ce2107912d9e644811d1c2a43ac11383a522c6457c1a4803f1d41238670a82270c9a2d9c1b788e111be2a948a88f2d069e316c18f81470a72032c8db8c5f0dde1d548a686150c56188c1a1858d07be315405285f10535454634c914d9c2a04741b78227074a4532695cd2b037943d629b90f494670e548a88a32a39b3aac0018e8aa2f3468401b9178a39714fc80d83450d4547260c58f1294670e5487f81e1213a054451951bb8a6e0e5487ac15103c13eee030806505c939e631e8eef05c93856644830f16a532263268c2e96bb2d9c6174339871a0ce416449e793ce2d741b48a2497f743d45ae82f917c119361d2864d06d60f341b583a507120e2c7dd464d96a646ec5fd83bf054243bc311862b0d5e38548d4831f0c9a3a1473c8e7c8c9b46ec5fd83bf0542385c357836d023a0b9c753864d00d64684644807b14312fee5a986af17f546a61d283332351471e0a89032a38b0fdc7b38043058d46ee73591baa3870e9411891768c9b0a842e8864d221547061d28231230519361d28e850c9a08cc16451bf801600740b651bd8bae18fa8ddc3a522fa462e357918aa373003412451858b9a461433c51b78196077a5fdc2f906262fea293c527236b036406051b39d6a3c4a8d8c6751f4946be203847a8c43188435ec6130b190a7e14f86bc82eb12140ba4ec7877a152c763900ca35b324c0918cea9913325c70a826d066632228d5c675189146a615e838ea34f080c0348204a34b0e940b480e103d5468e05391a1007207aa8d0c037014d467e75a81fea33b17bc2c6519b9ce63aac1665199880a465e2a98476a32b0e341635193874a0f346175191806e02a28adc55322b5463e03080ab000a046a8c5d18b17a94636247852aa31731347018b069a7b462c13782631a79462e6458257191146268c4826504c6325a8c4cd5504f6322a8c3c3bb1f9546162ba85fca2bb155c101915d0409380e1dc8e02a30700dc16346ab8cde1aaa8c0c233189d45fe3ad86e2a2fb0f041e64f3d80ca3cf28bdc0651ddd45e600680e49d530a6c14980651d510b4603282d09c9f18bc15083c31c9d))) (q (q (ReplayFast.packedGroup 6 0xb347aa838b054a27248f28e5ca5570e9475286a3067219a4335855907ee110c86c8e13068e1424164855307164aaa19cc3a506714abe298852f11e94aae84089c89d77177c5ae8ea51d7611141d492a10d4619ac1fb4ebb8bbe4aac5ae86530bda17cc3578ebb024a3a941fb844309ae3d4407783a90d464abc87c82a90f96414c3df87d50fa6150c1de8535207d4abe08c90f8a5570e9c2ef8b5d1d4a19f40f845df8bbe4aac94cc6290ca93e0e2af8f830ef9177e5ae90df0012000c00592ab088a010c02380490d5e177c1a786990ca9177e1d4844909ae1954092869906a20e241c6831f06f64154281867b0bbe092408c89330a66150c2af87790ef6396c3759298a5572d7475286530bda4aac15492a8a55b157c3bc877b1c0a1bac8439298a5573a9488e85571be24aa6004800b254f0ea4951d0530d45437e752816921b1295652a918714b942961c582029b3b150c8524b5da1be4a8c6ce840508e211ac1d492a70caa18a4312869f0d3208dc8c68b5d07ee0d440e7844aa54f10cc745925d824a0cf286fd2a3080a01b4003816721be0db471381d30782067a86fd2a302ce3674202847108d603bc1d492a70caa18a4312869f0d3203a48c6835121be135c5968119024a254492e925f8a6614bc49b495192ba25444ac853124bd4a9e9518167000e1014203806d07b2194c21981db03aa067c08c81fd165a4a96004823121de0a948298f9ca31b0c748c652a3880a156476b826f1af94a8631283f6a31b0c7c8c64d9da05a156476b8d9ca53f0e9c8a0834d069608448954d9da53e367432a8e6508953676202847108d6194c9504c9d9b3a329c12a8c9c9b3b09ac12f8d9ca5430e9c813853f02c2436294fc5591dae05a41d3929f0caa112c84981eaa53f001c1d3840508e211ac3299027a53614fc81386a2a53b0ef4836529b8a7e14aa14bc21104260a5a94cd299127d09462ed8f0504a14a561089294a53324b4833894aa4ff08b4025464d8c9a03aa93cc4f518a5495656a9067148d44ce1bd85c3a4fe41946468d652266097c2e14f538b5a3df237ac31d1ea507de92a92790a8a1bd40fb52978d16357293ec5630ef61bac3bc8e0501de49f42a281fb06fe0ed41dc8bdb14e642744bd5235927e0c0c937511d800a000c08d50f985962cb25abcb5721f20c3c17c8bd8a1f3268c17b897c96af256c59d82fd16ad27261d290f889ef447427b84e91391447627c89c49a7b34f4646826b1a7d41fe0ed81d902be067a473c4f509d6239a7e3c4f509c213ac6354f2f89ea3f1a6c7c0a3026135de01f911c9a5348d483f80ea810b28a40cc8d771ada36246948d8f192a10647978084a52b084c14852939dae04cc8498444a4ef1bac83351d78bf249dc72284489bbb37446ee842119693e761d28f9ca27716942d4857923ae44ec9408132a52304fc3c8528180724474056527b863a0d42929c03906a144ee59a8c4f01d543b609990910885419657e83651581368693f927a9b3f494c93c4cafa0da49ea51aca351dd5327e1d2915f044e43448e64a35a502419427582f712bd047e675811f199d09be27c826e823f047c64947df80ce00ec055433da4ca35f2138c5450dea07e2137c4e11469099e01d913a84cb0cf4876426383aa0d040ec425b89f21f7a12bc25704ca098c12d827304e1099612b827b04ca09c2131cc9b04ce366a12bc263193e095c1378270993f368c12c8cae84c736846cf8263193d4a3e0b3815f1d69279627c84f513c943ee1d28043008e43ea926d27524994a366bf8d5d0d163612092cccf024a324a945c36f050614242255289871a0e1c1a8528789c213ac62e528582be059c3c751699d420b2c164803f22d149b60c685030999492e928926c95770c2455d496d92da0bc4832496d89ea25b2596cb2d2495445e7129117071d355e16c82d51aad4a0e3af8560a5030bf418784eb167949964db8405135b13ac27a89aca49b2b5457082f3128d492e926924b24ca2cc2926cb7916720c144bd4b2d965a49324eac4f909d6275293fd27f20d941fe113907ea4ff49441dc8bcaa4fb49fc93e82fd061e2af293fc941128e0bdc49e527d95c20be4561527ba4aa49e65618ae105de2b5293bc5f9052a3d9c2255275a4ea2b3c17e893ea4eb0bc41848940a4e715141da909ea4e313ac4a6526f95862b541828946a4db24fc181893ca4d726541828b90a4b313e492c52699c0e07ea933c3b920d93bae27a8eeaa4cb0bbc1798958a4c713ac4b8526189d62c7292fd251061224f292ed25d17224944187893ea4bb0c0c1828994a4b7037c099525989d6288292bc4e113e949569289253a4a62af41788abaa4a70bdc1818acea4a315141da903ea49f0d8c4ab4a3589d628d2926d24d12ca0c0c4a94b2d86120bf41878b2c96bf138427a8b5ea49b0bc417b8950a2d7089c8b5524b85f20bbc4b5524982124132923c5890aee19b2922c09f02613ac6828863e9d0b3a142e58eb0a487139c0bf91892159429e2ab83c1214d49063748fa0a47f0dac1914e5da43239742c650eba47243aa1abc35716a545de1149176a47b03840b181eaa47700ec0535239802a003c08d4e5d9cba006408d523788e61102919c293052202942fd4141828248ca91ac36f045a026414852338cba0c8a7cac11705d13e3e1cc85371f1d1a567ca8694a24f) (ReplayFast.packedGroup 6 0x8ce82983a50f82313c1a6823321c13c361d2864f0f8218d431b85572496454c290853f1e2a45a41ec823321b63a56798911a85bb0b746d686d3074a193c3e086350c6e155c131924b22a6148429f8f1522d20f6411990db255a446a16ecdad0ca21b4c32786370c6a112c22484691d2a155c1d287c122a60b7274ac3a50f82155c93e92a4809301241f846218b1a0a943104dad84c63a5423d4cc18c520e942e7847d0f82148c229924a994f36b46608261194d3a56369862904c6155c23e852308a64aac31483a50caa1f042e791529bfb15c420946d384c6156474a90fd22ba1b4c6fe855904c63a5487e864f0aae11f4294906b08f61a6483182130bba01cc78690550992446a831c6d31d2a194c14c92848da7098c2ab90bd1d2a193c23e84550a4611ec32986990da603a492e46d38752155c835902d235e453c17483c320c60e34369807322560d428d7ce4506f60a541a0822d23b143f6327855720d6194c8d792a121fa112c327847b1e62155c23e852920d61a6488d9055040a084493550fd8d3243f2950c5570c9e46bc835847b0ca61a6487e844b1dae072478950fd87524a847b38009008e43f482a52ad89920802955c3a90d454a0e94187b4a147428c2b0528b8a863f82935c38907060d2a870c31f21b53c160b281da9d2b49ac131928b252a4aac32886390c6e18d414c90e10aae454c92585211e2a0f640398e951e1a3c1488d52aba4d64a2c94a855704c611f423d86550a46114c2e7924b8752492a945d26b1bfa4a2c31c8b2ca04f0ea493e801b204d4a2e935855704c611f423d86550a46114c6fe85cf0aae0ea43519153042a453c596526b8ab24794131926b22ba4a2a935d1e504c6155c955836f0ab20ea493586350c6e391c07491d7024a3b5c3e58f1524954aae1318557217a4a167238b2ca4d74794074855704c608141c58613075211f423d8655024a148c2e787cb2497454c351515d8a1e4134283512d802a001c0734f5588b6333a131c6af04c5327e09f816c92a309541358ca490cf49bc43342dd9ece313a131c2dd04c619444a890d70f0628cc32783a50f8211d431a863708da18e4317927d22a6435c93590fb024a254c1dd8e708f830844925426392a20e9416e84750c6a18dc23986390ca2193c8e592a5088a1f0464f8f55239a049413192848f830e942ac91cb0f9e0e2c10187c10392143a3e7c3a5059244b416647c1874a472c8778e2522a645a4118822705760494955915d0f9e1f0417b87c8a2d30e948b452ab8576049494252a587ae0e947b382c91d420e2c02392a4a54714fc35149518d5e254416e86390ca20b8c14c8b2ca4fb4a6c29f83dd2545254635782dd08e618e4328864f0ab20ea48e580e905c6049493e8f67088a25441b7928f8a1e4a1686f8d7ca4fb03a414a90f8a4df0edc738526b966a3a2a91ac92b2412437e27a84f9124943161cd90c49d330f742c4857f0cf2132a16ec6af05b926de89581ee8bbf0f1493542dd936e18a416e902d0bbe327c74c82631eab135c93e4e99874a044415090df1ea9098e1d2919b223a01a41318ea08bbf156416e902d136e18a41d285df021e3a64283904b07160b3486fc2c90082039274cc5590bbe0b7486f811924dd28d61ca81e285bb26dc2ac86290bbe143c91a82dd193e19542ac850f1d3235f40888a3485bb18a41d2853f2036472c351834705920a8416e829124df28d46be5235936e18a42ab810f022a48d41d2853f20361a8c70e912b068e492e10a82c8a46b177c74c86549de71bac3988ebb876e0f2274cc5590a1e17646498d7d1ad626b448f81251de6342a719c5310a5e315a5f6c5310a5e2fb255dd26f15760c3c91a4abb957624f21f3ce991c660f9a4dbc5590bbe4aac92590df205a1abc1b7929501d243ec07781251d764a3c26b89b703b60f6c942528f8a864ab275dcebb077a41b44b6c96d1dd5437e1b792950aae420494790df03a6063428346f589161bd295ad2b514ce0bf453052b586120bcc5394aa789ea2a9a53ac4f514e926de9329197136d4ace298852f1361254687d8950a4d70ea429f838f066e1a8a925d2ab0d5e177c81690fb01d204944a8c9511dd6498c275830312bd25460778b2d0232492c9358950a51f155c840928ea22b445426a4dbf9cc20fbc35d85af069d09de6df827504ee33026dfccad04f236fa958c5430ac14aae2ac85df0a1e2d74945c0e91afa04944d64dad84be09e46d652758b2a1a3a8f2c3a923952d76717905f0cf9177e2ef85f925322d7286fd28f03b53ede7db8a2109c631727dbc4ed09b2288a3abc7570e692d762ef85f916ba112426b844507ae19542ac83a925421a64004822d21be010c023829b052a0d441aa836f063e142482a8553233204942ed852909aa05dc87d85431266157c3be86e51242266c0a881b696bb177c2fc85591f6e2d7281fc3bf1c893ede1b5829b05320e747b3844b1dae40547224b5d8ab2177c2fc865508d611c42028b5d07b203bc1d492a10d3e1a64225867d231a135c76b836f252a0a647db834d251e4a1416e8125071e0ec475d8545207e43ee2998aab8a6214bc5554ebba4ea251a5aec22d05360a54945804707521a7c34c918d06a1012602490fa939313842758b228bbf3aec2ef8b5d0c5219541d286291d4a1a8c334866b0bda0ce49558e8b074a)) (q (ReplayFast.packedGroup 6 0x92c47480ff017a23ac09945f38bbe0edc1dd8b388bbf150c737855e88e3130c83142bb857603aa14bc24b052e177c1ec81330262041407f846b08e20ea42f9853f20be406c94d89b7209e4a7c2da81610cb2123c2bc92950d32455c30086548be717cc34c8b3501d517ce1ec86550b9e0ea4075864d166a19ac35e45df852e067c12585df0ca61a6430245df8caa3a9495585a5075204cc23d80ff020a042487685f321b216d43009295225642042a985de8be7193472a915b0bbf28a46be45b58afe160489544df89f2495a15dc01502d90a5e14b824b033e156432992930a1d0a5e12588e90216042407784d7033e156432a86af1dae0ea4752850f0a124aac2fc85ed0be6154c8cc8669210237c435e858d0e820ec465785310a5e23c213bc39b03c5067e125819f0c5e193c32886390c6e18d414b8d9f06da0dbc7e783a904ee42dc3e081310212041407f847308ea0f1422490ef21f6454c15d8e9909be329c43342bb826635dc15d8f9c84ef067c3278d9f0c720a5c31a86370ca2092c47480ef0212041407f847308ea02f41b685df21f611241e2836f06aa368413b88e704c63a6400f85b50265367e0cf865111d23a5486b878314660e9432787c104960a5c782847308ea03fc08281090c5e367c87d8867201608ca6cfc3a50f823d2c6cf81da9d2b0a5c782824b052e23a407f8d2903b6059c0754d9fa0fe3a646bb4d298266092a119c3a90f8218d431b8232957b1bac51a48eb8752193407583890b690a5e0cf86350c6e1944327824b11d203fc236847511d60dbc14b90d7053608b41d4927d01d604ca475c19f11d211d412580ff021218d431b86390c9e23ac1b681cf0266406c1e283a9157a1f04877838d0576454c1a84abd8c9e18e41e286350c6e194405e8a5581d616d61d4800b0012010c02090530b6a476a475c8e9033e1e0c12580ff020a042431c86510c9e18bc47583a50f821abc85b8a3301de135c09990fb01ba29541318867003d23ae0cf88e90496042431c862f0d5e135c81690fb1b5a367a474c1310495137e26f88eb09b223a226fc4df09d2242252ac5430abe1de47028e011466421c565918715791bd62758a4c83ef419c5c8419f849604c408281330752067c2a98263210207dc31487c11fad07de0cf86af205a07dc1258133026202dc87d810b021203bc075803f0086076c1b791571afa3bac9398d9e85bb38840f1419f8d5e07dc1258133205a04c405b810902160f1408280ef20fe0d541b782dd0ca61bd407590ef0576067c1d487c125563e7428f90811aed067e0988109020a41fc2d2869b068a07546be819f02861e448768fc68deb001c01f91e685bb19543148277a1f6368494389c9077a421c70286fb0e5e1ed41e4839504ee0bdc52a4277a50e2cdc18184eb16f9098e0af86f483ef1abc816824b21f604c4085810901de04cc05b84d703ee1a6431480eb166a0dbc6d041f78d5e092c098810902160f1481690fb020a03bc09980b709ae195413b81f7039e098c2a986f521020b746d045c38b9a445216ec0dd07fe43ba131c3550caa156487d85070a8610cc75292ab0cc6178426b8f8283ef092c09986af205a04c405b810b020a195413b90fb0212135c13185530a0642040fb42778bde395c69441f7826203bc09980b7227618042c08d7703a61bd40bb8fd703ed098e12586550d5e04c4084810b0ab240b487d80ef023a141c2fc84d70c82170c15684d70bf210cc83580ef1b41092e16e82770496098c2ac86350c6e19443278ed70a1e3c5422292ab25523a8a16ed02d05b936b62a2855f0ef238048064cc181ea499a16ec2770c72194412584d705ba098c8d68cc106de324c6bf827912ad33066d690d71f9e33026d6d25f128a3b342a2904684ef09dc12582630ab23b5c23d427784ee098c6d6836d06de1954808862916591e7e1da879e9b5b09dc12582631b5a0a5c14c847b0a4a19541ec85dd0d323a5482a4ecd92d224cc83389989b5b09dc131847b235a0674660ca3312ad1ea62a9848088df03d489c42778496098c2ac906b0b9e3b2c21987a908de074c0b3815f0a0e09dc2bc92950c011ea6125826320d610cc2e78f190ca63b34237c24b04c641ac219833d8ab2143a13bc3d921aa103c3d4424b8d5e092c2378263067a194431c863721ae09dc0ec91ad198226b4932844899833db48424277849611bc19e865121ae098c8d69235235a357c13b8f30989f4a641d2865320d61f04660444b878a0e3a125cdad0c6e18e4131844b20d643848d68c4f06de092c4d69084989f098c22590e1189d36b6131847b0897098c87c90fd0c72112c1b78f5d235a4994842444b8896313e1318c4e889743f46d6846f0c9e18dc87c92a5089542166768d53194e4212898c2bb04c943f687c929908dd3b361b78ecd255543e623783a50ca61f041318cc18ca23c642e7865307b2330489892a6a1c31124835c65108f536b623783a50c52472a4b6c553099911be357846f04c60cf48d6863912da35f2237c33d0c6a18dc31c864f20d6112423784691b590cf6131833ca0d7098c328833d88f646b419e506380e2104a813c54520851af610b86bc9e6325641b389188d7b0e3418f86bc9e1b257c27689189b5b1014225902701d2475c7b390f8989f35f48d690de8da7147c95542dd9b5a1b4c1318f0d05b9) (ReplayFast.packedGroup 6 0x39c3f188031bee0acc2cc47c591ea10fc005801901ce1abc717800b0032039c2c285770c5a0f7409287d30f8a1ef43ed80d31bed23d63578d9b07ba0f6c66e853f233223d266ec00b003203ac83b47e387ba0f5c6e28ddf1bc200bc66e459989f21f8a017c599005d41de21f81329b370f74657495192a2350a44bc1cd03dd0f7644b88cf0d5a0f7264dcd9b04be326a44bd2af112e1abc1ee48978a86225c2b04e9989ae3a6483b51159b6e36bc20c8db2912f0f7431787791c021aa41db83bb0c72225a87cc0c3025d439e1b890fc9eab35ac7aa8d80a0f714bc3ea48bb88f21a96077908688eb028409843dd8b0a15fc352854f117618fc23a83dd02621acc3cb824f1cd50f76352854f07ba147c2a988bb11ea11d400580191e0b03ac09748f58b0a15dc1d78fb50c5a1a8c83d8508917715fc2c2863f0d4a147c2a788cf003a162400c90e7075e406c86082a10d660efc735838f067e0c8a352c57f0b0a18fc1ec83db08f23e0c0858e1d0a76439c467449587b20f5c87c43dd8c5e16142bf863f092a391c77888cf0a861a943da86fb0ebe431c77888cf0a860f641ee8847077a07e40bb896d11f223d42978f048d4b3bc446783dd0a861a94806866f1c82119c4274495892a22ea873c5850afe18fc723862f20fe150c738856106fe0ef43bd87bf100a439c42350fd87420f3287cc44321db15fc2bb83d907ae110405285fca1c30f641eb8d6b1aea10646bf50b78a5a3872695d0f502a234aa855c7550efd3f7620a8fdca11711841e450858a0e1252840d2770ef51fe627c84eb0ff1235e29888d6a0ff14cc298881ca0f7384c923507789f213843fd50638aae3e0a82cc537209f199c70d4ef39de6078281ec5e10d2d402e8f48fcd09393f7628784949f9f0f7c6b54fc78c5243427cdc3b71f353ece6ad8c8d084235827d5c41b192d3e6e1c891fb23f93e1e2aa926c83b702840ed4f838a7e38727b8cfab1e593db671f85629ec723d40a887f49e8b0eec2ef4f39876e3672798c1770cde1342782c4d90abd39b6736855a9d330f641eb8e989d130a3411c431787823dc2016c2b3062e00b255ec38b058d1e5e1df8e888db31e5c36c80f88b37166c55e4b35856a2cd238dc51f03dd0c5e38d8316844b00d41124f01868e0b2a74ac1271e2932be2a79080892b0f6465784949cdf12f47374caf87b235d474a841b082a15fc2bb86010bf63c9412986531b06324c6c0828f051a0a1c2cc8d5d1a86354401a805f20ee32ba766c57f0aee17ea74dc35b20d10e06106820f07013a660508442900713e44014e9781963e1a74ac3d71ad539be2bf85890ced36861ec83db0aae3682706c6ed0eba126a6d0c10908f1367e2b8857b0c59296e0a9814f14b534a65a38a5702a2277a676c0651df9048e64a812319d912566948d7c892712542498d729a5335fc20e8d7498e331c45b985e316c131c62f285e918e1344e01a83e8995f0ad413482208f4b014412f87a4994f07440564c4f80c6422a5ffc0451ec51e963228f008c332ffc61341c38f4a186209dc13b0386066a59cc67517a5231e33a88c6966b172412a80571c1a3a6a55ec2b504412956032803b04fe02aa51ec3a103d528b62e585d7052928a60a8917d21e923ae275852f217123a63188e7090d315441e08202844b1684112479380c202a230cc5c91d2d00be22d802f0f261862433c32f1a251d069418fe08e7715142b08e6d217d1af651c8a3d09d228b2112c22507d5198600791e28c7713e42b146258782449a30fc31f23a23e6a306c3c908c2158a302c56308c247f22dac3bd1f950b861c882e084971504270855e833f0e640f040bd87763672042c085074e02f40cf86532395067e04286af0a7e092c1d380bd033e34a41bd80d503de04c41a0810502160a542da8e568be7169483d432186421982154c63b0551176e0138d428a1b0ef485544f78b7e1cea16ec54b20790a5e2a38fdc832f01a40cb4265876e3eca042c5590496067c05e86af010a23a4132810b021204cc061835506f6475c87d8d7d13aa49641da823309ed09961bd8629044e143c2fc865505c60a52042c24b0bde0212119c39505b9021635782330496067c09880ef0266030c05e837b010a17e492c89d521f6421c27b8abd0ded08ce2ac86af033e02f41bd80850bf2050e2878d7c810b1abc125813102160f1407f8133010a195431b86351e722952042c6af017a067c1bd825304961564098810b078a0ea407f8133023a187c312860d01d6440c71282650016010c3ca858d052a3d142ee85db20b215642868084817b092c05e925b0286193c12580bd033e04cc06e82970026003c0b68232852f02f40a1865121ae18dc31c819f049a28cc14b80bd0286194431c90d70c6e093451986af21f618bc2f945ef821204c214bc4d713ca48241374143849602f492d80bd074a067c31486550f82096c0a185ef22c63cb41138669069246fc3104143817a092c314865504b6067c09980dd07ee0e943e08c4f020a0a5c26b826f22ae050a14bc24b017a1abc627810b033e43ec08480ef055a047432091328287135c3008a290afe173c2e6855322b63f5c0a184ca84b716948c040bd833e092c14b862f0c9e194431b8635075202f4098846d08ea49f410992951c4a28cc1d8886904b614bc2ef40bd852e193c31a86370ca2)))) (q (q (q (ReplayFast.packedGroup 6 0x3f42409c00b20b9201600590549007002c82947fb80163f5a3fcc00b1f89065e005819687ff002c1ff458d8016163200fc00b003d1fd601d8e888fe3002c94a919c8fdf00e4756428780ca0a1c77f47eb8506329a3edc03900c606fc05447d7872a14cc81381e28fab05440ef47d380160b3416480b71c991f26206903a8f7b0e341c383488f4f002c06d87a68d1f1a3c4f1835b13bd1a3e1b0836716891a2e52d8d288c0b424c90e86a28b0b3edc5124495801616b483943dd87ba325c12f8d5487bb09e41308c8a87b7419c8f48b1c87b305dc81d400b8f7a002c6cd88cf07b20f6c460855311d60b743bc423787221812005c00b1b36161411b9085108908de463868b1f49002e1ee83d908f603bc00591b100160f741ed91990f920edc6cd88cf0d1e1f4c2708d9c80170f641ee849508f60f6c8cc800b046e1f24435830f05ee1f5c085889c892b1f5437d87b5092a366c467852f0a861f241ee83db23323f8c48447d5892a1f4c1ee83d9244a421a3e9cd9b119e14bc2c2884a8f7b161441d47538a863f8a347c5850d1d12563e483b71b36233c2c2800b092a135c2818d9d0d164944347c675109d1a2e1ee83d92449166633a826487af18b435140138eba1d4a005c3d70ff2002c00985430b32235c2af45998d1e002c00988170d163e0a009c68f1026004c2cc92af217116661db87791c023f2c1d78f830b32154c3fd45998ef238041db8fcb06ce1ef4184831505fa0c3c2cc88d310f21f4c43147bd876e1e1439b83c90722229a009c68f00261ef47c187d50aa61f5a3eac3b70cea41ec6ce468b8ef238142a985570d151f4e1138fc68f730d9c230c5332172118400e468f8a66004c3fc87c9072a42e43bd86eb0fa61a3c3dc47d3872a078484e8f628f93002c45c47c59e661dea3dfc1070786392a3c4c3910f111ea67028e010aca3cc47f0468b80161fbc420868b11b91e261ac83c88cef0f0c7c54577a4a20b642ef43d79b36233a009c0130016366c46783d711aa1fc427c8367076e239429890b90f0a1cdc1e4801d072620647da887c87af366c7ee401d872a3aea009cd9b0026233c00e907f0146002c1ee83db0f1203bc6d0919902163a6494e883510820bdc417401d9c5e049c3c44019810a1aca009c3dd07b646641eb83d908860f7465785088017004c0058d9b119e0f7400c85770a8615843bc8e051c02007433b87e30f52421c6ab88928f533f6441a45998aa62272009c0130016366c467852d0a6614c47c0881c8aef15dc00986af0016366c467852d0a663e0441645778d5e006442b83bd1b36233c2a2800b07ba158473887791c0a07ec0778ea705b2228a00cd0a70027366c46785770fa614c400986af0fb6002c1ee85430ac21de47008fd9241a1f22009cd9b119e15dc3e985310f7e002c00980190b32143408d45999b36233c2bb87d30a621abc3ed800b07ba3a9c3e483b911d116263bc85628aef15dc831858907ba002c33b87e3100516266cd88cf0b1214c42cc90b70aa6211c3fa913511f116662ab90b68b1315dc8318d9b119e200c2a185990ef238142c4883a8b33366c2b088ce8b130f7400586a51d4d16161ee83d907b6155c23b45778aee00763f58d9b119e007435784f91126158c3bc8e0111a615fe2a18fd8803b0f7400587e30afe004c77783bf00160e7c1e682a1003a162491f838e8aef002c1ee85770cee1f8a2bbc5770d5e1f1435787d48aef1664005839f07ba16142bf857707b20f6c2c48e291cba201433a87a91139202e1dd88e8900b1abc18088d28b3319dc2cc48038afe16142c485771cba1e2233bc00b073e0f742bf8677077e0a8480a910a8cef15fc0098e568b331664401857f0b12433433b480387ba002c3f185990afe16142c485771cba0f741ec83db0f5219da3f1c3bf1b1916663578d9b119e0f742c2857f0aee16243f183bf078239742cc8d591b3233d416d873b10691f8e357800b073e0f741e68d8d06e21f143eac8a30626217a3e2c30105f221ba3c4c3dd07b211ea34dc543005d1a3e87a87d48d170ef48564643a3261dea134c78904d209b412a8da28b73138482445998a66497c405882d1c0620122c8c545209108de1ec83d70bf20294222402f89f2157a005c02f1b0216142bb862d0ca616142bb800b0d5e18b2005c02f00160f741ec83d71baa37b46e48de708321abc841402f846e002c35790e1005d08de357800b1d9900be43e88e50c2e23ba005c5850aee0f6400583d700321054357862d0b3211142dc8d43046e09fc12980a301ce1a2c32185911b8e00bc66f464387ba338c15b869a8b231644005801901ce0f64321890311121f6c0668cdb0d1e3362345c3dd07b20f5c6ea8ded1b92379c93a8daa8b730f641eb85990d5e0f7400580190b721a2c6e38de9056a2224440863108b621cc66f847b0216039a345c5b90d5e1a2a34dc3dd07ae372c00580191102216c22d80a301ce338a345c2b50c9222222dcc3d70b0a15dc357862d1b9216842cc8de707ba37b41ec8dd5088a110420a868b1bde1a6c70e85b91b721a147378d968b731a6c2cc85850aee1abc3168de707ba37b41d184150016162400c8eed03de03ac2dc8ce08d171a2c33f8db91b2e3c443478daa8b331abc6cd88cf0f8a0f5c1ec84431efe350c2c285770c5a10541ee857f0016006487685fd0146) (ReplayFast.packedGroup 6 0x381a419cdf7023a161c2c0863f106637dc44785870b0218fc08e9219042603d467382d719e13cce29982329e370e6484e46338d5a18ca460c4051181208e27f8e768c673c6c41183150c653c6e35888b490ff0d141bb481b90fe206a3ecc009002e03943ec4823823a3c6c35687d8901b20544068f9b10453cc64718631112918ee0ab863a8fb308541088f310fb20eb41634f31842a08441d182c71c413c6e08e8f118012005c07248338022005c08d821310663bce6ab8cea9ddb07241bd4ecd872a14e40f04ec786ce1f9a75bc53702a2240a43fc0c9019621fa426cfcb10993ad66a48cd5056f0adc15a8cc89d330f2439986c50426084427c86e7242e1a5a744c4f908c139be1ca8e4c91a70e544694e5da10e474c806488391060bc444f481f8a6614bc40f4e4d8a8a14cc1e482330e5e030c70281fb01de04b2704c213042a0f0c7044e2988860a3c2204db98bf60a520f6c53f03d91f667148db90f860c2c3ec4e298f9a238c186887a914b229445a83590fcd38964428871112a0c2c45048859c4a21ec17f88849c4b0bc417a88e29c43371c1df8877111e0bd435788d09c3b16042bc85fc993b084c1088c9c9c13041c1724e07842a085c1cf838e9bf30eb43e04df78782371e1d18e249b730c2418a88849b57027c94a48dd8a9205fc46e481b900e033440d4da3873248126d0c215042e0ebc1c74d49856e0acc6a44d9b9a7e09546a6481980d201c478a42eb85d620641724d99833a1f8a6cbc00d000603926c6ce0703f10b6e006800305b535de29c80cb0465356622f851b093534a61e18eb69a270b64806407b80f638ba67ac17f09c609c2670c62f1ce128960848f1291d30f0c08381fe80f7289458488e900f630c417e82f11342037c5ce4a2580f630c45128ce105fa2682670c07b1862037c5ce82f1144b14fc1d78bd7144a33844d08b9d0c663134621853101aa01ec61881ef0a8a0ed4468856124e649bc3c280ef060618bc39b82e916aa090c3d3887302ba30243c48a1a99c301ec6188309173928963198c4d188614c403d8c3124de49cc31780ef144923be1e188ee8c6718cc8004cdf89de33761ef8535094523968b8847b10d305dc3178ec68c6718cc4d0807b186223444348b09113a0f0c17e8bd690d3406c4348a1b226a312c27f8cdc90d301ec618901d0a0230247cd8c4a8c67310c03d8c31076e400426b886914363f245ce83930a7a0ebc80d814706ce18cc30a86a30cc6311c29a8297189613fc61d83df094643a43b04633988621a450d807b18620d9c71780c32036051c1db900109ae3f245ce8393023a2394584854b11ba44d41e4817d18961cbc39884ff1c0a38043a88c3b210e3f8435482f10ce618cc62388f58a6a0f7c23248e580f630c47e48b9d1f1a0bc45eb4869988e14f44348fad189521a680d8c430a6a051c03d8c31076e4074604863b8cce0a5a16dc55110960404100407b8c7621a458483bd00f6311c16d89a1188614d42a588d109d6406c717902d1f6a051c0ae8c09173a1e9c33382971896063c7f8877b0e421d6c10d84a316aa0f7c7df850318750b6e16d863b8d62313216dc8691612311c2a58ff110d22c242a5807b07421de47028e0108de23945eb8b9d202a0c145aa407b8a7e286c4348b09074207bc0a386b1189a01ec62185310c762f5c1dc84f920da09c407781771b3a177c337862f05b63e7c81d8e451dae354a31dce9d06aa13e429889a10a8a157c3bc877d1c0a1b940de8077210e03bc098407b90d22c2450d86b1189a15141d081ef028e18ec3bc877d1c0a1b942378bd709f201ec5aa878b18120efc08e83a103de38f401f832502e223d400a82a12181337661d8c4718861aec7e74caf89c6157a434c8d110d231347238bd7195e1de4700905f230e312c18b810f0c4921a61d0853d190a21a40f74caf995e311a66cc54110f932be6578a1b09da158a657d0cd188e312c65784d90a821dec43e4caf8eb6311c8668c4b09b214bc62390cd18961214816901b1812051c653c6670939325e2458191099d322e1db83671f9637e400e4c898a6642e2434c869117242ea5a2c54508dd1be681986f92159296e202896c892b0a841728e23092a0b1a088c2a101b2044480346d989e60d9c5144633889e114436c8632944b2f5c7538c31078e3d0a4efc561136f1de4484ce010b69240e1ca8ef28dcf06f437383c891f338142b248f58e1205c2477c5511d6e002c10148e99c8e2f5a472d08722023e6480648dd876a235e8c481f891ab0e541b388d39c4243d2467c53702ae402a0bac17f02e91be63ae86f88483009c12c805121120902160c2bd05820e3a463c09b011e007a460c7ad1c81134e12f84d2917302dc01f800a914f0814451c38303e1227629d8551075e07bc642905f1d6e080c05b800a91270a848578d8c911300c47218e5f211e344a440c13906361b7c0c2487d8a5e157a43cc04321260fdc2d786a28017002c704461f8016187a312c00b0c4921ce00589b68c43002c310486f80164a9a435c00b2281218e005911690bf002c6bb485b80164a0242bc00b2255213e00591c89097002c78d4847801646ca422c00b23a121060058fb09077002c86d48358016467a417c00b19111876005861c8f1f002c3c7482d80163ad2086c00b0219207600591229033002c83948178016)) (q (ReplayFast.packedGroup 6 0x2430d42c580121e3a159c00910590436004810c842f0024409421580122012109c0091005084600487fa832f002440b401f8012065a00dc0090b19005e004801e8023016c7714009859e0b141098009042209a42f0821704a616042bc8011003617f430082b30ca61944173889307620efc1e18215032a21dc4298303086e10fc2688016858b16042c5867885670b1417782ad1c41085e1598d130a22161c1b1811d0426002410882cf04d2094c2c08579042e0d241a5814702ca198c2fe86010d5e1ab4050881511b2237c3e6890b052e13ac46d85031939161e1d483831b8e144645483630426002410882cf04d2094c2c085790c0202841af885286c7344c41442cf859e0acc45a42ef8566225400482ef05890b3e1e58dc6856f147c10142b380120c0c162421580120d8c45a40e78062238a00bc7ed0d2a236a004c2cf10c20acc10a8da12036161c1d883c3028e0adc00488b10d5a198c6898511116900264308215002e0acc71780090b0e039c1088213059e36841e186ad1a2618cc14a80a3056e143c3b688e71af91db644188de8c67194c2c342cf85660b3c2c3c5871b410b3e43082b3056e084c00d821124420b3c14882950ca64792167c01b056e48847178da11a26084c004801104220b3c14985f90152049c10982110526194417483c48a2314446ab8871113e0e4c1b38e988a231f9417887e0859f38bc6d082151a26084c8f2864f078a3b3c17442b7875e14fc10a85790426162c1088017205a19b445886532182027c14a42b39a26352415982b7116a0b3c41282150ffe1f741b383c90e6a1d7c27c881f21710b3e45a8d4905660adc1628ec7218a1fcc74488fa856f1ab440442b39a922184159883f056e40c431942b7842a1ffc29d8009002e030c0718dab013e0d541b78fad0262203407782b704660f24288872f1c0a38040fd884c856f14ec3b642b3916a0acc6a488610b0215e410982110f960a4c6d592330f76084416782151e221f0c15b87d10ca633523ddc2cf0f751f2e1aa880f106e232c16787cb013e39ba159c2b3101322d467888d08567352443088b5101e085443b87d1042a0acc40447d1859e030c06990310fa120260048211002e368c66442b3842a002400b82b3056a202466a8da381c636ac70483551e66220a404c65310120d54901483f842a20fa3b6c6ad0ed9355e17882c49a9308541db883f9c4222d23e6c3b70f9a0ef41dd883f1c122252689c2151c4133c618582c4921714cc29b890a99db0d7c50547e78b7e09021b1c3630fcd328633a8d86992f05dc8a84c4f8a0a39da5ffc3c3243d2a6e11590d0936f090c7ca46958cea3f2c2738694920308c443546d780aa02d436b48ffa25a488238dc71b040523c68288f6080e701cc14045b38b662ffa471c13702b122c61d792a2914708040ff851f1145229601d8f5a91431cdc74d489d86b61f6244dc3950e5e1cc470286eb0aca069c0f047d58a6e1f52445c15720b120ce2fb883289a7014426948858072313a439c555192d21b66d0889c850f10fc1434865850633b242ec07b15351fd62d487f4905f038441744f784c213da420c55310810126733804890b30e9c439462190761882419c36f223d096e2d1825a90630dbc8a5461d842e187240dc9b71f4d1f66845855e842b08541d687d8842b085410b8587243d0b1643b8df910ee20c41628215042e18a440d483190ee085410882c7075a21da414c2cf0f99206e2c3838e90130024008801b002e08cc64d853311fd201e68990868fff0e4c1ca88068f83141474f476d8aa21ffc2b54587914220cc319876d1c1220242c387c103ba0ec41c182150422389416380c310ca32822c3c5870b0218cc704863f1066084c44a8f311aae042467848098c663824419880910362052404c6331c1220c440482ff105120c63198e091066206e7da8e248fff16042bc82130422027c2828db88f8321841aa881a8edb22841d88383106618cc2c385810426085410b82110eda0b4c442885d0c7e3ed41638d5701861f0443282ff06aa20a44808dab22aa14e43ff8da311611f06471883f0a963e8c807476d906622d44508383106618cc2c385790012006c3e0853f20363ed431686a31062206c359876d1ced20c6436830b10b11f0645083b1106618cc10a821710620d543e08e2510ba202444d8dab22aa14e43f28da311151f061aa88a1070620cc3198217042223c43e08699069621846d588a491e3042c00480171e0920c61d883831066161c2bc8213042a0844407839507921cbc7028e0111e2030c163862d1c4a352472e883091e30ec41198c9b0a6e23c2432c2ff1052326c480485d90ca21b417f885c9943226c64dc53904652286108821304a6387473e48538426084464d825504d63282419c5810af2084c108883304a617f46e383cb04d120ce6e386330796218440dc5810af2480c94a80a30bf518ce3e582cf906622d4167863311950b3e1678da10762084c17e8315103622841e1890110a614c493991d31ce1206e16783af0a7e047400b90c10fb318a43e046cb8a8a1b2c5a242cf823a1f6410882cf10f60474004801701c6206c6674ce78a724524447c543208521ee1d68fc6859f0474004801701ca0b3c419887b05e6223a43dc87105fa21ea167c21504220eb431482ce90671abc4198e21077e) (ReplayFast.packedGroup 6 0x21be17e8bef0fa61de47008b3925150be617c8c2d10c326741848b9885f330b435988610c520eb44ce82f90faf434c71180c3152e1f5c582485189f21ee217cc8510a4e1dec3c286eb0e6e0be40618a350c4d21863598629116230b480d850910fe09bc6af8367142d149e3e9856309f228c217cd20b05fa0be429382ca90bf038400b485b9c8e2f7a42cc52f0a6231ca3d3d01b02c61e9c717485789d62eda42ac18500030d4c0004853933a30b418a8c4a90a314cc2988aac833701bc0cd484f8c56188c00d471b96720c0462542f985f22d6c17e8b3e85f30c3c17c8bde8c4f2a8c17e8a7a8c3f187c599830d16e1187e18983051775149e1138bc683ff0eac15081650c4e0dbc11391c31c3e187c1a4410d87860a841d586c10e3607fc08685810a4e081238dc18702ba1c6a426c39903c5212e33d8b391b0d1b061d5923c8adf1b042b7484182c6038451e483b815e095a24cc2271bf50f3e29e8498853f0f3c14f46d7879e1b5a000c3cf00011ad61e786b48adf0f3c2b746c1879e1b0235cc3cf0d71209e3bb82e888df11bc5e9482188aa46d20cdc1130335204e1508e5a82431f5c09092728ffb13b45f947f795d2202c59547ed8bca086c1af90088fd3406c0048e2e856f4694709900502ca148406c8581056e0e240a285868f4f03643e3474f8cc640f2302c3c10aae2d7410244a186ce1f6222fd1e90dd61dec7f843d5a102431a096c09f02590f4e26b8848879f181422f88130a860f3c29983d507a6416c79f84d70dee1ebc41d90cd1082403484391df217e18bc25046058fd2204c2a183cf0a660f541e984f91e7d1286077817708cb19bc424445f9026150c1e7853307aa0f4c82d8f3f0e621ebc45b8395076e4a2c34383c8885f119437743d18912446a1e7c3d1085e1d3c48684f30ffa18144288827203640b40a388ad0cce1e9c1e783d508be1282302c3d1085e209c3a7890d09e6136c3fe8913203606340b1815d0af11476061814703d9081e2aa8217040d0f461e8874f09d620821e8c74f0fee1d3c41d87a70e9e181440883cf07a2406c717905f02ba147482680b7002e01b46b4451d8a86135c42083bd0a3a1fb40bb87af0dee42fc80690870cde18bc0778849a0824352302c74f075e14fc26b83cf07a238bc8168405109221047c384890c0a35a2424c543077a14743f681770f5e43dc26848478b9a20d642285fc90232044867883503d921162d285a31161210e207896c8fef13e43fb484189d6212241fc0a1026520ee27084eb120d201635386a90cde18bc40247f789d61fda415c55501f6080441588a69023011c79d8ed511611d3e40988112036150c0a388bf079e0f543a748398aaa20b241bc40f207520d684988b08eaf0e443338757079120be2aa8317078238bc80d8009040520b629f81090402229c82f882b81aa085a414c48b032205847934825a03638bc06a905f0f8d204e21788cc8f4f10bc3d3890d0a6a23f2406c0fb11451e9e29787a681f7040407d801683ff0f0c08681fe8e9f14bc3a7849a8f4f14c447945ab875e14fc43c81ed008e42641fb85ab11611d3e3ad8e808e3f054c38f46918bc61a4222fc3d507a61d3a217c6b1085d004e22f8013093510be45b842f11791d5e3ab849e8e3f199c24f456b842e3c8224cc3ab1ca203640f780e10f4d117629d856a885f10bc22e853b1d3d10be24c871f085e1ab4488471f8d5a10bc40684ef11d9126622e842f101a0f3c1ea83d30d5a244442a85350a961c7c37487590932198c409882b23d2419c4598887009235b2409c3cf0a6a0f541e9871f0eb2446424d480182ee28923a7c54b0e3d11763a7845c8ecf19ec6c3474f89ae14043b388c487e30fc41f780031bf9117626b842f0d5a21744008813122110be2178535117d10be1e983d5085e152c38f874f0fda1ebc22e900c9013019c054442f885e204441c886d07860bfc44847c782ba161a217c7c7101a210c32083cf07a235ac6ba842f24351f1e40488251c8e0bfc3e34825901a3e3432083cf07a235ac6ba842f1afe178c17f8898903f14ec41148178a7a0eac728800903dd20364068ef08ecf0edc3b348158cce233a409c3cf07aa14dc0a88e0d2375203640683b709fe135c462876787aa0f4433a8fcb0a8e1d9a1f6c40512da456c8b884890916194491b836307da0aca35fc6bf23ed11963aa8464901f3f3487a480d8d6222da404c3cf07a6452429c8e9688bb0f3c1e9864508b91bf61b3801c8a3b0f541e9851d0dfa07e2403c51301de07ec7d286fb0cde1ed48e78805880a1c648cc4513880a239224fc49f0a26128a115c22b0bea0a6a401c10d040d1ffe7028e01100d1fee3e987f39c7e3c6a3f6c3d307aa1afa14fc20d055e0a7a3f2c53b0d451f860ae876c894f017c20b84a71dbe425a3eec03f241e05b23e9c53125611f4668387cd8f9a1f444e28157144d1f460a7815315511f365428a0d02a2305a3e5c12723411f0e13f88a484db09b41114009801222e216dc00905b51eee00488c68f4f0024477478f80121f4a3b6c0090f4d002e004800a8c3f002430f46258012189234ac00910b1188600486208c670024437461b8012217a2c6c00910b5162e00488568b0f002442745818012212a2bcc009108d14460048844886f00244204363801220ea177c00910690b9e004882e859f))) (q (q (ReplayFast.packedGroup 6 0x29d626b9259031a0fb2303c40521f6190453a8543076e42e42ef87790c5e3804752847b100a1a8c08a850320a20ddc46c8e571ac6356c18786071a9929d626b83ed031a188a524c8d91ab928ee00c90fb14763bac2b1877b0dd62ff45478a3d9e36067c0ab8c5694773d0c8698019121a289e2b1877b0dd608dc540914905fa2f12486d0fb09ea150c2b0877b0dd60bf45f28a751e362f0a430c50310c1131e263890c941b35d46bf8419084235ac01e8c92941300f476a49c588d212da4c7c9a7131e23ec4a649bb926a47a44c449179376202c4c0491592fa202c4d749139226245420c8faa922b35e42138c90922735a46b78421191d2446244840509a21e648ad490da1f6243427485430ac21de43bd86eb21962c745879149149924362a185610ef2432c5248af30ff62c5a485c5431c5a428a483cfb3007a445247ec915126e24a40a7898e91f70ed417048f389ae21844d648ef86ce2652476c37711b2357a475c3ab03dd239e2a2909e91b71eb426a47c7831e06242f0462391b20ddc6ae45738c4615cc45842ef8f8e0bba46cc8db11b12186202886091c713ac5ee440b8816111a46dc36706b6282246cca1106c22ff22f0c4ed1c5d07ce191857d1ddd00662d580190ab2228c2f084d7135a23440f987a724e226b426b8405106e12243368845088107ce29f866903e6000c8a2840b011e236433c45e180324acc46d85e111bf42e43c2873711bd178681685e091bf482c4c345e191b6006495990b90efa1b141db85df0ab2228c331862f03ba24841b386970bc2191c94c885c91b700644ca41f38756059413181f291b315c42e683f7088d234627584f91251233e06c88ce90070f0c40148cf81c2085a060c523018122d615088b4917f1eb445f48cd807207b2465c171002e03640f648c78f2222fa462ced7109122fe4b684d509ae22f63378f3891731e4426a48b781c208a416548b5875645da43fc7d324c242e2046c36f044e0234815485f8f0a1cdc1704821831e21fa378ceeb080a22a20f9c1f309db036442f44a38c52388a00cc4a30de2006445a88b7234a0ef42a2855909da49442af8d9d0bbe09c407787790cde18bc0bb903b1dae2082276c4d7104213b245ac8b5116f14bc2988c3c916b154c1de85450ab22294459855f1b3a09c43bc866f02ee432c76b84d49167154c26b90cb09db1de495840198de2128c1de855909da469492c8e331b3a177c138906d0cde18bc0bb80ef2076103c20280a9003113b671984ec906f154c4b68ec9099513b61de855924b222942768d9d0bbe09c483687790cde18bc0bb80ef0aa640ec76b90ca8de340b436083ab0946151445a88b30a5a14bc29886f103de306c06c815d07220d6c90580170f6e1cbc0c7862f1c0a380484390bf01de19bc41b48b3894622d436083bd203638bc0ae80d9002e063c20788a909ae49446ce88b30bbd20862a9854521961ea4290848b081e208245ac6c1077a38cc80d8e2f02ba036400b818f081e22a426b8d9d0bbe41b4459c66f0c5e03bc81d48a989a219bc7d280ef22e122961d5852109161bc40f780e102e1128e45284a315fa22a418a830f05fa2b7c03d8ac1115b089c43d48a995fa27542c390b90f0a1cdc9058aee914b128c3fb85550ab214fc910848b032208043c884d50cae228e70a88b091330e2c8d383fe89db150c3e9855f18ae13b450f44a38ab2128c32086b2912b13ac58745878a5e14c458e44a38b0e225444c902d0d822bd457d8af70a624ac4275877b1e721d6c337901b1c5e18a40a3815d01b222c400b866309460f7c579889f8a06451244cc587112a40b45784895912a482c39a875f11d61f4c58e48958a862c3c586852f09d6199c7f8901b0ef6051c3ad84a307be2c2c2818d7c9127063c7df48919ffe0b143cb4887a00639ac1df86c10542406c717921f02ba07040e78ffb01b2005c441c40f09a121fe0c4801690ef14c44a78917129a15fc2768e6c90e3102c22141d7831205740eb486f8a06005c3dd902290c33b040c7915a9043005c06c86f08fef20a48d285790f8f0acc0c9821707fe20822c3c6c120960e24826818d021e161c3e390168e3704343588c490e3611bc4ce8a970a8641145cc471b821a1ac4624810d0fee0efc2378e470e351fde08686b108de3124357867b152e14cc6c38c4b10162ce238dc54305422a5c29987f70ac1187e3de8fb9069d149e1138e1f05961a64890446f8e360434237899d0d5e0e8c29390150c3d02e686080b9071e214e19d8f7b11621f5e2ba922e8e370434237905f2036057429f8e3d01b2005c357899d0a4e0efc1508fbb058a46b2293c67b0e36361a237c10d0d5e11bc4ce8c4b061a2e62237c10d0fae26743588c4908de0efc15085270fef1de472d8b0488df150c3fb846f1c0a1de429347f7963e14c43fb47d78a7e04341e08f2920be0b3a3abc26f18f228ea167c5571ebe0b3a086c10d0d5a214a313c4ef0abb199c34b42f9855218ca086c10d189109161ac84f302a61d5a0ffc53109d20f7c2ae90ab0685043661688610d6630b417c810d0c520eb44ce87d705fa189c6738bee821b267443788590c720eb43148e2301b222c443d85b100820a8408685430ac21de47028e01160a49cc72d85651cba03bc1c4817703fe3d5c4db8245002e18840ae8659028907fe31c81ff2021) (ReplayFast.packedGroup 6 0x8a48c1422b80321abc00c839f05de0f341e083b1045603bc88e923900d21fa451d80170d3e1a6476a80bf097236146b58d7d21f611fc24888e715cd08ae00c82ef073e0f341e083b1235a1f6c73d901b013220840e384551afa43541158ce08b87122433c44c78aa61c64553806b00d227f451e85c3098d2a9e38c8aa71d82175c51e4b458f7a387a307c60f23792cfe113861e8e33391438c4b39955211ec43c878d0b96111257ac55308f61eb474384d49553101478a4aa79cae131a38cc4c70b9e0a6223cc55308f611e438c84531fe5131e14c84c7052128f614c82910b523c9251dc3ff0f1d0c5e75582c685df00643578a3d00320dc42ac83170a1e0f2c1cf82ef0122027414486251d563a4416342ef80320dc42ac83170a1e28f41778125239a04941b885590a1e10142a983cb04a60e7c10181910c4a010c2228e690be217dc553838f147648fa553c253054a006c51dc4bf119f354451d8d8285df0dac1b883cb0aa62a1410182ef119e02740924a85a472488251ec01906e2156418b850f06d60e7c28a91ad013a10d451e8a5b8aa611e422a91fe947b2294513c55308f63c5430781ef1d5a3fcc26a431780321abc18b49118f2a365c51346bd884a38ea312c55304060644159431780320f2c1b886bd062e244400c83710d7a0e7c28a84051e2a21e47144317873e155418b82030322296c18b8125016e18940219156922343ac4888a3c94eb122c1ff85bc94b702741448899042e02dc1634a558d063552177c553040606441774a3da1d6296a51dc415080a3d046ba46bd9afa13e435e46079c72181c16442619b1209846a94a27a41e065248fcd7d1ad6342c48f8c9293fb01ac030829893770a841cf8fc31c71263e18b8018921711cc6cc48df85423eec055803b230517fe2d485fe88ff11fc36584e9117b202c58d47df8fbe379c3238dec8fbf19143248de88d7b15643ef83010d7922ce6cb91908fbf280427489fc8f9f346c65a81a31a691e36307863e84b3455c6be8d511926350c12c89e48e93103c1ff47478b9615f421b46a5a47244740b845eb859a16b416345958aa616541c745bd8cbe0e3a2cac65f0996133c2078e5488ff150c2b087791c0a2d144058b268247140c52d412183220c8a00cc8bd1e86048c00c847f0c5202140d083a521f6048428181d1038e073402487df0d4a237c8c7906b1a16349c6b58d751afe04dc20c8747121504867a1847f02421f3c7758d7c8adb0da44ac447f8032048c7a1812124b222cc32082ad094a02142028629082a35f46c08d75087610fc6b58d7f0b2a16f41fd87450e9211fc3c6856d0bd63d5412991788243048445ec12300323d0c1d284a310f6089c1188e8b0c7240421b1c395125d048609183631e86154c00c812124be0e940428629117a140c0e381d1039a1f7c46f86a5231e22fa352c40f0d49237e825904d0712099c1a448bd8c52021426b925f0ab2143c21f83b7227a177a1b1c3631e8622f43e7c12304c600642a98085080a026c3dd808f0c520ffc22a87cf08f122f609089ad1af90d8e00c812124be234445e8f4311be048c2a984051c821c6429084890c5211dc955866b06c5237e00c812311670e9404280af0c52089c8af80371d411f7e1d290e480930fbc2d780488d4b02ac3ef803721b904864598123074a237c4c786a50a66048443d84a3044e030c1db90650465263e46f86a50a66048418a8b08921b145c7f848f39642202c57248df9e86434c459c6a5072a0bf42998bcf111e4272454c217202d21fe2758a2e8d4b0064459887f0ef2381445484051e861a945228b4514e122a600c81231e8622a446f8365115a296246fcf2f061e231c52c836f1ab9231e2ac81429167006472388a985fa29c243fc01921f64ac2434c4eb0fb1218629981208f5314cc2978aa08e83055c48146f18a861d02263c5a90bf50fb61508bfe845714cc2988aa682e713d44d141239e86006487d83ed024605cc20286a50a8608ac2af87790ef61e1470086eb0e6e263c4dd83b7100a482c281898d126223f4766422b8aa6135c468927111e621a4454417391be048e00c83ed21f63d0c09184050d4a05cc11585430abe1de43bd8e050dd6131a115c40521f6154c1db85df0c5e46647608ea508f614a403488c682e700647a18123080a1a941f6817304551a961d686290c7221ec711847b0c0f0104745422ba4b2225426b855310c221a4378417389ae43ec2028543076e20143da86fb0ebe21fc35288e4824700641f683ad1e8618a487d8553045605cc77585630ef21dec70286eb0246131e2638a3d148e440453944c795e244045e04173845600641d68f430c52154c2638a27024718e443d8e2300823a2c07282e9002a115452a81730902048c261819d04fa074a263c22b00320fb41d68f430c52154c26b890d0c7221ec71180411d160394174801508aa29540b98481098e0752115c5590a1e35f492c8f430c520eb42ac801907da143c6be89d521f622cc29086a3091219b495887790a8a2434939863910f6388c0778d9700821ea417480a9081a3bbc1bb822a87db3d0c00c860711be28ec0c6850307d928ee0b788fd11db0ddc46c8d0691bf00644d688df134e262449a8f6d23d1237e4d690fb11bd181e7a190d3075a18a400c8a3b0c0e29d447685030c4523b61f6818d11d9)) (q (ReplayFast.packedGroup 6 0x23e01d80390f7a4702006c00d22ea026c0538261001a00640a190cd0246140c202808f04d23d9c220408f873e0f2c1b6808e8247257c297825881370034053860306464acc48a85e91afd023e1ee808f0136071453a812284c3050c28184050aa600347428261230a132a130c529233109664b1895312be24f431884eb1b5902fe01183bd017d050e0069175001a029c2ac88d1053209842878259087e050a12cc0a7001a096414c42619aa6098412f82550c0632546a284052476018423c429992be14bc14c41439cfa48ec030806302850c8e4b1895312ba0b46298880a858346e43f4429992c6254c78681f38c623d120caca330bfe34f205fc8e70045024602781a31ee500b62e9878c8047253c4058940801b06540168553001a01ac1718e451d8100360ca802d0032029c00680611d223aac70f8023014a43ac3528405082a046c05f839f233648e488e82532332423446588fd1b0e342468087391a09008e00c802d032a3a440308eab1c3e0e7c0f9919b0aa648e4053802305a23b042be862f06460b0495989ad0762177a011c11b017e00641cf840d08fd00360118299012217c4006447f8aa6466c427869f245100360ca802d080a154c91c911d00460064168800d10de065401680ef0046029c00c92b311a238ac1d8906d0a8611fc4a042d1873e466c75e8ec0812306540168023098d00b6016809105a2391423d4091814e024225cce6121860b2218bc8450bf502466758d5105aa25e2016c02d062e024223fc87712950c5e8a385d700b10246011802d053217c402cc4050aa6451c55487ad0f1900b62a9802300320e7c1e6802d207e3c543d6860f08f500b651e83168047065400c839f00460a24016806103e500b60118283005a00641b58371032a11fc0a180910032029c7298405082a094c5548f2911fa016223fce7b0971008e00c8371032a029c1cf80230b2a11fc035827d03e511fe1b8836b0d4a101420a8a85239a23f463f8d09198a3ba468240238046050c23f405999ca342402c8d04804700641cf80a704a606541b8836b005a11fc2028415228e1eb47438d87144e3ab448888fd18fe342466285c50046182a23fc01906e21652120c5c7048100b600c819504a6029c1e3911d045211fc1418037007a35446678d6b1a8633ac16a802c88ff00641b881950f2a44740a1801906e206543ca8229223a029c15690df1afa324c6a18af51c8a103426082951aa217ec6c385c70b1e09020cac01907820e7c1e6898f00320f043128019073e15541e082030322469c2e190cd04a608a423f82c7007e010c90f923f0afa12fc0ca8e57119d170e2aa80190782080c0c890cd014e2264417925f0b86027414790df0c0e130c6be45c3814e0064417925f219a15541e082030322226401091a706d6094c2e182851c8a395c2db8607082a182e0b788fd18fe3a346844607941a24522e1c019219a15541e082030322226411482a504a60a542ca85f10c7e233a2cac0a70ab24a3a28ac2c7059202ec34f852a862f1c6423d42ef8b82100c76d84d284f7170c268425d9042048a0f9ce73062d070e152860a83130cb4433411786e20a62053c019014e070c13d8117073e40542a9900305420efc2de921f110e097434f852b08da1f8c88681f3031222e213dc39f202a3a9c3cb85d722f646b212ec2a1073e181a0e1c019014e070c2028e471cd60efc150921f04ba14a4244865f21de18ac288919684bb154c13d81171caa135432e879904ba1f8a0e1c019014e391c73583bf05420e7c2ac81c31bfe43bc19f88df218606520e1c39f077e0a841c7850f038509ee2a98ea70f2e18f49188ef509a9097672a876f09a9070e2a985950b7a19740a08679081a13320cac5590a1e247a08fcd5304ba357a055c38d028a0ffa053c195023e02ac00c81c3014e01842028553073e433404d85031d223aac8cd8ec1058e3f04846836d1c4e13441c488850d320d32053c11f038601840ca8019073e1f2c053923b223a00e416582c713ca0e3434c83508387065408f90130156105420281c304b3324c12f8d50838712946ba81c31aa1047e00c86af003202ac202819508f2140c08f814300c6468428a4143880a2bd208fc39f023e10143d68553167102ae0ca80190d5e180c2a980ab05de050c3c183dd024a324c6bf827b1d5610840368d7482870064357819501560bbc1cf85590782433409289e50286189489891750086143c12c49e5878243341bc83cc8f073d743c1806b1d811a362ba868c912f191c6c147e9a2e6081a055c019073e06548d680af0a2a00dc055800d00c6019c78a9171112e47fa177d18f219a02ba13dcb3b16c6380c56241438c0615646ae8d7f192609ec0a1422b8d0a361a0a1c9e5028506560ca86af003106561158019073e0bbc1e683c107620e2c1c491550fd227f47179239080a154c0928061014a3b040ca862f1d0e134487d84d70bbd27f691c911d016e3aac43792211b2d1fa600c82ef073e0f341c5838922aa1fa411547f59d5a406a3f4c4050a2a46b43d68a5b08fe0294513422b80320bbc11586af00320e7c1e683c107160e248aa84c700c2466c7558699058e1fd4946422b80321abc00c839f05de0f348d68077045633ac57a83f9207e354416a8bcf17ae2f343e985e309ea1dfc3a6842c897302a40338af488ff) (ReplayFast.packedGroup 6 0xefc10390fd08563ed42b7837906d601ec569830715810de600c82070ab214fc80d905f077e43f41bc8ead02e2122c08585531dce14ac05182830a1e0ba423484cc8e5b06f403b81308adf00641df820721fa0d5427c901b028e151429880190abe1df437281bd00ee3b9a215c019077e081c87e810b0c723c648a3813105d22194794419d833a0b72103c019040e29142a182df07aa2b4a16fc543077e0e7c15090610ede2bba103c2070ade00641df872d0e9e1de43bf8e051c021d348438e5d01de0b7c42e84f905ba451c1fc8a9508562a42103c20700311dbe8ee82eb822643bc3158e172206084408182ea840f0efc08e82d30e9e1de43bd8e5b0dd60a848338875040e2e5a3a7c545218d1cb62a28e5b0ef2431a2b7c0190ade0efc085863920ae04bc098871f806e03aa2b7c3bf054240a21eec5310ebe1cb47fa40bf9e1e18b2011ced7208100660118bcf0ade006495980230ade003400c82f30a5e2eba00cc0230ade003405f8927003221fc4f883dd138e330430289d287bb150c82240bf8e3e02fc2b78023003213e41dd85df07ba330441788f28e3f008c2b7800d017e13e41dd85430abe177c3bd83dd0c621bac5da9039156115be0118bcf0032008c2b7852f187915be8538b01142a13e42b74693a4ee0f4a2cac40505b90b5e6c182d71aa1085612c80a8840b154c16e90cb081a122410a402380461a7c10243d9a0ce2e72102c8c70047008c05fc6af0031008e20285310a8615843bc82dd040a275429884050a8615843bc82dd0f06008c00680bf0b2a2bb2102c783001a081427c869285bb3804702855305ba477c1ec90be8b2b14c42ca830d159d16562a185610ef238142a982dd0e76477c1ecc529192d02fe2988783001a10141dd880b017a39c4337862f017e1b2c1798adc817f150c2b087791c0a02fc01180ef07b2477a102c5310a8615843bd86eb0f06003400c882f0f1a1c7c10285950e9e0c343b7478d8f06003400c882f01d214c4405800d134229bc66747838a62150c2b08779067a00648538adf0a8615843bc833d214e202c584476f94c21f545be4205840a24ba3a7c74f01960334530474fa0ea24ba38fc98514fe41245c146ab8776273234fc4f909ea3ff2349c69309d62802349c4eb14720bd44f9468b834a1f12177c05305dd19e6299889a8647168444442998646047414c465f874a3f7a32ec4d919b11816853860484db165c136462580ca1faa251c3ad0945184e006871a8c1f01843e5460d876a36320dfc1bf0fdd0b9e16182e689ef108c27b415980620562305c1a10d15181e1d686290d45174e1d983b515c901668a380590ba623021f2c3e50abd17fe006896e8b8b0e4c250c4f909410f4e2a287af0dee1dec85f900d23be421c2af866f0c5e05dc07783d2867b0ef419e456f8776156405e85df20da15bc13845898aa6236a2b7c62f01de05dc33785c2867b10142a98e051c0207ec0fc80ef02ee451c3d6862f0d561352160c3910f6d00661608bed00310b66299853114ed006619e8019076a0b6200cc2c100322b7a19ecbcb05830b0400c833d0b0e13e43ff8588867b0cf416085430ac20bc43bc856f0ffe00642a185610f0a1cdc3be86c524de18bc2ac84f906ce1bf45228ad30c52228c3a786548adf150c2b087850e6e202c37e885c867b38cc19e85430ac20f963ff877887c70f941f1856e83db228c06f8f0103d916ee32788b0898f0e5c1b0866702a61c7c3498697066206f410d803507c60f7c2dd84ba867b006457e42c1898e0b0400c833d139d170e42491470a1d0cf61d982d98a8a15843bc8e0503f205dc93980ef0ab2154c93786f1117e18bc33788c4858300642a18a1f13a2154c29883bb1ce21584473862f0ef203bc8a38525067a432a103c5450a6215843bd86eb0ef238143ea90f501a20dfc47381f902f21b5a0a1c2d924dd00660a18019040e00341db82c112ca24741c985c2840f155441689f909f21ee453841438286081c00c44c78a6214bc5174207801a0b040dac2f112d1050e0848555105a00641038143036a0bc45324207821215544168019028606d426386290766170c17b8391150229648af82272162037406b8206898f0bfc42e41b587660e542e14143938214cc937862f05ae0b6423d8e4519ed00665e580190582265200cc555105a050c00c84f90ac61dec37581f71851050e00c8a1f13de14c42a185610ef61bac83389c310720b044914019942230a400c84c7151e171492c85630efa1b945129259003204240bb8193028630ac0a881b48b8b14c44058c3083ef07dc54745c389f20d9c306459593d2419c4de44c79f6a00620dac1b7036a0d5446c836900ee3f4c5a6447f825e04cc08280ac88f3084409740c18aaa20a406080db01aa03ec10b8200818315544148479101a085c07d80c088f30e9c0b481ea858300341608b9105e62f2a160c00d05810f764da863112fd0c8e1918be3061a2de2191c30105e62e9a160c30905fa2dda102d06712c90306102838b0182229a14cc31512ea0c245c1423b84b22022022c23b008a01040f64261801a0ebc29f88ff03e1096601b88cc8287391472b863708f5048e3098212814f0efc150884312da242c470400d801a006409180a7256614344a241239c8e003208bc0a50bf2045a04dd0130581003600c86af0019))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35fc2ee85d10b9e16dc2e685cb1aa235d46c382d700be08fc388867520dd17761d685fb1ec218ac3f2425b875a0a8425c825b0bba35ac2f18d7f0c06161479285fb0ba2173c31182e91aea387c745841b2382324a2c2c3ad0c85096e08581311426188c2c2921b0c0617ec147825a8b0b18f42c2847a8c8718ac54d45dd943a0c5449245858bba0ba2284cced0d1d0c4628489dd062227ea284c2ff05f6278a0cdc3c10335116600c80f90e9e30fa16fc01905be21643578e330ea61ed43af8fa685bf116416f850888b3150c07c8019187e11643bc8e010ec616143578675230e315c25a909b17b5126e24d86e88b8b26640648b94854f0a9c00b45858cf22c02284c01901f230fa15dc03f0575126e3b18e1888cf23641bb8d2488b315046574299853226aa081c10318c1113e1bf909c840b24dc833897083db0d844c441038cce489a07cc0f9078e14c400c844f01f214c416f810283670e341c3834c820706cc07c80190a6211640818b988367081407c853100320b7c4ce81ed1f6a14c4625926f101618bc5e987bf152e06cc58241ed878e156431483670eae11840f68a9688b31cd43af869a840b03e41e3853100320814227c11d021a0b3e33a86f0840b03e4298801905be0b3c4ce853110a2081454483931f6a2e3a16fc4e30cea3ce2167c531072208120bcc96b20ce24d207cc01901f205e408684e30ab214246be419b8a7e417c167901a82f303e40bc80190e9e11ba0bdc07b0afe25e20bcc0f905be05e40cd817b14ca1abc1a1c30d10b9066e298854309c6157c3bd89330dd6419c4b8875b0dd6138c298848502a21f5482d8459093505ee298854309c60d0c2af417982f2391c0bc82df0d5e05ec2a184e30a62156c3bc8e010ef61bac0cd858482f714c40bd854309c614c42ad87791c02393c233417b8a86138c2ad87791c021dec375844f02f643d448b458590ba202c538444f9276202c49743438ef238043bd86eb03350b7e00c871a82f3006438d85310a86138c2af877b0dd619e40bc419ba13a05ee1bf8fca82f31a2c4a280cb0faa2c0a07cc19b02f614c400c854301f21c7c03d817909c6156c3bc8e01089d05e642d85430a6215642bf87b50ebe16142ad40f9833605ec8538543003201ec86387790ef61df470287510dca1d3c298880b0742047400c8bd31d3a0d547da8b050a62202c84391df11862e6402a81790c2e38bc80d80c3028e118c1a184f908a206f407c80290d721b520cdc19b05be05ec85384e30a8214c42af87791c0230c4227c57f1c8e2f2a0cdc2df02f614c400c8543089e319455183d50ac2202c5d1877b17be1bac1e1810711d20a847d082e503363042227d0a705bf00642a1817b0a62113c33c8afd0a6219e43458b0907aa202c56982df15bd113e616854309f22c14298855f0ef238041de906d201a312c54b80ef0c5e202c1ea8bd31d4e2e621f1c1071cf223a20c0d05f0fe905ee2e28e470032190c3578543185a14c427c855f0ef2380433c867508ce20f4298801909f2157c3bd875b0ef21d8c2ac901b0a1216ac58781471ada121425a90330cca3cfc259818102f6113c22885c107c5171600c876f0cf617123b7c53100321abc2a184f90abe1de4700876f16221ffc5ef476f8cf2461c570474f8cf6328217cc10505f1190e32180190e9e1dbc298854309f2157c3bd86eb0ef2380408383c3185a07dc8f98e4a8edf429c3a7c0190d5e1c7e2988c2d0cf22bf2345ca450cf30ef467a46438a62006432185310032150c27c855f0ef21dec70086eb0d5e30b48c38fcb06fe43d45ee46438a8613e42af87791c0229c48c38a968b8b32848538c2c894319d405e4019803200bc50a446987260e445c541b3872a14cc2a283b50366157c3ec868b04e101ce085863908f63b6403982e880330064723802f160213e42ac871f0ac510ae3218562805f0064723802e840b150c1db84a0805f00bc10289ce85f3022c0984261a3164882102c5450a62156438f8560834b1a646c2402f8fa608140d2830d005e003433c8ad2834b069433c8b08840b19e40178944834b1f4c017800d0a620694357820515fa0c245694205928e150c49f83b70b89069601781a50ef2381470090bf0cde403431791df02ee14fc0068b5d0032156413082050f920be2102c2051dae0b72103c0cd14c906963e9802f001a1dec37581a50d5e10aa0d2c02f001a1abc234402f805e14c434d402f805e081c7a1402f8e9e00bc0d280190f0a1cdc1db878915de042c2a986391fd23c6481b84550d291d3e103802f15f9040e1c983671d7503f607e8103002d00be2a285310cf200ba38fc56f0ef119e63bc85590adf380485f866f201a18bc70291df02ee421c07788c505b906ce1ca81b30cf241a437481ad11f106ce6f983950cf206cc834442ba4aa0d9c21541a5840e3d0c0d280190216154c7f4812f0262115438f44698ef61bac27c81f706ce11a20d2c56f0032081c0d2874f115a41946ae474f840e15bc52441a58032081c2b784a3018615142988d5d005e1de43bd8e050dd6477c0d281df06ce2a3a2b7c20700320dec1bb810b0c72021414182e888d31514298855f0ef61e14375873703ee007475d839314c910ae27c85430a62157c3bd87850dd61cdc92a83b7079211841c98a3e86f300dc056435d8d1e0d7450542078032) (ReplayFast.packedGroup 6 0x147c04382108a3f035c131882122ea1c4410842fb97aa0bec5a9415f875a1a6489b834b069a0b0c0af82a3002e131e04387aa8163008c1d686b3013a02c415083bf202a042c3cb88e100ca04c2058cc4d00461acc05890a701863ed45ea8b07201e1ebc3758c0715323e3c62240b180460eb4359809d098e1acc04e851f00463d2c1b882cb075a0b3441f8133075a024c04380b1038a3bf435185210155147e30a851e8b17027c8f5451f989a02743598bd5107e429c8188b070c62403c3d982fb0d8e17f45b044c7a02a042c3ca431b8f46189a15cd04d04c603ea080c5810a42147c10182010712040407d861b02890a767da80228433024c2c040239736008c3578c2f05720c6c0d09129076e131c14e821886370ae404e92490ea90ae615c8c2e830b074c04f8c6c827304e41de854b0b6a1a9c0c2867106361b7a2aec3bd0cea05d215cc2b9225215722b7c58b20351576889839307921cbc5838e011f9615bc62443038a6e1d0210cc0230d5e086415cc1a1185e19e4620421980461abc5cd8c07185e0c0c011837714320d6455a816f072e2a64622866709e647a415c8d2b1a2a1bb45a980770a1e1c8c2fc82190661131e54c90c518810f9e0b78ab51a0d0c0e5cd8023180e44a450c855d023a0f9c1818c2e87cf190461783b7160e0e5c1e487330d8a1b94398875b0e421cbc7008e0523be42fc622817d0ce6199c0a984f3048a0c4426383310dce00d421383e68abb20e43aa44fb8a961ba43768e05067a1b948438c5501de13ec396402380463132194cd9f1e690c46279855c853b03043aa40238046429c35940239736008c35f86b30746405414e42b98cce055c8f48e3504350aae1558f371be9008e5cd8b0706221afc011878b053b0c1c5a9402386221afc50c83bf0046301c36a8397077a310454c861720ce034c89a86e90dde1bb46248e011cb60b7438b86c5201a0a7420282b90c8e1c9c61c832909f61a5a011ce2f0186417c80d853f14320ef46208617226a31249108ead188a14d42a5810b0aa6462c226863b0d4e4034337862f004640ea36ac361180d18ee3d7875108c50c461888c2e88cf234c63a4155826e055436b43d18cd20f420a5c14b10a90c46626830b173501161d7853f1fde011200ec6790c761e0c04e8bd50f96119c4648ecd0622051c06186d5225e00723e5c8ab242a00723e2d0d7054a19a43f847839f6a2a6231dc325242a027433c8fb50f8a2a6429c8b0724922c1c31d80930f0518ee88785ef0c751f1654c88c9003a2f523dfc6751f2e461a31dcb290c762c9233ccb9b013a1acc3df87cb0cf22c1c89f87558cf646ac6c34679813a1f140698c070752419c3748e0523be421c02a86ed0eba1bbc3aa8e01076a14e41c9809d218a42fc7e5912f0f7246ac340809f053a0ac472d8c45071219e441887e318711f2e5cd8325242a1f2c3f587e90606297a3f5ca990a7e0ebc0f78e2f1f7a1f823f4c53f075e07bc71787e1010e3faa3dfc7bf17a91f8e41985f90a0644123e5c3b721891f1654c902d180d1efe1788b9a8f73380439390bf0ce22202094c783021203740498128825b0a8409647ab820a04a20f5c0df075607ac0ae86c10ff204a4151879d820a005a3cac2a11c460b1c8f581288f1b042c23a4783a15228941c58187031616041088fd48edf08440944739881e0b72005c00b03b1141e28381d887c73e3c7e6888a825b23a41e18107030e062c1f1821102591c7e04380168e23041491646f182be059c00b46d5844e0dbc5a242a385463f5235fcb9b05ea2f52091c3a907120e2c1a6869902451aae1c5838906de45521a7c50323a9083e1a7869921b90836106820f0e4d1a6e1de86aa8d2318c41ef8dca8d17101475288228cf30f7c277911111e91996512810910323c642ea8f1484ff3f2c3d5827e89cb16d433a84e50f621b1434845fd8bc6192a2f2c10520690cd673582a1077e487c717905f203604f419a889109d9177633a89f48b0b19d4501451586ca0072233c7ff0dd1007629c83b719360344063801d12061cbc7028e0101ef461c07b41f1874e43640b0876d03e10c8624286be813b2864356809c84ff136c8fa409d94321ac404e8a1b04fe2842188c539146909fe18589ec81ef477c843813701ee215204ec09d14350396084812e813b02740728a1084b713fc8ab40e585fe27e204eca1b1422027418a8920813b286c7e4825b0a760c8440f871b013a17ac07285fd0b9a3282072c25b0642207c04e825305a6105429d854f1cee10cc07286991aea09fc3ce82851aa109fe6c28d5d0d021d9a04ec09d062217946bf409d9c8e0a841d6853b0a9e39dc2ee80e50d3209fc04e8435080e213c233910706ed119e13e83771cc60c7c3ee8350813b111404e82890a2909fe13f843521ae0a6c0b782c311b2049447e8d0684ff094c20a8445013a1454113827f033219ec46c866508cd145615083ad1cc647fc74587ad0a2903962c283ad0d4643447118227045219b407280bb1ce919966ad8d4d0e72361a268c4cd09a212243cc91b68643096c40f853b0c861994315869902160be4097867b2022084419085108ccb0a841d686a3059245942d8866902161444808464381463b9a31ec33922c917ae1d6862b0b4a1a8a2eec3ad238a21e42f5431192320c544f1425b84b6284c18882530bc6)) (q (ReplayFast.packedGroup 6 0xea413182d905cb18a42fe82eb07fe0b3216cc2f115a50ade006924c853f02f457e429d89d62b62137c5330a5e29320fcc3b90aed076e299852f156d0656816801882cf3fc43bc877b1c0a1bac8ef908700aa052a0aac3b50a6615142758ff124a209c43bd80550dd6052a09cc107177d048e29983b50a8a1de43bd8e050dd615940fd8df302aa28d2005c16701fe002a08fc50303b5041e08380bd02722b7c08f84e109d62fcc2a2902d024613ac27a84d706da098c5f381db02ce101443780ff11c9048e27084eb0c2629e44c0904516f9047e357884b205a0b642a2855f0ef238141b68a7104de389c1c483b1053a07e40fd817701de36742ef8b370cde18bc3e4834f22ea048c0ca81cd023d09be2a2855f0ef61bac3bc8e05094a068484391df00aa2f44446814b16ed04e609c84eb17a108663748687224904e605e8adf1796041c81682d90a8a157c3c2877b0dd61de47009251076a09c402a81a10bbe04e413783951be628d43958137005602d410c426fa05a29c20a5c39b04ee03140f0802b02950866304829e830f39b42da4107817a116434d801917da092c50140bd817a041c0c390a71795061e08380bd030e08641378bc084330864137d0cd109508662a1897b17b614c410c800d021a13842ad87790ef6380437582b71f96113c53942198a8625ec5bc9045205a29ca0c3c10708b227e2083c107214e0862083c1070c26044e006874e820f08640c38113219a181438d8107150108660c380bd17f9062e10c8a82830f02f40c3818b214e09ba15cc4e124f109be9248a2502ee07541dd85430d4e1ec43b28c2d214230aa0eac6751859062e0c380bd0316075486681070e3507564ca818b0776075430982198a66092a0eac18b0a8641145c8418b993240b45474187817a061c089c113017a11640c58543033600644e389cb0a62461c0ea8e6c831711642a18019143e043429884e11cda461a089c113017a061e22c8543214e00645118675230e1ec43b28a2502ee12d4510411388b200642998113133a24a426c84a08227150c00c81070c2641144fa410789c214cc25040bd817a044c5e285310316041c924818683170b3c5e34187822602f422c89f6822702f40838113017a041c0c38459137e3ed417889ea830f02f4299801908b2283c095c4e10941044e0848a25248a061c0c5847905e20bdc5974101a1520e2c512812b1faa086205ec107017a044c137810114e109be00c8459140628042a0867504de1d4a089c1132492212a089c01908b20ae40898a0285730ae427187fc8573280426c8a02817b02f408341d589f213844e54185812a04ca05ec0bd030a0404178812914c906d627084eb156506160c2867b1b0e19d41788129173106160ea82b9209606340da816707120e0c0c284d706aa118205ec559078e02f435942df8cea312a05ec0bd05c909be3d887651fce289205ec01904de3ed487d82df003202f433a8a1685cb0b7c1728019144a270480d909501090b9600c82e500320bc426f42e58a6602f417885dc846315fc42e41d5874a0ae482580dd04622af2080ce13200a036c06a8100836b0ae40b382b9031a024c0ea4107820e06d44bb830916ea184c27086751e7214c45e241b5820e25e408381b48227044c85941b5836a184c172902d05b20b3a172c1b50c26138400684590b0a27fc2988f38836b06d4816830908b227a20dac3c7256a0c246738b7a820f0bf44c382fd020e06d41e3800d021a1504816925f05ca157c089c1130ef10b961e384e10219041e17e8107078e006422c810d0a821d4c3d887652036417c49481610af205dc80f410785fa497c1d98107001a184c49586751b39041e22c81068497092c8fc8778822738043a9410785fa246a058ce65088901ce65b8ddd083a32ca011c0970116005a00ec023075a02c4039801d054219dc08383c307da440c24a82e50226037410885d7048601bc42788030c7a1b4a00ec073214e007217dd09514490bae06e90f0803b008c7da801d034244a4617910f0c6d01ce0588023075a01cc17d82a123ba0efc17542fb804601cc058801d03420dac35782fa86d73ed41d6822706d6149c30f80dd053a0c740b6429d86d645541c58dfe80e70a7401186b30c5201ca14ec467053a0f9c35946379532234c6224467803a0684894802301620a74359862922be030c5368c2e87cf007401181a113ce19e431483e70c6e030c23382cb1ece3d5233ccb1314a23adc59243e78342279c31b846707ce19c61db8c9a87cf317c89a815107ce1f5231bcaa514fa0bdc52f45d38cfe361a233cc5b0ba6119a058c0b1214e301c00e802301623ed454c8637077e0a846208b070a72396c920463781621abc603802301623ed400e90a70c6d18ee6c38d0d0d06343a31bca9917aa31346208b070a72403c3648fa0816330bc0588c0689f7173c23d40b1803a0d6414e81a106ee02c21f3c4fb18c502c60d0816f07ce341c6108a8a803b02c43578023016218a4039801c8c6b021c263c50310e1007600e8c2e87ff131c1ff461b9e2a11ec30386350c6e084a2fec62904c60844082840f206e3c5431a86370c650076011809d003a04a458344998c52126404f836f0f8a3dc200ec01d188101ce039887a8a43154c41084d481631acc04e80b10046389c355900305f70bec626451f84c6) (ReplayFast.packedGroup 6 0x1dec375853307360adc13b80cf026e38141de820d0751048e07c81230f520e742a2826f15422e8482183ec84df13ac137427b98160cf4608426f82460e742a287a901f2157c3bd86eb0562048c07c839d0a8a1ea42af877b0dd609bc3bc8e011c0a09ec1de91df201a36740bb862f0cde21247e58aa2873b04ac07c839c889f07cc09c42b195420fb45d0426f87da113a091c26f0562048c22f83950a660ed42a2835b0fb2393405081f688bf03e45c241238562048c29981fe82470ac407c8c0309d60bc409144598a8a2272158d0fb056207fe0ff83e5876a217a1b6c54523d21bac3bd90c7172909fe2708c1e84df04ac1a7826f02562c0c0a5812b01f213ac57b426f84de0f9413f434f82561bd409580f9069e290a13dc12b01f2135c87d827b08b20db42a2855f0ef61bac22b445984f62a3a22bc3ed1742113e8f48b8687db419c15b8c5702ae303213dd0fb09ae0fb42a283b50abe1e1439b82e104f50fb6095827f21f6135c19043e58296150c58e855f0f0a1bcc8338ad8873b291c1b6caf102962c3a1a7c26f06430e442a183b7113909ee26b812b04fe1514158853304f50ac607c8a8084ff03e4577427b8abe1dec37590f9146906d652391e9161d057e3f98560825704ac0af8b5d209a38bc1d7853f218202ec80d815d20be03e42ac85570c0a15e413d81e90d66193c292415f904a04aa0a5d1e90dd61dec275890d102904ae095815f036a4334723814b0a8609fc8228ba084ff0c2417e8b7c836b057c0958e47017a052c3fd8c73172e150c2dc414b8256052c4cd415f952a04ae0af854308be04aa0afc27f02be4334547415f8aae09fc2978543151e0f040da82030abe05dc3bc876302be2a5a13fce47078e052c95a89328297391c0a590a718562e5c1788bd0829714bc72380bd029647a41cc86e90dd63804398877b04fe197429782b120960ec40c6904d07920d542a18fe1217219bc26b887303b2024c07d42b197a60bc45cc414ba14e391c0a5427fa14e09fc9248c2c84ff150426c812b18522e448238f908297299453882f1151d04ae72380bc820f0ef419085b504fe1ed422b83dc81f30c940a58059017a0ac40958107003240b407c8a4c85630c940a58107077204ac02c8019205a0866555824a825714cc192814b00b204ac08341ff8a8a15820a5c019205a391c0a58ad302960e740ff814b14c907fe0a581ff0a8a14cc2af877b0dd637cc51a802b0ef238142b2813710c20b4c43a83a883ff052c1b68b908297052c0ff8e47148907fe0ff814b0562391c10c83b724c2419c86286e91c021a1c94542b19c8e32243bd86eb20ce2c0210cc6af15f907fe0ff8e4702960c2c58441ff8296391c00c900315f9052e0a581ff09d62a520ffc14b152a0fb40a581d5076a0e4c2a2832500320684297887d24a209c43bc80ef02ee0154549824b0f722a5c15782b103fe0d3c54841d58d5e2a3a0a5c45902960f9461e83b520ce0864862412390c20ed41cd85330a8a157c3bd83810245052e1f6814b0d5e30aa0a5c3ed09d60ef429980190d5e06846ce81d5094a052a1f6c44f07da113c22c830b188d116622784eb07cb14cc1f2444f889e00648018a8e889f113c2a2801907aa400c62b444f89d614cc00c81a1077a092c0a5c5450a66157c3bd86eb073641b413880550702052a1ffc5b513390fb6185885c87cb15142af877b0dd609dc1cd87791c0a0c9400c81a1076a49442b282af00aa38047e587b887b30ef440243a9a3be1b5c84341f789d607da1cec4eb172d0db68018018840b08144d8417982f226921b5cd871a4e12c46ba401988b20064175c2d9142d09e613a82791ac10b9601d925285b312943a742a7854e238215bc39b0a66078214fc5f10bee006a13dc53f0ee222c20b2c22d23c21ef20afd01f1529055613d84cc823f0a841d2907081f314bc095405980161abc07c400b8272002c62582d1187d002e07c86af001500be20285f9089100368239066801704e407c800b005e0db41ce8059001a389c1c4838b0d56057c175851f05990166168885d07b214c4447400b81f21abc07c801902720554621836d02ca43ec0f9836d09ae0f9c08f80a100160162131c4eb09ea31ba0fbc4f5175105961318165200a035406d876d1042021c0e941558032055409c902d21f61b2c4da82f50bfd055607c8139017a05520cac0930e3d05563578543164215fc3da875f1fe22c7207cc195021a3d0c09c80bd02aa07dc07c829f0a62068481682b709320b640fc84eb120a14545b542d98a8a06d41f242b78a620ecc17888570aed0a7e08682f115b6126417b8aca81f314c407c89d7076615643ab857683ef06546164155832a04347a18139017a2c7c62c81f702aa2ec424c82f716c9055614f8aad03ee068447b815518e50a7e81681f788b228c20cac29f03ee04e400c8f43032a098c1d482b705ca184a15bc5310d960adc1b582d909ea13ac1788ba886d714c40fc42b7856e0bc493142b78a8a0f920cac29f03ee04e47a18195056e43ec1b581f907cf13ac27a8c6686d70b6400c42b785fa0bc42ff41f782720a7c7a181951c66006461481f70c260adc77582d98142021215bc3b920da03bc31482eb074a098c2fe861b0e920b320fbc1f709d62a843498ba083ef15142af877b0dd607da14fc0bd02723d0c14f8019056e))) (q (q (ReplayFast.packedGroup 6 0x2a1a0c3c0f30746041c09580f903d2406c7178aef028e030c167823104e6004c0c38b1a84e72c9c0c3c543030d08c62c38b21163a2c5c0f982af15ca405456341e981f204ac5778b0302962912083c0f30d5e041a0afc6670f7e29c2091c00d1501041e07983a3024604ac07c815f203638bc2a18147018608c408382731896406c0a3853103d2311a139c5310c2e0c1c17a855b07ba1dec3da87510eb6118c28d85b5194e2dac80a8bf2820f14c41398c25020e308a139c61707ba1ed42da8c04846338bc061901b028e150c1d1853115de061c5958b270cce413c14b876107621c94873821b1599061e2988617060e0bd42ad877b0ea21d6c231851b194e09da0afc0f30746048c298815f0a8a00340c38ab9060e156c52e8779202a38041188a7a801b1514298800c830f1514298818682bf03cc1d18123025603e40af827316560bd45749015060e2b2a139c0f3025609cc59382f5060e09de5739015159109ce09585410a62156c3bd86eb1f2229120afcafb05ea04e41839015157d048e091901b028e04ac0af8b01187e30f429781e9a09e24243ac415f81f23002091c0f918022a4c0a58c3c81e707a45c881e9025638cc07984d7250e3bac44a854505721582079c15f01f204ac09181e904e638cc13b85ab1e86150c07985030abe1de470083d90a060c9c55d42b98ef238041ec40f38abe1dec15c8c2b019a2ff4333914d07be309a078c0f101e6215215cc75b1312269c4d1866707be337c28e914c829b199c243814d1fd909de0f48e33025609dc2af87791c0209cc08685b515f9057e0f4827302562c342a28c571fe21dec3ad8123075e14fc0f48c5701f230343338e33203638bc860814702ba02ec0af427384e6048c0f49287059e3baa139c2b903d2048c80d8e2f028e030c13982cf1856004c61342738246406c71787e1057207a4719812b01f209dc2af877b0eb60be480d814704e6302c629904f18a10ae60f48c2882bf057c24e42af8cce0d7c2f4831b043502c6058865484e709dc29882b90ab61de4700901b1c5e051c061801304e616d462e42778a8215145884273961e004c5854237884e09cc25d41e984ee08dc2a2853103d20f942b041e983d2117a13bc23703d203e42348b8b175e14bc13b429d81f22e340098b88846f07a40958ad70a620a7407c832115a107a61a78545046e14c40f482e101f20e6c1c982af11f60ed43978e0503f603bc2b281771c02135c1ad87b7251618bc232439b8612261a1a7c2e1046e04ac07c834f24161cd43af87d2869f0c244a14327814a43fa170c123046e07a407c901b1c5e051c06187e1064e0ed4167834f05c2103c16e872e869f300c1da85450a620e4c00984eb0c321f62193c123203638bc0f480c3028e08dc09580f9059e2c0c298839300262bcc1ad84eb02f10b3e80d8e2f0fc2021c2d584c6802714c41ef84e9059e1dec2ad85190a2e004a167c7510eb6356213bc3b50a8a09da11bc327059e0ed40f480f9069e0b8439782dd080a08da1a7c30913190c9e091901b1c5e1f842d580f903d218d4600823787ce08da167c12b160107fe2a081fe855f0e4c1da845883d30c240f4810d25660b3a0ffc4e1113907a6095839301f207a415788590246150c2d5901b1c5e1f8404381ff09ae0c9c19ec4eb09ea31aa193ce2f20361f84043844300da11d2157c0f9064e04ac09181e90a86406c71787e1010e0aba193c52f0a623e6c60d42af872613840ffc3b50ab2494413887d901de05dc1aa84750a0d07a62a185871392157c3c28737059e482c57c41798a860edc3ec415f890612140f485530219048e091815f02f207fc095833d01de03e422b91ed0dd107fe0bc815f024603bc08582af0a8a14cc07c81ff08ad0abe0af839c83ff1ba43758e050ef607ec2af83b911c505e60af81230256291c07790871c0a1de43e98a9e82bf048c07780f902be14cc1ca817903fe15141da886103f61bdc70286eb0e5e37cc51a879f069e419c157832713190d3e0af81ff0a8a048c07783b503f63814397886102f203e4170896683ff07fc158c12b15a507fe0bc815f025603e418482b082f3048c0bc854501de0ed40fd8e050e5e042c0ff82e11c0a1de42a282b781f23fc45c641ff876a0bc4170813882f3057c091812b02160adc0ff812b02f107fe095815f0246042c15b83b703fe0b8215bc0f915a20bc409c41ff8e621bac1ed417982962b620b9cafb0afe04e20afc12301de04ac07c815f02f215141da81fb1c0a1cbc0b98a690a6249ca0bcc39b1259057e09180ef069e15140af417387260c24834835b1261057e1da81fb1c0a1cbc07c810b02be0b84531415f85e2482c09c4123825603e409181ff056e14cc0b98ad512d62e7c5c3854502bd05ce095812303fe0adc19e8545208a151429981790dd21bac700877b0abe135c0b985b50a26043219ec0f915e2251c3fd8b0c856f07fc091893514ce03a454f80cd199d07fe09580f9067a07fc430830915ae1fec56841ff867a14cc09182b701f20ea40ff89668753048c15b833d0a660ea451a90670b890ea62a286e90dd63814700877b07a61594945855f0956267215bc33d02460ada19ec33d061229921cdc309147d0cf60918932856f04ac07c82b19286052c4a6427786b621a20a1c14324e509be2a285330abe07cc3bc8e0523be) (ReplayFast.packedGroup 6 0x4e006808d020e028409980dd08ea057c2fc8013022e392481f82e30161004e006808d0252041c050847501de081409980dd01ae078c0fb853100262a3a0afc08d020e028400682050266037406b81e303ee2a5c2708a5906be057c54a40138432086c928819d0025086e0428a4284330edc2a1839106b649a4527817b149907561b786f10cbd041e5488a93001a04a4083924501de2914298927303aa0232083c08d040a150c298800d025213d42ad8a450efa041c362805914b22a042f4835f0c4e2a52102c6390216491480840fd81e61e72046c85d001a3ed4046820505a229c2046c00d011a3ed415083bf01fa151472d8779218e2a4a102c00d1f6a2a4a0fbc48b04b90676270805881fb3ed48538a44811b02340f5800c811b2a3c42e808d01fa15141c88a93218e22843c240fd81fa003417f8129148103f6006812d1489023642e8a93011a0b4409c408d83ee2a4c540800d075a0ed407e821901e606741b7808d044e1bc44358348833b151486387791c02381472e819d152d07de00680711489078e41f82f90421070641084ce82f7136c2cc416786c20c420a6c38d0c7904ae29b91c68247151c80f411f8d3e28aa07ec0dd023d03e609c8bc880b30c9402c40f381ae0a8a078c553117103161d28b3e817b0eb430f407582520032038c12d0179004e8d88a88801b00345cb80f30d5e00345ce84eb00e2048c079901b028e14fc00983a100ea14bc33383bd052e11bc5ae90c101e236b2038c01301e6048c1d080750a8a14bc00680f912ce13ac36582b702721de43bf90150e76206c3a68b2f018a2e3c07e85951711004e095812300ea14bc006901b1c5e051c0618071176a0ef43338013052e2eb41678bba80e303e4079800d024601c480d8e2f0fc201d42a2852f077a092c7f881f3029a1de439c8b7e80e3135c03881f6829b406c71787e102ba417c1d08e9d0382073c0f18b988257048c03a8545001a03e45c58ff10ef2406c7178e01028e030c14e85b5059e2e3a091c00d00ea117c1b6800d14c9031670291df07f212c416e8b8e80eb0ac4006c00d0d5e03ca006c075001a03cc1d080c505e6048c5fb9015060a2dba091c30d00eb01d4062899a81e318bc07841078a8a277a006c0c500ea04ac07c8107001a15148228a94801b03e40958075018a041c49b820513621ba400689ad09c216544ce4107929a2bdc52687fb163903c622a90d4818b03cc35780c5024601ea062c10701e603c403a812b01f20314091814d0a8a052c7f887791c0216d42ca8ab8829b052c5294123861a041a062c0c5151a2bec2758590818b14bc09180c50d9604e2062c5450746405418380c4824714bc52184eb0855041e03a89a100ea041c17a8978820f03e40798075020e048c27583a3202a406c0a386670fda255a091c52f132613ac2278993074640541838954820f01d409180f10a8a3fc43bc8e01020e0ffa091c075025603e409141078b2a1de2078c12b01e205ec079816701f21abc80d81470a5e13ac08385451fe21dec390814d0cce086c66083a1046240541868bea84630c345b1414d861a3062083c4eb2036051c1d0852f15e6199c2b1877b0e42041c10d9015158903c60bd80f302ce03e411886af0a5e13a42a2855b0ef61d6c3bc8e051982406c0a381a1048e0e5c3338e1b029a127c1f083bd210e477c10680f0848f0c141d08139202a180c90d8b4a846303cc35780f302ce03e40958aef0a5e13a480d8147055e0e84560901500f607a60f98ade82f703cc0b383a10a5e01d409580f909d605ec4a4898b0a8a199c2af877b0e42406c0a3821b12b61abc80a89af03e625f20ecc40f0a4105ee079816700ea04ac07c86af2036051c1d081d9130e13ac2a2901b028e14bc2ad87791c020abc0bd83a1202a255a0ecc4eb0a5e250c4a782af127a40540f9894082cf13ac07986af02ce14bc215834282cf01d409580f90a5e150c091855f0ef61bac0b391e91265059e4c9826f1261048e4a1814b1259041e45e8ae281fb01fc2f3842c818b25548228a5680eb03cc35780c509ae03cc07c8107024601c605083a12036417c71785ab02ba03543b6807106e207041e58853071e0aac07e8409088e01d42e8883480e3406c0ae8e2f0eda16ac02280a103b201bc0388447052220d419490511161048e062826301e6041c07c80452036417c717812302ba1db4301808702ce070426b82f509d6138419e81e309ea2f9a0f1c0fd03b7154c20784d0830f13d460b416781aa0e8426b8e9d03b23fdc410825716bd041e0838167030e15141ea8c3c830f041c54a416782562c0c083c4eb0189033e72d90b4818b03cc357818701e60e8c08380f9018a011480d8e2f028e1f8406182cf019e048c0b3807b0a62151430b82f5060e0f742ad87b50ef640343a8875b0c5e118c226851b194e2cf408582ec82cf059c63b8b69055e31a20b3c307169d048e717901b0fc2021c1b882910536091c18b40cf819e308c60e80131831033e18382f5027240545a140c5830e151408384a50342048c1cb816703b621742af814b0ef21dec4878e050dd6477c84381e303c2015406280cf029221520b3c18701e60e8c0b3800d060e0bd452c901514e1059e0c3811d04de2a4a091c187020e12940d080f902ce048c0f441678a8a076c54688af02ce308a0f4c11d04de)) (q (ReplayFast.packedGroup 6 0x2ef20f1c001155d076e000893883b3000452f41d7800225820eac00117e106d60008a7c833f00045fc419d80022f820cbc0011899063e0008be8831700045d541878d1a359a0bdc54b100d05e668b8d1d083234620bacd850d86342a0b9c0b7024e47fa0afc53d1c2603da0a5c54902fe13740ba86f90d02235a0a4c0670825050e23584b6822714f486c401d80020072083c001003a1d3c0838c0506b61ab41858112825b028430141078272041c096874f180904b6094835b1f36044c0a1810b248a2c14808862f0259050e1ad8143025a18c453d830317e5050e17f8ae8825b152c1ad82c082272ae41818c7a820f041c5c78a63000200741db86750a8e3f2c3d887b50eca1bec5c6848509b614dc0918715096605dc22683f9144a153c45d8ad0820f000409c801d0226041a08bc0011de20072089cf8d1732151c0bd8bb905fe2df2083c1070a9604b408b81130a6a0d6c3a0410795b6151c083413980021ab400e412d9f362eda08bc17b14d5044e0bd8bb0820f2b6c0bd8ad8810b0b64237904d010a412a07bc2d908de409406340f5851e0dd2063c00f018d03be0008c3881b30004609866718bd035e0009214818f00045b380ce805700ac053c001174901ae0008356805700044d4897305e2260a007c01910820b6423783ab001e0a841df90150b7a26ec06c8821014e00640078e6b039e406a007c0190d620004077802b001e01ac00c884105b211bc1d586af203638bc423865722de1a347fd88b1018e08e479b838f0796035a077c02b001e01ac00c884105b211bc34683f70d5e406c717884702ba036427687bb081500ae007801905b211bc1b8889303ae1782007c0190d5e000416c846f0a06003c301806b203638bc0e7802b018e22c47728f0901af09a45b68b488057195c035400f85b211bc03584c1097a006442090cd21ce0dc41c4800f005603647a5908d1d81003e03580190cae0dc416c846f0a06003c3578e2f116218ac6b382e681a300045a9406b85b211bc3e3901b1c5e0574276888300020b6423780191c5e406c0ae84ed113e1abc0e781cd00d6180c06c88410aa6103c8ba81d90a52267c23b8eb3047209a45b98301168101ae35782d908de38bc80d815d09da03643e38841113e1c642a98af503b201ac2948a3d08ed031e0008c710c06364a00cc0c7032e1b040078019058a006406382d908de14040cb818f03b5006616c846f018e065c0c783ab0a7a07bc72885010f4e3ea442184890032195c79b87e4818f031c16c846f05420eac08886b3114618a443d863922ca22dc2d889b70cda196c01540c781a2031c06740d18002304c62f866718b62f84067901b02ba38bc276814705b211bc3d38b1301ea000420782dd1f4a1d643378cdf113e3152067c001133d031e17e80bb80022f5205cc001185d01c6038901a816b00043aa40b180021842046c001137102161c1910880eb1f5c24740719c5e0ebc29f80b880b3196424740199ef6112a006c3830405002e22a886a8003002c00c800d022600340008612805f02ec3b8402b9042406400b400b80320006000878d0015004e00a81d480170004015800b02720ee40098533001a092c02c80f303c6001c0fb8c04805700040058545002614cc1de8475107e03bc06181fb1d1e2132005c00b001a00bc00080f3214e078c00381f71609002e009800b03420474270802b005e01c41dd90a715bd01c62708541002614cc7368fca805f3d0c005c6af00160ef42a280130002028420a81dd00e202140178c0f1fe2062c13d8778805f04e4009800b000202842998e6f06ca07e426b84eb04fe00bc5a3407180160ef40098001001a0284299814b00e2092c62e8503080a455c41b84490b4e12242f6862080e30d6c737400b8d5e003400080a1001601c40428aee801700340008013029604a4587800d0252004c0a583990c520284299835b076e08cc0ff80c305963d9c8ac8b228003004c006800b000204b403a85330a1a2bfa000c00b00022f341688c328003002c0008c3a8017002c03a800d05420efc8018543025a004c29984f50162156c5808aef0ef61d6c0468b028163150c29980ce80eb00047a1400b8016000400981a1023a13d485380750057150c29983bd04e241b42af824b0ef21dec02c86eb005604e40f98c0880eb13d4009853303d22c22005c5430002004c29981a1023a13d403a855f0ef21dec70086eb00160ef4138906d0b6a0164015813901ee07cc60a402b9c0238142998399109a067c10680b500560524058400b8a86157c3c287370ef23804063920b0ea6002c0b940c7962a07cc5704001840a1abc06b8075002638b4299824b00b2031c0008c0b027207e427581868003031c716814b18a2000463340c79c5a14cc125805915e6052c58c40018a66092c1ca854306b6482c11989030c1a49a40bc872f018e03440a480551e06083400040d7840a1abc06b40f7827214cc0a140d781ae13d409c800d0252004c29985430776157c125877900b21ffc57740d7801a04a4009811d09ea0e6429981dd0342150c2af87790ef61e147028e010dd61cdc426819f241600ac0a481b5077a421c8ef8381016a02c607b86d6811b055c3338cdc802700340f58107001a028409980dd01ae078c0fb812908ea03bc0098a4b23622ab2009c107011a028400980851501) (ReplayFast.packedGroup 6 0x244c0a0419d84520a6c3ed808f120e1f420b2c22906aa0f3414d808f11b105560aa86ad0c05055626b86ad08f6046487982b30452042408781211d4a17ac2fd857d0ba21ac40aa828f02ca29220aac5d900020a441aa8377031e05540a0418f82ee00040a387dd036e049437289a10e6609ec1db83c905fe0d8a0c5d1911e9905d60748f54824314f440b90c08237391c022838f02361a2c0908dbf1cce0cdc3f2414183ee309a090c11b071e187402286ad0d1615548d38203215221b4358853b00fe129473b8df1098a04841c781411aba35ac1bd8333067e0cdc12981751a8505068818001028205548c8803b058e0a620aac021064a244c301825324fe08b40748d43055a17ac10e801b0dfe16dc2e88e7f02aa32cc8b38ca482ab01e42018d7482830cfc77c8daf1b66106c6554121800223bc741807d02420cec77c8cbf0d0232f2090c00111de3a0c03e83551926464401d820f0531047e129883a82370e3c08d80450a76155410186ad032204847b785750b060f5a08dc11b008a21b403f855502de1ac43568f790282048446c83770b7a15d426584ff097217ec88a87d0823715542be8121040503661db83bb033901160c7819b011a01fc06c8377008903660c7808d00fe0602022c0c7031e066c35980d91e5610142d5811d008a11142fc81d6808b047c063818f03361acc2d580d902363cac29f811d011a01fc12c843f056632a424580f10cae14fc30380451d51047e0c7819b0d660364202808d0b12451c32b85ba823710140c783af018e047403f9157088209642fc91a31952064c8ea40d980fe047c287818f0b5614fc063819b0d66046c04681551162181c32983771b8209fc06c83090315055603f811f0a1e063c000819b0236031c08e808d20a207ec0aa819301de01f410a8cac82ab01fc000818f0336046c063811d0aaa055411d8cad00fa03ba0fdc08d00fe063c0cd8376831f063c10641d583f60bf40ea41f98196081a0c7c18f03f204640638197060202ea0fcc18f0aaa42f4359418f831e023410c418f831e1abc05c418f80fe00040638e4704de063c17e81b4831f0d646bb40c7803a033a046c01d01c501fe866808d0a02140c89f826500fe063c17e81f880ff023428090cd2492098c89f904b04ca140c826838307161acc03f82670056031c11486291d160b32133d0cd227e4924046850120960e0c1c586b3240e00aa03fc0d722ea0dd4068807f191a099c6cd4265811a140492480ce84c702342808262811b02342aa845c83ef30ec18a8996811b433405c8263227e07dc04680f903ee44fc90587310dd647a4102808d03ef43349248263018e086a046c3b3072a098c866924901ae0f2439886eb05fa07dc8f4808c84c74924071424784ca086a0ebc273048e098c17b81d684ff36bc6da84231b6d09ee4d189a512f61a444d34265a292083210bc0f3021242a4512838b0322064c10b91c10edd01ce0398ddd0852107c6e9424586ce2d3211fc53b0bd508de20784090a1508c61188d4b0b3a3502118c5a10b3e35ca016c50b015a103c81b87ad005a1622110c67b1b0e082e33a8b5083d30b6463d41c98b5e1f920c6c66709c905f62918f2282cf14040b1c2d91571048e00e807b024627646458a52824701ec0918a3919162ada091c12319162172091cf8d140e0ecc7e587b10eca2004091413ba03a0002080cc0902a62ada014c4f302a6199c1ac83b50722152c905826511ae1cc439982450dce19cc0be87210d8a00a419881670b4208da017c13b003a00bc08083b3144a05dc61b8fcb0cea151c3d88765096a30d209dca25031a284c00e853b144a06440b1810102761cc43758a91237630d20b1d05f105504ee37e8a908203429c61340fb85b6154429e87e102c603ec453402fa14e082c0178001020204ec51281771f1a0724538413b827620e47c68bd283930e5436c413b894a3e3442541019f1a2f2a017cf8d0aa20b6c85390a9144a49240948101104a0e241c181e90cca39dc09d81c9005e041c5e5402f8c9a00bc1a6420b9f1a2f420f4c53b0f8105ee27f817a830734f43858d4682b30c0417981e88237007406bc0d701c702c406740b3874a0e3c431890101ba00ca009c1310bca004c07e40ab8f5a1754292405b8916405c0558385059100ce1c29194806309ec01880331a82383c3448d4a8067108c0194031826e00c40ac805a806700cc71b823080b7016c27b80b304fe35ca059c5bf00b6082c07186ff1c161b7435a823f030602cc16981f502363abc77940e380b613dc2cb85bf041608842cd8f69055a0a5c3b587690d72382c36e80b3047e3b740c1801701c60b4c66181f524710a5e118841d052e1a646b842978b5e10c434c8d7a84ff09fc37f859b1ed236541f98cd684ff16fc02d820b1c161b7435a823f1dba060c05982d319e607d408d427b84f61a341fa427b8cae124a13bcd8704ee29546c3805b00221c3c1a98f030c7509de6868d53026e016c3708010813b06840ee92008003000404e427380022fea138c001222509be000910e84c700044c1425d80022e0212bc00115d5092e0008a04848f00044d44239800226ca118c00109f9086e0008a9884330004603420d80023102102c00117e907fe0008b0683f7000462d41f9800231520fbc001132107ce0008b9a83d700045d941e98002)))) (q (q (q (ReplayFast.packedGroup 6 0x114c0b781410b9a18ca053c01d01e63f2435680d3003a3eb4098882302de19842c683450cd60d1c0db829280ab030c0c9801d0d6203cc7e486ad01a60eb4156862b05860afc0c78129017a1a640ab81731cee0674411816f01da05b4330802f031a0c9418e80b30b1a085c1a5825310ca0f1416982e9138a05946a1814f014e167c02a821f0dfe382c2f1823d1aa9067600e80d31cee0eb47e480f30d62142c01180a3027a05bc1bd834a82af007405e82bf0d620eb42f781b4817b030c161818f025203cc1d6869902ae0d4493d886b01fa02f20abc0c30586063c0948156831b3c9427d85fa82af00743588622825318543158193003a1ac40798fc90d5a034c1d68c4f1f5a04a408781c5005e1a6400b927b020e055c6088c0f15e230342da8f932285055e017815715422a8c0c68a4682af00bc1cc8157161e317462b85b509ca14e43d78d430dd60cbc0f2415782ae199c690418f8586030c00e86b101e63f2435680d3075a06740c78fad1cee059c34c81c5002e49ec0838c0918ca0f8c63041c5810e1d0a0c7c1c5042203f4000819d003a1ab462182c301861ac47e4818f017a040e604809b020502f634c801d0d620eb41a880bd063e0dec4278089082228b423d418f803a07141088001033a0b0c31581930d6203cc7e486ad031e40dc207802f1e4a05040bc808901360dec05e41c5833a007435682c30d623f241d6869924f60712081c1630a720e640f286ed0eba040c1ac89028207040c63241c58002026c47641b78e8e3d820cec01d01a61ab40c9862b0586043c000819d028e310c15f80c30d6203cc7e483ad1cee069426b869902c614e40ef86ed0dca06d403b8173037a0da428583551b1e008c347813d069506d6098810b01fa0f14384410f989e39dc0e781cd021e04c430180fd252205020d2c2fb0bdd06760a382bf003a153c0798fc901a63eb40b7816d0cc20c74059918b0762113400e86ad18860b0c0618fc9075a067400e86b101a6208c017869907be0d2c55b8c6106aa326a0cec01d0d5a310c30a80c3033a21720c9c1930c560fda0cec539085e077a0c9c3ad003a3a8c3f241919daa07241fa418f8046096a071c0d30a76038a0c5c1dd008905f633a899c82cb37646e684191bd505560aa836906ca28420aac24513c1053e67c8cfb083233fa039c44900e600ba0a0c445122600ba090c3df005d03d624d90f481df190401840d9834a360206bc373191902e6358801c814f34dc69884191a6500667e4901d003100be07780d9184e035c05c8c3b005e2bfc05383b5142630d446a8a911f920c2c5c940d98d6203ba06bc0ef01ae1ac461340d7932e03bc35683151875011e2a7853b0fee053c13088a50f2211b402340a781de14ec7d680a681731ab407740b59c8e395a053c7670cea30da04cc099014b00740224099803a40b40074045808a086c0ff80cf0062190470186b301760efc10680b104320e6484e830d0dd2204c0f9406b8a7a1e840f7919100c23ae2018c1210002065c35780c7023a065c01880b10132003c31483ad00d6075c251887b0542030c6cb92110082459474582a70c0e0ec429680b904660c3c0ec409983e60c140684031818e04840cb80d706e204741b780f7006202646cb9211014a18a41d6863910f60a8413e878f05d102961b8811d06de03dc1aa81d501b202e417e8d770369026631482cb05120492018c0b5094a0dc408e836f01ee094c07480a700fe18e44db812503a207140e58099014a03d4144828319a2331c6628cd3199600c413b40d7818e065c35780d680ff047403f40d7823a035c6ae4121824205020a7c555030208020a0c1ff008b011405a407f83f201fc0f5412183ea0684090801d0172033c13880b111b20ddc10c80b50f121cbc39886eb05ba1654077824700fa08ec64641218d5e065a08fc3611811046e1478602823319146c04115812a3dda087c29b1fb60a42080c10b025d034e29d801c819b08d476280af807604ca03fc07f0472034c0ed407f819a03240f1404988f6011e057804907820e0c03f80450002155425281fd0d16011c752847703de14a426a868d07de04047418d0b1aea360c6b58d5d0f9a17041fd837b045a1d1412983231a85040635681871419011e0228049070602bc01f8c85008e00e434581fd02120f041e1855508ee14a426a868d0d5a359c489810103ee30ec5ec8a9d0c62338a057c0490712045408780ae822b01142aa848108aa15aa087c04907820f0c03f80450aaa1294084811503fa0acc345848b01521354128810f10520ddc46c8d651ab635341778c8c821f155402481fd0566122c26a80450d1a04541e1868b0d7601fc08480a907823a2c3568d6712260494080c9a11c62268a057c10f11520aca024c049008a42a47238387070a1ac490f86ad0531026e604814f020101267bc8191023601fc02280010aaa129423d84771be20424087811902fa43cc090868b02aa0504057809b02ca062c48986bb1cc2012408f860b1a15062e1e68b5682cb011403f86b106f50506252807f008a046c7bc81910aaa37c423d847702fa1a2c0aa811921e604240878121056605940ce86b10aaa37c423d811921e601141c686ad008a11ec345807f06ee01240c882b30452155423b817d09ae042408781210232064c0a0869906a20b940c741418316) (ReplayFast.packedGroup 6 0x3194333835b200214140e78121029a36c48288316837b0df466641bb9a320cbc6ec414d9b5e32ac0a68db6836f043c6eb419f8a7a07c20c7cc090c2e30320accdd9197a043c6e641458c06040a094cd430bb600d465840f98252324a078c0f1192503166ef8dd508e234e2038cf6b1e3e04ca015c1451afd006e015801b077e0234038402b819e006c0ac86af0055006e07786b3011a003c4588663003603e412b824b226a0d842a583bd033e08142b9905102a613cc31f88d71ff205dc3378a850b85006e45883af05520a8404683bf018a063c32d8a9b0a22432400d41039aea35ac0818d7e836701b4059419d833a05541bd8d5c833b067435681b3061e0c4c61841b5969a3b0c5fe41b3969a0c545aa419d81de065c186809903e500c60ce8099006206c60cb830d03e500c63208031033b14043a7811d0e35064e6e78ddb021e32fa078cd7f029a35aa058c0b101e1063e1d6869922c906360908dce82b3065c0ac830d04b9061604186b70d99060e11b847a82f32e9c6458bba82db34f47c48d46820f0004280810682d7291c0658b0c828b35ac0a28d7c82cf2aa473b4083882a020a0b2c41507d1055e20a8400829f10541fe402f884a00ba0a6c427005d0516211802e827b13bc017407980f200ba094c421005d046620f802e821f106c0174103883200ba07ec417005d03ee2f1802e81ef06841ae40f382ba03ea078c11d01ed038e07192aa81db0d645a140e58a7a1e8401c8e1081bb0bd41858bde81a713c401740c585420e7c1df838e80fb01f401740bd858618b2059c5cf015f050c20940ab86ce07b202cc03d0321012e0d5826b0d7a34c2011c7cf0046069c0d88c868047346c68181ab1901004e00980dd030a004c011801d01ba3f94358815480671e440a180588047004c06e8023007204ca011c01301ba008c01e8132804700741d6801301ba1ac47f28023059600cc0258d5d06fa1a64172402381ba02ba009c013004604ba053cd610c8e36ea032cac30aba2d62016cb1502fe3192011c0fd020a007400980e50326153c3588fc90d5a034c08e82ad1cee04cc26b807700461a640168147027e04f40e6852b000211b403280ab06aa06f437186eb016602f4053882302de3bfc7c2832504a608c46a1821f0e061c7416b8318817b225c6bf40b3887e046a055c1331aba39dc0e681551e5a2362032c013026600740698e77005a0a1c0e680230d3204147e4816f00ca0a0c72c8d871afe19fc6c240a79886058c29c8ecd03c22c54632837f248501960098133003a034c73b802d050e042c2938f3d1b0e35743428d7e805b007401186990026042c08280e50d6203cc1d68065078a00b41bd837723524a2470f402d805a2922032c01d0266034c085810501ca1ac407986ad189e3eb404f8603078a45b41108e7d057a02cc2c5402d8366218a011c01d002604cc0698e7703261ab4165802d004601561468602805b04cc21f80239eaa310c6c086491afd004e0c9801d0d5a034c1d680c300aa1f9403280230212042c07e81270026313c411802d028217ac05385cb1dee12fc31f866d044e070a053c001003a0eb43f2854f0d623f2435684770a5202ac053833903320512055c1191b0500b6069801d189e00044118e770d623f243568407086611ac23990e30c661f7c0534013803a034c0118e77024e01540c98013005a016e0a1850a805b007406983ad0fca1ab408e82ad028236042f58f251ec217446c18c930f4a3542009c01d01a6008c09380fd020a01941d680550fca030c0c986ad1f5a00b4009905108263d840a0402d81a6007473b86b11f921ab430181410f2211cc2468e9303a60d543ef8c4302ce19c4618402380ca00741d680550fca03cc0698e770262008c6278fad038a065404f81c7029a02ac0a24023826200740698e7700ca0eb402a87e51f921ab4011805b22ca0a84152802d086a3ac423d402d8002180c016405b804600040988065003a01547e486ad0146016c016c02d1afd016e00e86ad01a617ac0c6402d9b02192404d8d0a80470004098801d01a639dc03283ad00aa1f940c9854f01e61ab4334866b0046208c21b81b7005e144401685e5044e031400b83550c4a271402d8d4302f205dc0988077003a034c73b84d70d623f2435681bb1b0202f4372873301da2a3c0a885e318c103b635683b7079219241ca885c805b3b4c0164023803a0eb43f283390262034c73b86b101e6142c01180a3086a1eb40a28eed02aa357205ecd911ade33bc6aa8b351af1029e0818c4280cb007406983ad00aa1f940538065017a3f2473b8131039a05bc2858345068e028c21f8269044102f600e80d3075a01543f2819301e61ab408280fd024e04fc3c88141017a313c37888f0817b029c00e80d3075a01543f28193024e041407e813f0f2205042a7852b08a639dc0858fc902de142c3348345068e0a7c0c1822080cb00741d680550fca064c2a78fc90d5a034c032810501fa049c09f852b0f22114c0a085eb05021744087821302dd0196053801d01a60eb402a87e51f9239dc09881cd00ca05bc28583471bf6028c1508248814f007406983ad00aa1f947e48fad02d602f405380d3003a3eb41d687e51f9204c441187c302de42c4334866b103a10da05ec0d3003a3eb402a81930a9e3f2407e8009024e04fc8c5879101e2)) (q (ReplayFast.packedGroup 6 0xa6014800e821f067c007410782ce003a072c0e5001d016602c800e81fb06440074047808e003a035c06b001d03ce0bd800e81df3ebc00740ed88ba003a073c68b001d038640f800e81bf208c00740db8ee6003a06bcf1d001d034e73b800e81a3153400740cf8ace003a063c501001d031627f800e8183153c00740bd8a0a003a05dc6ad001d02e6358800e816715a400740b18a7a003a053c53b001d01166be8045014201c4049cd7501fa35aa022c00f0142024c04f80a70eea173c7d780450ca218043c3868d01fe0702022c045014f0284038802a814b004c6cf40998a120df4053408d946e1cf403c408580360502040c0350b420592017c603005e17ea022c09f025900f613491eb1465003e00780c6803700f4040400f81de04743598045023a006c04c86b1011a003c19a401b8d62066c08e801b010a026608e801b0a7e0e848844085a036023400786a48037047435886af0336021400d8301032d0216042862b0d621abc0cb831306021ac41d080bb077e044475387970542144490980d1116a090c00b40858d621abc0d84081808604ca031c67b02fa361a00ec6b102bd00663cd802f1e4900360cd801d00c600642a8853d010a03cc3d081ef01b603542c0800c80c700740cd80b1104a033a00ec01d011a00740898099003a044c0b48161074e32140008081014a13b42bc83cf00c6066c004806f033a02cc6748d4d05aa254c12f8c8c8167493c2b640a5803a044c0b483a7190a066c05c40998182069200ec19b033a38bc0cd801d0132033c0528959016602e41e7895305fe1ab44d040b9965a19f469440b38336026471780e125090296061819b04d609d405280e10379029613a826b06e609e48f78d3e8133007403b85ee803b38bc00080a5003a037c7628e47033614f404c8373191a05b407681b4814b00040cd80cf00c6035c92781b48133183c75c8f21037e07ba031c09900c622148d087a081331544790820300c20e0c8d1408183360dea03fc5ad017901e6013826b010500be2d18d81005e16a42d385a30b4a17d42fb80791a8601fc0408845047e024407180e901320294196832b03763482052c0e901c636f40dd81888133029404c8d5c814b063c5c3409986ce041a048ceb51eaa2e52040c5f700f21ac403fc845003a033c287809901d201fc66740799de221140524057820a35aa026c1b71975012e0e48ca4806336bc6d9810f195500be12985f70b4e0a3c14285a91a8600bc09485a30172166c37f8e0b027636947708dc2805f00bc03c85a91a860a1414785a70b4616942fb858f1d96012c6e48cb11b4a373468b8d31056a09040488dcf00621304285404b805e3b2c1fc807909ae16a46a185a30b4a17dc2b88253009601346f780c501ce347a026c285005e3b2c025805700f216a414785a70252350c2d285f70b1e094c2cd82b50e0e1b4439f804d0102068405983eb0a16130406984970329034e68882411a4502ce0598175019d015e028804f1a590136018807d0001012e01780790b520a3c2d381291a86168c2d28253197232f46408c870b360ad41978497026e1c1411286db016605d40c5815a805f16a414785a70252350c14285a30b4a17d42fb85750b1e094c08c804b030600bc65c8cb50b361244383873f07d602cc0ba8197019e191465d8473235900be0258119005e36a46ef859b0dfe382c2698de108e633f402b85c70f323792025c1191b8a37246588da50b360ad437f87071c161b442698dcb08e633e402b804d0b8e034c6e784c9009504660a68dc5196204646e1414d829a00bc0878dd0829b32cc07e8cb480f3073c0e285a91a86094c14785a7025217dc2d180b90b361bfc73f800100f2142a05cc14d1b9101e62528285051e169c2fb80791966329402f80b880f312942fb828f0b4e0a1403c80b91ae907266d2810f1b4d06de0db8dca838b17dc0e281cf0ad2143a0e2c1cf051e169c14285a30bea17dc0d981c31de60ba40988d81235a07144d086451b9507161478131235a033c0ba897e8387271428540e7892e068c07341758166169c2d18845047e05d20cac1a31a75060e65e802f1bc504ee2fb828f0209037606e8cb3194a3d3c65d40dd821e06dc2698da6816702cc2d285a301c502ce00e85a91a8603742fb8121051e169c2d185a5016605340ac845b0c2e04ec0ca81830377004c0f387e4832b004c5c6418383760cbc0878c80816703742fb828f0b4602cc098847302bb19146c140b3851e32e40a6802f016505366ea810f197104ee63e810f19b50416649810f1ae903762fa85f701b902ce1478ddf0ad204c42f280b281bb048462340b988061724652810f1b4900a605c802881173afc8108791028100a6082808b0a7a3e045d1802902160372082c08b0052400409881050c5e18c423d8bdf086a209a082c08b020a2c442a583bd0052316429e8f811746185c35487b30d8e0bd4183864b17be2d6c32180fa811704ec00083670052406c1db81470276400426b853d1f02053417f8b7f021604c403b86e707222e3c0cf808b0a15053618580288277406c71781c50fc100a63568029165604160d2901a805331ec29e8f81177604ec01486b118c900a62a581a1023a0e4c014836718121edc0cf862f200204140c1413b800238bc06a901b02ba06543568c7b188616ac09d8c090d62) (ReplayFast.packedGroup 6 0x1408e85db12a2061200ac0151a4d006e03b8073008a169c00d83f680430014062809c801300b400080150012349a00fc0132446038a004c077026204cc00480ac802b005401381a91ab9005603b801504d6350c7bb8021002a09ac6a180770056068c00f4021802a09ac6a1817700ee00b40398f650046000200ac0150042176c0128077003f00b46858341003d00ae03d8004802b0054013c02d000100560d58d7d00ee04cc0d18d751a16030c00280c500a6047404186cf1cbe390c016803f002a00340b781710c2a424c7728029026a35ac6a184af095a1684046820902ca14d435c84510e5100560028325068a0d046a1826d044616842cf8deb08723732002c02f0076009c016802b0166005402d812f012a01fc01780052035009e017802b0166005403480ff08aa009c23e402f80da0054098809f0055005602b809b005e0294018803b00e211ec027828d024e0242002c02b005a005401d808901661a5471780050006044202bc0710206013c055804f00760a3432980710121013e03880568077021c301804f014200ec055c12720d500ee04386030142194c016807108fe00ec04840a180e2015c027c02b010e00b4027809f816606ca04dc0710205021e01580b3010e01c401681030286013a036c07101e101a601680d100d101460288a64806f001c01b80e4807302c4036801d007220440a0804980320122036c4c300d9024e407812a80cb01945ad403d84a60df401e408b81160dea043c01d0a1501563308ef8809b0074047402d822e007605e802d0176176400e804a805b02f400e80c701260fc4078401d838e007402a804d0059015605e80c7017202ec3ba8187013500b605e8103017a031c0e880aa803b02ec00e80a1013e021c0638603005a01540578ed10baa1f7c0f48c4305be0632057c0a1003a02ec04f8603005a040a055cd5d0eea3b441158d7e8097015c02580f080d7173c05d802e805300a4237403980d600e43ed87931e2501a6285802a8087424c0218131016e01a4004810f01d63a8c7ce409d83420662037c09d018a00348488571045e0a5403780b50331027628584c31ed6050204dc0c7021a071c1b540939aea03e46bf408b8782066203cc0c108ed01465998b311916276a027c131025e019c1bc402d817a3c7a013c067138a1752006c0bd1b02005c051843f001a02e41be85090c9236da006c0bb09ae02f4062801700ee028c03d80b906fa14240f4800d004e14d4621400d83d2003404e8162804f30240f48153004e319401681b922fe413a013cc0902a6009c46e8029013a2ae2013c1231655005e05e80af192602f400b8115003e024c098401f826205bc0b8813f01623ed4045401780f2094c09881330176360406280bd023a014401f801f002e19246a18027009e014c69b84331a65014609980c3017a02ec0008d81018a014406a8c09203602e4009816303d2047c29b839902f2079415a8ca280a3026c098811d0c9202ac6a18d8502ba35fc01385f308e601440298d4e80f3094c09880bd017600046c080c5023a01e4067809b1a860574013847300a635d204dd01b0135033e06780d5826204746a1815d004e11cc0298d18819f302433381e880f3198c458816e804f009c2cd870100f102be05c837d0a123572056cd0b015706bc6ae4093a03604cc05b807f802603aa03dc0bd0001013621d8f1e805701c401580930272012e2e7802e8063172c017400581aa004c81780a7039a04e4001804b009a0224087807b03860014018407ba132040a026d0991dfe019c081404b805e180c82880890add00c632a87df002e198c60481471886135c5dc8121093e1d8439b80b924162e9a00bc0bd00f605ba002cd81056a350a001c0550176005c08c80031daa023c0528004802f000c76a8055011e3d6400b8ecb01e1005e0018055011e3d6405d8ed50282006483c802f0c061744156857b04a602e434c8159002e1c3472f80af00fe0a2c1138125006202ac0568000802f012c02680dd09a632c2001c0b900050016238810280070154047861500063b2c264812c8007023c02a80bb015a000c00280cf1412040c83c811b1aba005c46c40cf820a399c6b540ad838e399c0788d6b1d96041200ac01501aa039202ac0bb00a901b6789840d00d9015673380ad00aa04640814055815a015483c810280ab02b402a806188f600640814055815a0514056808f019e01842d682c300aa05040928d670032064c23b8f0b02f9015602a810280c31a84156825301b2023c05980611df623ac0b980ad019e040c73180191d82429416340d9815a050401785d10b6e320c025869902b23dd4057c1292456350a056c0ad081a173c04786151cce142c6bf80d901e2074494b40ad811e033c059802f015e1a84056806d02623c5c30a812d81b2174c6bf40ad815a04b45ae90c103863c1a096c02f01d235fc66780fb188607e44d040ad805e02b2057c02f011e02bc056c0c7029202b2057c0b9055a00bc0478615109e02bc09681491a863d9c078412d81b235fc2c980af0eee05246a887e7192502be26083d10c4501b603680ae815b399c078408f814e034a00bc3a5011e02b48b580168233194c052802e8127024c6be411381a203bc22083f70d1a132a048c2cb012101162218118803b0304022400f803a003a088c1bb001d))) (q (q (ReplayFast.packedGroup 5 0x6e05d8c42802b000c6c04011817200144ca8005133601340088015000a251200ac0050002005489a899c802b001400a89990b56002400bc1211ad500460088015800200141db88d512650046002801512d2004403140158176001418589a08017001400540138176012a007c005001d00463d38046801b00144cd8c2b062a311a005c0c5007100261de80f2800f15240bf84e702a214dc0a5837f012628a434080f4800b04e40038005018a1014073810701de3d1c0858e86800f0304002802d017203b4009800b0012094c003800d06fa03341948d46800f094c09880ff0266004c053800505f2043c00880eb01c6001c020866b0066021483e89508013002c098810b01fe04cc05c8013014e0304076800505f2005400b810f01d6001c00880e300660022008c005018204cc00982f9021e04c407f80eb000e029c34c801108d6007c2d18084802f004c0608005001a367c7728ebd002e006c2d18433017d006e01683770535005e01680010652026400b400b8172004c053802d0002001417c80150146002c00b801b03e200a40c080f706fa34bc0bf8ac0803700b4000801500a20c2c032400b800a0304076843b087e10d404b80a30026029c17c800b0d321a74006810f0cd63df400d845501d6024200dc00505f2043c04b80a3005a0304295918d00f2327c8b0824f1cf9002e06080ed000a002c071800c8017001406080b901da10fc04b80a30026029c17c8d9f1ea61a8400d802100164632010c00505f2043c6cf802d06a20aec080824d1cf9006e00280a3005a0be4777803c802f2b345b7855d16e100560538005005a037c2f78a25021242a4051808b002a3572008c0750a55002601380171aea001400d805d0012110403980a3002206b42548d5d034e342c6bf814f0b661d146a18e5f1ed2333c74a80d28023005c6be4009802e35f46ba801b00ba05dc0138009000a06b42548d5d034e324c685814f017610f47b287451ad6350c72180110b4200d40b28d51092217cc6c2401b9a4e005c06d8017000a002464980a3012e02ec00d80ef000a3d1c8c28112803700b40848198802335d402f80050b92006c0ab874b0e2610f4013802109e6129c69882550021008600d8d75004e13cc02f80050b92055c3a28e43087a00840408dce8043001405191848037139c01340178012324c00280a3002e00b46ae80b906f5005e002802b0146031433d8d8706d2082a00ac1550f020662004cd75000a00b403b8009004e006c0988133002a008c0a08021212607f400b806f008644c47a4402380ee04cc0168e6900460a2c0208f5123e244c41e5837a804701dc6a885c900a6) (ReplayFast.packedGroup 3 0x2a7a00cc01f154100560098003003200040708015027a2a5200cc08f003a0baa00ac0fb003a362400c80150c8a362a009c003004500360d0800d006e00b401a8067075e03f4030400d9022004a003c0fb1afd000e00181dd004a333c013802b1729000e05c800d075a001c0ee804d000200cc6498003007201647aa8c28800f029c00680d3003a031400080b91856001c018400d809a0ed41e3800111aa02ec0064005800a0152008c16b002100e600288b2806b00143c9403380fa0042018c005021900be6bb8010805b0014054402b81920042013c0cb0021009600280e8804702ec42e4021817630c200fc3150021)) (q (ReplayFast.packedGroup 2 0xc2002c00901c2001c070800500d60122002c0030012038401981dd03422c0c0a88c93000600e40028cc5003e0042004c02106ce0edc017801a8007000c004800d226a02c406f8028801b000c00780008013000c0078001001a000e00a8003226a02e401840038012004c00180b9000e176400c8017003e) (ReplayFast.packedGroup 1 0x23c00e80010172002400180050016001a002c00901ae000e001800515f900260048005800a007c0114009951e001600280078e9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27868 : (runProg 6 (evenMask 217) (s27868,get4 s27868 0) p27868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h40 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s27868 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4107,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z4972 u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1789,(R (R (R Z5589 u27 27) u91 91) u102 102),Z1789,Z1789⟩,(R Z2678 u124 124)⟩,⟨⟨Z162,(R Z4336 u102 102),Z162,Z162⟩,⟨Z1019,(R (R Z5115 u27 27) u91 91),Z1019,Z1019⟩,⟨(R u103 Z2029 103),(R (R Z6756 u40 40) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u60 Z3056 60)⟩,⟨⟨Z331,(R Z4606 u102 102),Z331,Z331⟩,⟨(R u24 Z1211 24),(R (R (R Z5249 u27 27) u91 91) u102 102),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2275,(R (R Z7173 u16 16) u80 80),Z2275,Z2275⟩,Z3489⟩,⟨⟨Z521,(R Z4819 u106 106),Z521,Z521⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5426,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2514 113),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R Z4163 u106 106),Z35,Z35⟩,⟨Z906,(R Z5005 u106 106),Z906,Z906⟩,⟨Z1828,(R Z5633 u106 106),Z1828,Z1828⟩,Z2764⟩,⟨⟨Z185,Z4406,Z185,Z185⟩,⟨(R u93 Z1070 93),(R Z5141 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2161,Z6807,Z2161,Z2161⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R u24 Z356 24),(R (R Z4739 u27 27) u91 91),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1299 93),(R Z5281 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2314 109),(R (R Z7269 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3564⟩,⟨⟨Z565,(R (R Z4845 u27 27) u91 91),Z565,Z565⟩,⟨(R u93 Z1529 93),(R Z5457 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),Z7516,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4212,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u27 27),Z5059,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1865 u104 104),(R (R (R Z5675 u27 27) u91 91) u102 102),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2840⟩,⟨⟨(R Z244 u77 77),(R (R (R Z4488 u27 27) u91 91) u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1139,(R (R Z5196 u27 27) u91 91),Z1139,Z1139⟩,⟨Z2223,Z6863,Z2223,Z2223⟩,Z3325⟩,⟨⟨(R u65 Z446 65),Z4770,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z5335,Z1347,Z1347⟩,⟨(R u45 Z2383 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3641⟩,⟨⟨Z594,(R (R Z4909 u27 27) u91 91),Z594,Z594⟩,⟨(R u93 Z1582 93),Z5510,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2587 49),Z7715,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4266 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z996 24),Z5088,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1947 u40 40),(R Z5734 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R Z2942 u125 125)⟩,⟨⟨Z290,Z4536,Z290,Z290⟩,⟨Z1190,Z5224,Z1190,Z1190⟩,⟨(R u60 Z2248 60),(R (R Z7011 u40 40) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3427⟩,⟨⟨Z491,Z4794,Z491,Z491⟩,⟨(R u60 Z1429 60),Z5377,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7438 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3715⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4940 u27 27) u91 91),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1727,Z5537,Z1727,Z1727⟩,⟨Z2628,(R (R Z7799 u40 40) u104 104),Z2628,Z2628⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4979 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1798 103),(R (R Z5594 u27 27) u91 91),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u49 Z2694 49)⟩,⟨⟨Z173,Z4356,Z173,Z173⟩,⟨Z1029,Z5121,Z1029,Z1029⟩,⟨(R u109 Z2121 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u103 Z335 103),(R Z4652 u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1215 24),(R (R Z5254 u27 27) u91 91),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7193 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3496⟩,⟨⟨Z542,Z4827,Z542,Z542⟩,⟨(R u93 Z1489 93),Z5433,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4174,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z5015,Z921,Z921⟩,⟨Z1838,(R (R (R Z5654 u27 27) u91 91) u102 102),Z1838,Z1838⟩,(R u126 Z2775 126)⟩,⟨⟨Z189,Z4426,Z189,Z189⟩,⟨(R u93 Z1083 93),(R Z5150 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2198,Z6812,Z2198,Z2198⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4744 u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1316,Z5298,Z1316,Z1316⟩,⟨(R u109 Z2322 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3591⟩,⟨⟨Z573,Z4854,Z573,Z573⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5466 u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2552 113),(R (R Z7605 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4227 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z983 u91 91),Z5063,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1869 u104 104),(R (R Z5693 u27 27) u91 91),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u24 Z2853 24)⟩,⟨⟨Z261,(R (R Z4493 u27 27) u91 91),Z261,Z261⟩,⟨(R Z1143 u88 88),(R Z5201 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2235,(R (R Z6932 u16 16) u80 80),Z2235,Z2235⟩,Z3337⟩,⟨⟨Z465,Z4774,Z465,Z465⟩,⟨Z1354,Z5347,Z1354,Z1354⟩,⟨(R u45 Z2395 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3649⟩,⟨⟨Z601,(R Z4914 u106 106),Z601,Z601⟩,⟨(R (R Z1629 u16 16) u64 64),Z5516,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z7743 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4286 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1000 24),(R Z5093 u102 102),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u103 Z2015 103),(R Z5757 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z297 u102 102),(R Z4564 u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1197 u88 88),Z5229,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2253,(R (R Z7071 u16 16) u80 80),Z2253,Z2253⟩,Z3451⟩,⟨⟨Z502,(R (R Z4801 u27 27) u91 91),Z502,Z502⟩,⟨(R u60 Z1433 60),(R Z5386 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u128 Z2473 128),(R (R Z7444 u16 16) u80 80),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3725⟩,⟨⟨Z715,Z4952,Z715,Z715⟩,⟨Z1736,Z5546,Z1736,Z1736⟩,⟨(R u60 Z2648 60),(R (R Z7804 u40 40) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R (R Z4075 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4143 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4991 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1810 103),Z5602,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2720 113)⟩,⟨⟨Z177,(R (R Z4375 u27 27) u91 91),Z177,Z177⟩,⟨(R Z1036 u88 88),(R (R Z5128 u27 27) u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2150,(R (R Z6784 u16 16) u80 80),Z2150,Z2150⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u103 Z342 103),(R Z4659 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1219 24),Z5262,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u45 Z2297 45),(R (R Z7219 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3505⟩,⟨⟨Z551,Z4833,Z551,Z551⟩,⟨(R u29 Z1501 29),(R (R Z5443 u27 27) u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4194,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z5023 u102 102),Z926,Z926⟩,⟨Z1848,(R (R Z5659 u27 27) u91 91),Z1848,Z1848⟩,(R u63 Z2796 63)⟩,⟨⟨Z193,Z4454,Z193,Z193⟩,⟨(R u24 Z1099 24),(R Z5161 u102 102),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2209,(R (R Z6840 u40 40) u104 104),Z2209,Z2209⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4755,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1333,Z5316,Z1333,Z1333⟩,⟨(R u45 Z2331 45),(R (R Z7354 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3615⟩,⟨⟨Z580,(R (R Z4869 u102 102) u106 106),Z580,Z580⟩,⟨Z1553,(R Z5475 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2557 113),Z7694,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4235,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u91 91),Z5068,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u45 Z1880 45),(R Z5710 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u128 Z2871 128)⟩,⟨⟨Z265,(R (R Z4498 u27 27) u91 91),Z265,Z265⟩,⟨(R Z1147 u88 88),Z5209,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2239,(R (R Z6939 u16 16) u80 80),Z2239,Z2239⟩,Z3357⟩,⟨⟨Z472,Z4784,Z472,Z472⟩,⟨Z1358,(R (R Z5357 u27 27) u91 91),Z1358,Z1358⟩,⟨(R u109 Z2412 109),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3672⟩,⟨⟨Z611,Z4926,Z611,Z611⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5525 u27 27) u91 91) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7769 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4014 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4314,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,(R (R Z5103 u27 27) u91 91),Z1004,Z1004⟩,⟨(R u103 Z2021 103),Z5779,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z302,(R (R Z4594 u102 102) u106 106),Z302,Z302⟩,⟨(R u24 Z1203 24),Z5236,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2257,(R (R Z7078 u16 16) u80 80),Z2257,Z2257⟩,Z3456⟩,⟨⟨(R Z509 u106 106),(R Z4806 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1456,Z5404,Z1456,Z1456⟩,⟨(R u113 Z2506 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3738⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4957 u102 102),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5554 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,Z2664,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4152,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,(R (R Z4997 u27 27) u91 91),Z883,Z883⟩,⟨Z1821,Z5613,Z1821,Z1821⟩,Z2757⟩,⟨⟨Z181,Z4383,Z181,Z181⟩,⟨(R Z1040 u88 88),(R (R Z5133 u27 27) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2157,Z6793,Z2157,Z2157⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R u103 Z346 103),Z4735,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1224 24),(R Z5270 u106 106),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u45 Z2303 45),(R (R Z7257 u40 40) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3545⟩,⟨⟨(R Z561 u91 91),(R (R (R Z4840 u27 27) u91 91) u102 102),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1506 29),(R (R Z5448 u27 27) u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4207 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,(R Z5038 u106 106),Z933,Z933⟩,⟨Z1858,(R (R Z5667 u27 27) u91 91),Z1858,Z1858⟩,(R u103 Z2823 103)⟩,⟨⟨(R u65 Z226 65),(R (R Z4472 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1120,Z5179,Z1120,Z1120⟩,⟨Z2219,(R (R Z6858 u40 40) u104 104),Z2219,Z2219⟩,Z3319⟩,⟨⟨(R u1 Z420 1),Z4763,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1342,Z5329,Z1342,Z1342⟩,⟨(R u45 Z2338 45),(R (R Z7372 u40 40) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3620⟩,⟨⟨Z589,(R Z4884 u106 106),Z589,Z589⟩,⟨(R u29 Z1567 29),(R Z5490 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R (R Z7707 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4254,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,(R (R Z5076 u27 27) u91 91),Z992,Z992⟩,⟨Z1931,(R Z5719 u102 102),Z1931,Z1931⟩,(R u113 Z2927 113)⟩,⟨⟨Z281,(R Z4526 u106 106),Z281,Z281⟩,⟨(R u24 Z1158 24),(R Z5215 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2243,(R (R Z6963 u40 40) u104 104),Z2243,Z2243⟩,Z3390⟩,⟨⟨Z483,Z4788,Z483,Z483⟩,⟨Z1425,(R Z5366 u106 106),Z1425,Z1425⟩,⟨Z2435,(R (R Z7421 u16 16) u80 80),Z2435,Z2435⟩,Z3707⟩,⟨⟨(R Z616 u80 80),Z4933,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5532,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7773 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4034⟩⟩,⟨⟨⟨Z150,(R (R Z4324 u27 27) u91 91),Z150,Z150⟩,⟨(R u24 Z1008 24),(R Z5108 u106 106),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5838 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨(R Z323 u39 39),(R Z4600 u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1207 24),Z5241,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u60 Z2261 60),(R (R Z7129 u40 40) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3463⟩,⟨⟨Z513,(R (R Z4814 u27 27) u91 91),Z513,Z513⟩,⟨(R (R Z1463 u91 91) u124 124),Z5420,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u113 Z2510 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3758⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4967 u27 27) u91 91),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,Z2673,(R Z4096 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4108,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z4973,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1791 u39 39),(R (R (R Z5591 u27 27) u91 91) u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2679 u124 124)⟩,⟨⟨Z164,Z4350,Z164,Z164⟩,⟨Z1023,Z5116,Z1023,Z1023⟩,⟨Z2083,Z6766,Z2083,Z2083⟩,(R u60 Z3060 60)⟩,⟨⟨Z332,(R Z4608 u102 102),Z332,Z332⟩,⟨(R u24 Z1212 24),(R (R (R Z5251 u27 27) u91 91) u106 106),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2277,(R (R Z7180 u40 40) u104 104),Z2277,Z2277⟩,Z3491⟩,⟨⟨Z534,Z4821,Z534,Z534⟩,⟨(R u93 Z1484 93),Z5427,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4166,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,Z5006,Z907,Z907⟩,⟨Z1832,(R Z5634 u106 106),Z1832,Z1832⟩,(R u126 Z2769 126)⟩,⟨⟨Z186,Z4408,Z186,Z186⟩,⟨(R u93 Z1076 93),Z5142,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2162,Z6809,Z2162,Z2162⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u24 Z359 24),Z4740,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1304 u91 91),(R Z5292 u106 106),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2315 109),(R (R Z7270 u40 40) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3566⟩,⟨⟨Z567,Z4849,Z567,Z567⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5458,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2549 113),Z7582,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4215,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z968,Z5060,Z968,Z968⟩,⟨(R Z1866 u104 104),(R (R (R Z5676 u27 27) u91 91) u102 102),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2841⟩,⟨⟨Z247,(R (R Z4489 u27 27) u91 91),Z247,Z247⟩,⟨Z1140,Z5197,Z1140,Z1140⟩,⟨Z2224,(R (R Z6886 u16 16) u80 80),Z2224,Z2224⟩,Z3328⟩,⟨⟨(R u65 Z447 65),Z4771,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R (R Z5340 u27 27) u91 91),Z1348,Z1348⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3642⟩,⟨⟨Z595,Z4910,Z595,Z595⟩,⟨(R u93 Z1593 93),Z5511,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),(R (R Z7733 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4268 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z997,Z5089,Z997,Z997⟩,⟨(R Z1948 u40 40),Z5738,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2946⟩,⟨⟨Z294,Z4538,Z294,Z294⟩,⟨Z1193,Z5225,Z1193,Z1193⟩,⟨Z2249,(R (R Z7012 u40 40) u104 104),Z2249,Z2249⟩,Z3433⟩,⟨⟨Z496,Z4795,Z496,Z496⟩,⟨Z1430,Z5378,Z1430,Z1430⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7439 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3716⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4941,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1729,Z5538,Z1729,Z1729⟩,⟨(R u60 Z2645 60),(R (R Z7800 u40 40) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,Z5598,Z1800,Z1800⟩,(R u113 Z2708 113)⟩,⟨⟨Z174,Z4370,Z174,Z174⟩,⟨Z1030,Z5122,Z1030,Z1030⟩,⟨(R u109 Z2122 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u103 Z336 103),(R Z4654 u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1216 24),Z5258,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3498⟩,⟨⟨Z543,Z4828,Z543,Z543⟩,⟨(R u93 Z1490 93),(R Z5434 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4175,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,Z5016,Z922,Z922⟩,⟨(R Z1839 u40 40),(R (R (R Z5656 u27 27) u91 91) u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u126 Z2778 126)⟩,⟨⟨Z190,Z4449,Z190,Z190⟩,⟨Z1091,(R (R Z5158 u102 102) u106 106),Z1091,Z1091⟩,⟨Z2199,(R (R Z6831 u40 40) u104 104),Z2199,Z2199⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4745,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1321,Z5299,Z1321,Z1321⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7323,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3596⟩,⟨⟨Z574,Z4855,Z574,Z574⟩,⟨(R u93 Z1534 93),Z5468,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),(R (R Z7607 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3880⟩⟩,⟨⟨⟨Z87,(R Z4228 u106 106),Z87,Z87⟩,⟨(R Z984 u91 91),(R Z5064 u102 102),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R Z1870 u104 104),(R (R Z5694 u27 27) u91 91),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨Z262,(R (R Z4494 u27 27) u91 91),Z262,Z262⟩,⟨(R Z1144 u88 88),Z5202,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2236,(R (R Z6933 u16 16) u80 80),Z2236,Z2236⟩,Z3339⟩,⟨⟨Z466,(R Z4775 u102 102),Z466,Z466⟩,⟨Z1355,Z5348,Z1355,Z1355⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7408 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3651⟩,⟨⟨Z605,Z4915,Z605,Z605⟩,⟨(R u128 Z1639 128),(R (R Z5521 u27 27) u91 91),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2602 113),(R (R Z7744 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4002 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4292,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1001 24),Z5096,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z2016 103),(R Z5768 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z298 u102 102),Z4568,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1198 u88 88),Z5230,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u60 Z2254 60),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3452⟩,⟨⟨Z506,Z4802,Z506,Z506⟩,⟨Z1450,(R Z5397 u106 106),Z1450,Z1450⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3726⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4953,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1737,Z5547,Z1737,Z1737⟩,⟨Z2651,(R (R Z7805 u40 40) u104 104),Z2651,Z2651⟩,(R (R Z4076 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4144 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4992 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,Z5603,Z1815,Z1815⟩,(R Z2731 u125 125)⟩,⟨⟨Z178,(R (R Z4376 u27 27) u91 91),Z178,Z178⟩,⟨(R Z1037 u88 88),(R (R (R Z5129 u27 27) u91 91) u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2151,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z2151,Z2151⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z343,Z4675,Z343,Z343⟩,⟨(R u24 Z1220 24),Z5263,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u45 Z2298 45),(R (R Z7240 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3506⟩,⟨⟨Z556,Z4834,Z556,Z556⟩,⟨(R u29 Z1502 29),(R (R Z5444 u27 27) u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4198,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R Z5024 u102 102),Z927,Z927⟩,⟨Z1852,(R (R (R Z5663 u27 27) u91 91) u102 102),Z1852,Z1852⟩,(R Z2810 u39 39)⟩,⟨⟨Z194,Z4455,Z194,Z194⟩,⟨(R u24 Z1107 24),(R Z5172 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2210,(R (R Z6848 u40 40) u104 104),Z2210,Z2210⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4756 u27 27) u91 91),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1335,Z5321,Z1335,Z1335⟩,⟨(R u45 Z2333 45),(R (R Z7362 u40 40) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3616⟩,⟨⟨Z581,(R Z4871 u102 102),Z581,Z581⟩,⟨(R u29 Z1555 29),(R Z5476 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),(R (R Z7697 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4238,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z5069,Z989,Z989⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5711,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u128 Z2877 128)⟩,⟨⟨Z267,(R (R Z4500 u27 27) u91 91),Z267,Z267⟩,⟨Z1148,(R (R Z5210 u27 27) u91 91),Z1148,Z1148⟩,⟨Z2240,(R (R Z6940 u16 16) u80 80),Z2240,Z2240⟩,Z3359⟩,⟨⟨Z475,Z4785,Z475,Z475⟩,⟨Z1359,(R (R Z5358 u27 27) u91 91),Z1359,Z1359⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7416 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3674⟩,⟨⟨(R Z612 u80 80),(R Z4928 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5526 u27 27) u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z7770 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4316,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z5104,Z1005,Z1005⟩,⟨(R u103 Z2022 103),(R (R Z5796 u102 102) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z305,(R (R Z4595 u102 102) u106 106),Z305,Z305⟩,⟨(R u24 Z1204 24),Z5237,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u60 Z2258 60),(R (R Z7079 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3458⟩,⟨⟨(R Z510 u106 106),Z4808,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1460 u91 91),Z5408,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u113 Z2507 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3739⟩,⟨⟨(R Z722 u77 77),(R Z4959 u106 106),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1761 u102 102),(R Z5566 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2666,(R Z4086 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4154 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,(R (R Z4998 u27 27) u91 91),Z894,Z894⟩,⟨Z1822,(R (R Z5618 u102 102) u106 106),Z1822,Z1822⟩,(R Z2758 u62 62)⟩,⟨⟨Z182,(R Z4386 u102 102),Z182,Z182⟩,⟨(R Z1041 u88 88),(R (R Z5134 u27 27) u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2158,Z6795,Z2158,Z2158⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨Z347,Z4736,Z347,Z347⟩,⟨(R Z1278 u27 27),Z5273,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 Z2306 45),(R (R Z7265 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3546⟩,⟨⟨(R Z562 u91 91),(R (R (R Z4842 u27 27) u91 91) u106 106),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1508 29),(R (R Z5449 u27 27) u91 91),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z7490,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4208 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z5042,Z934,Z934⟩,⟨Z1859,(R (R Z5668 u27 27) u91 91),Z1859,Z1859⟩,(R u103 Z2829 103)⟩,⟨⟨(R u65 Z227 65),(R (R Z4476 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,Z5193,Z1127,Z1127⟩,⟨Z2220,(R (R Z6859 u40 40) u104 104),Z2220,Z2220⟩,Z3320⟩,⟨⟨(R u65 Z434 65),Z4764,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5330,Z1343,Z1343⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7374 u40 40) u104 104),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3632⟩,⟨⟨(R Z590 u16 16),(R Z4885 u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5495,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2577 49),(R (R Z7708 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4256,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z993,(R Z5081 u106 106),Z993,Z993⟩,⟨Z1943,(R Z5720 u102 102),Z1943,Z1943⟩,(R u113 Z2928 113)⟩,⟨⟨Z284,Z4530,Z284,Z284⟩,⟨Z1167,Z5216,Z1167,Z1167⟩,⟨(R u60 Z2245 60),(R (R Z7001 u40 40) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3417⟩,⟨⟨Z484,Z4789,Z484,Z484⟩,⟨(R u60 Z1426 60),Z5367,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7435 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3708⟩,⟨⟨(R Z617 u80 80),Z4937,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5533 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7774 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4036⟩⟩,⟨⟨⟨Z158,Z4326,Z158,Z158⟩,⟨Z1009,Z5109,Z1009,Z1009⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5839 u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,⟨⟨Z328,(R Z4602 u102 102),Z328,Z328⟩,⟨(R u24 Z1208 24),Z5243,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u60 Z2262 60),(R (R Z7137 u40 40) u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3465⟩,⟨⟨Z516,Z4815,Z516,Z516⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5422 u102 102),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u113 Z2511 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4968,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1786 u39 39),Z5577,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R Z2675 u124 124),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4974,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u103 Z1796 103),(R (R Z5592 u27 27) u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2680 u124 124)⟩,⟨⟨Z166,Z4354,Z166,Z166⟩,⟨Z1024,Z5117,Z1024,Z1024⟩,⟨(R u45 Z2084 45),Z6770,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u103 Z333 103),(R Z4649 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1213 24),(R (R Z5252 u27 27) u91 91),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2286,(R (R Z7189 u16 16) u80 80),Z2286,Z2286⟩,Z3493⟩,⟨⟨(R Z536 u27 27),Z4822,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1485 93),(R (R Z5431 u27 27) u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4170,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,Z5007,Z908,Z908⟩,⟨Z1833,Z5639,Z1833,Z1833⟩,(R u126 Z2771 126)⟩,⟨⟨Z187,(R (R Z4422 u27 27) u91 91),Z187,Z187⟩,⟨(R u93 Z1077 93),Z5143,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2189,(R (R Z6810 u40 40) u104 104),Z2189,Z2189⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u24 Z365 24),Z4741,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1307,(R Z5293 u106 106),Z1307,Z1307⟩,⟨(R u109 Z2318 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3570⟩,⟨⟨Z568,(R Z4850 u102 102),Z568,Z568⟩,⟨(R u93 Z1531 93),Z5459,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),(R (R Z7589 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R (R Z5061 u27 27) u91 91),Z969,Z969⟩,⟨(R Z1867 u104 104),(R (R (R Z5688 u27 27) u91 91) u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u24 Z2844 24)⟩,⟨⟨Z255,(R (R Z4491 u27 27) u91 91),Z255,Z255⟩,⟨Z1141,Z5198,Z1141,Z1141⟩,⟨Z2225,(R (R Z6902 u16 16) u80 80),Z2225,Z2225⟩,Z3333⟩,⟨⟨(R Z455 u77 77),(R (R Z4772 u27 27) u91 91),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1349,Z5341,Z1349,Z1349⟩,⟨(R u45 Z2386 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3644⟩,⟨⟨Z599,Z4911,Z599,Z599⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5512 u102 102),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2589 49),(R (R Z7741 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4270,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z998,(R (R Z5090 u27 27) u91 91),Z998,Z998⟩,⟨Z1949,Z5739,Z1949,Z1949⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z295 u102 102),(R Z4556 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1195 u88 88),(R Z5226 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u60 Z2250 60),(R (R Z7038 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3434⟩,⟨⟨Z497,Z4799,Z497,Z497⟩,⟨(R u60 Z1431 60),(R Z5384 u102 102),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7440 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3719⟩,⟨⟨(R Z696 u13 13),Z4942,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1730,(R Z5542 u102 102),Z1730,Z1730⟩,⟨(R u60 Z2646 60),(R (R Z7801 u40 40) u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4981,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1808 103),(R Z5599 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2714 113)⟩,⟨⟨Z175,(R (R Z4373 u27 27) u91 91),Z175,Z175⟩,⟨Z1031,Z5123,Z1031,Z1031⟩,⟨(R u109 Z2128 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3068 60)⟩,⟨⟨Z340,(R Z4655 u106 106),Z340,Z340⟩,⟨(R u24 Z1217 24),(R Z5259 u102 102),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z2293 u124 124),(R (R Z7195 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3500⟩,⟨⟨Z545,(R Z4829 u102 102),Z545,Z545⟩,⟨(R u93 Z1493 93),(R Z5436 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4176,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,Z5017,Z923,Z923⟩,⟨(R Z1843 u40 40),(R (R Z5657 u27 27) u91 91),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R Z2783 u102 102)⟩,⟨⟨Z191,Z4451,Z191,Z191⟩,⟨Z1095,(R Z5159 u102 102),Z1095,Z1095⟩,⟨Z2204,Z6832,Z2204,Z2204⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4751,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1322,Z5313,Z1322,Z1322⟩,⟨Z2329,(R (R Z7324 u40 40) u104 104),Z2329,Z2329⟩,Z3613⟩,⟨⟨Z575,(R Z4861 u106 106),Z575,Z575⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5469,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2555 113),Z7612,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4230,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,(R Z5066 u106 106),Z985,Z985⟩,⟨Z1871,(R (R Z5698 u27 27) u91 91),Z1871,Z1871⟩,Z2867⟩,⟨⟨Z263,(R (R Z4495 u27 27) u91 91),Z263,Z263⟩,⟨(R Z1145 u88 88),Z5204,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2237,(R (R Z6935 u16 16) u80 80),Z2237,Z2237⟩,Z3351⟩,⟨⟨Z469,(R Z4777 u106 106),Z469,Z469⟩,⟨Z1356,(R (R Z5352 u27 27) u91 91),Z1356,Z1356⟩,⟨(R u109 Z2409 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3656⟩,⟨⟨Z606,Z4923,Z606,Z606⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5522 u27 27) u91 91),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),(R (R Z7745 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4298,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1002 24),Z5097,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z2019 103),(R Z5769 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R Z299 u102 102),Z4575,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1199 u88 88),Z5231,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2255,(R (R Z7075 u16 16) u80 80),Z2255,Z2255⟩,Z3454⟩,⟨⟨(R Z507 u106 106),Z4803,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1451,(R Z5398 u106 106),Z1451,Z1451⟩,⟨(R u49 Z2491 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3733⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4954 u27 27) u91 91),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1754,(R (R Z5552 u102 102) u106 106),Z1754,Z1754⟩,⟨Z2660,(R (R Z7808 u40 40) u104 104),Z2660,Z2660⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4993 u27 27) u91 91) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z5604,Z1818,Z1818⟩,Z2734⟩,⟨⟨Z179,Z4378,Z179,Z179⟩,⟨(R Z1038 u88 88),(R (R (R Z5131 u27 27) u91 91) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2152,(R (R Z6786 u16 16) u80 80),Z2152,Z2152⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u103 Z344 103),Z4733,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1221 24),Z5264,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u45 Z2299 45),Z7241,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3521⟩,⟨⟨(R Z559 u91 91),(R (R Z4838 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1503 29),(R (R (R Z5445 u27 27) u91 91) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4200,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,(R Z5036 u106 106),Z930,Z930⟩,⟨Z1853,(R (R (R Z5665 u27 27) u91 91) u106 106),Z1853,Z1853⟩,(R u103 Z2816 103)⟩,⟨⟨(R u1 Z195 1),(R (R Z4470 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1108 24),(R Z5173 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2212,(R (R Z6856 u40 40) u104 104),Z2212,Z2212⟩,Z3317⟩,⟨⟨Z406,Z4757,Z406,Z406⟩,⟨Z1336,Z5322,Z1336,Z1336⟩,⟨(R u45 Z2334 45),(R (R Z7370 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3618⟩,⟨⟨(R Z587 u16 16),(R Z4872 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5477 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2574,(R (R Z7705 u40 40) u104 104),Z2574,Z2574⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4239,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z990 24),Z5074,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5712,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z275,Z4516,Z275,Z275⟩,⟨(R u24 Z1154 24),Z5211,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2241,(R (R Z6941 u16 16) u80 80),Z2241,Z2241⟩,Z3384⟩,⟨⟨Z477,Z4786,Z477,Z477⟩,⟨Z1413,(R (R Z5359 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u109 Z2421 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3675⟩,⟨⟨(R Z613 u80 80),(R Z4930 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5527 u27 27) u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z7771 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨Z139,(R (R Z4321 u27 27) u91 91),Z139,Z139⟩,⟨(R u24 Z1006 24),Z5105,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 Z2023 103),(R (R Z5797 u102 102) u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z308,(R (R Z4596 u102 102) u106 106),Z308,Z308⟩,⟨(R u24 Z1205 24),(R Z5238 u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u60 Z2259 60),(R (R Z7080 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3460⟩,⟨⟨(R Z511 u106 106),Z4809,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5418,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3741⟩,⟨⟨Z724,Z4960,Z724,Z724⟩,⟨(R Z1762 u106 106),(R Z5567 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2667,(R Z4088 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4156 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z904,Z5002,Z904,Z904⟩,⟨Z1826,(R Z5621 u102 102),Z1826,Z1826⟩,(R Z2760 u62 62)⟩,⟨⟨Z183,Z4400,Z183,Z183⟩,⟨Z1042,Z5138,Z1042,Z1042⟩,⟨Z2159,Z6799,Z2159,Z2159⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨Z353,Z4737,Z353,Z353⟩,⟨(R u93 Z1286 93),(R (R Z5278 u102 102) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7266 u40 40) u104 104),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3547⟩,⟨⟨(R Z563 u91 91),(R (R Z4843 u27 27) u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1527 93),(R (R Z5450 u27 27) u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),Z7494,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4209,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z957 u27 27),Z5047,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1860,(R (R (R (R Z5673 u27 27) u91 91) u102 102) u106 106),Z1860,Z1860⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4479 u27 27) u91 91) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,Z5194,Z1128,Z1128⟩,⟨Z2221,(R (R Z6860 u40 40) u104 104),Z2221,Z2221⟩,Z3321⟩,⟨⟨(R u65 Z440 65),Z4768,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R Z5333 u106 106),Z1344,Z1344⟩,⟨(R u109 Z2359 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3633⟩,⟨⟨(R Z591 u16 16),Z4907,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5499,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2578 49),(R (R Z7709 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4258,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z994 24),Z5082,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1945 u40 40),(R Z5732 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z285,Z4532,Z285,Z285⟩,⟨Z1186,Z5218,Z1186,Z1186⟩,⟨Z2246,(R (R Z7009 u40 40) u104 104),Z2246,Z2246⟩,Z3422⟩,⟨⟨Z486,(R Z4790 u102 102),Z486,Z486⟩,⟨Z1427,Z5368,Z1427,Z1427⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3710⟩,⟨⟨Z671,Z4938,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z7797 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4050⟩⟩,⟨⟨⟨Z159,Z4332,Z159,Z159⟩,⟨Z1017,Z5110,Z1017,Z1017⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6723 u40 40) u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨Z329,(R Z4603 u102 102),Z329,Z329⟩,⟨(R u24 Z1209 24),(R (R Z5247 u27 27) u91 91),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2264,(R (R Z7145 u40 40) u104 104),Z2264,Z2264⟩,Z3467⟩,⟨⟨Z517,Z4816,Z517,Z517⟩,⟨(R Z1465 u124 124),(R Z5424 u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2512 113),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3760⟩,⟨⟨Z767,Z4969,Z767,Z767⟩,⟨(R Z1787 u39 39),(R (R Z5587 u27 27) u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2676 u124 124),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z776 u77 77),Z4975,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u103 Z1797 103),(R (R Z5593 u27 27) u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2682 49)⟩,⟨⟨Z172,Z4355,Z172,Z172⟩,⟨Z1025,(R Z5118 u102 102),Z1025,Z1025⟩,⟨(R u45 Z2090 45),(R (R Z6771 u40 40) u104 104),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u60 Z3062 60)⟩,⟨⟨Z334,(R Z4651 u106 106),Z334,Z334⟩,⟨(R u24 Z1214 24),(R (R Z5253 u27 27) u91 91),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7191 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3495⟩,⟨⟨Z539,(R (R Z4826 u27 27) u91 91),Z539,Z539⟩,⟨(R u93 Z1486 93),Z5432,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4171,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R Z5014 u106 106),Z920,Z920⟩,⟨Z1834,(R (R Z5653 u27 27) u91 91),Z1834,Z1834⟩,Z2773⟩,⟨⟨Z188,(R (R Z4424 u27 27) u91 91),Z188,Z188⟩,⟨(R u93 Z1082 93),(R Z5148 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2197,Z6811,Z2197,Z2197⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z380,(R Z4742 u102 102),Z380,Z380⟩,⟨Z1310,(R Z5294 u106 106),Z1310,Z1310⟩,⟨(R u109 Z2319 109),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3589⟩,⟨⟨Z569,(R Z4852 u106 106),Z569,Z569⟩,⟨(R u93 Z1532 93),Z5460,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),(R (R Z7597 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4220 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z972,Z5062,Z972,Z972⟩,⟨Z1868,(R (R (R Z5689 u27 27) u91 91) u106 106),Z1868,Z1868⟩,(R u24 Z2847 24)⟩,⟨⟨Z256,(R (R Z4492 u27 27) u91 91),Z256,Z256⟩,⟨(R Z1142 u88 88),(R Z5199 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2230,(R (R Z6917 u16 16) u80 80),Z2230,Z2230⟩,Z3335⟩,⟨⟨Z459,Z4773,Z459,Z459⟩,⟨Z1353,(R Z5345 u106 106),Z1353,Z1353⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7405 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3647⟩,⟨⟨Z600,(R Z4912 u102 102),Z600,Z600⟩,⟨Z1606,Z5515,Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R (R Z7742 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3995⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4272,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,Z5091,Z999,Z999⟩,⟨(R Z1950 u40 40),(R (R Z5754 u102 102) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z296 u102 102),(R Z4562 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1196 u88 88),(R Z5228 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u60 Z2252 60),(R (R Z7069 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3437⟩,⟨⟨Z499,Z4800,Z499,Z499⟩,⟨(R u60 Z1432 60),(R Z5385 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u128 Z2467 128),(R (R Z7441 u16 16) u80 80),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3722⟩,⟨⟨Z714,Z4947,Z714,Z714⟩,⟨Z1735,(R Z5544 u106 106),Z1735,Z1735⟩,⟨Z2647,(R (R Z7803 u40 40) u104 104),Z2647,Z2647⟩,(R (R Z4074 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4142 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4985,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1809 103),(R Z5601 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2719 113)⟩,⟨⟨Z176,(R (R Z4374 u27 27) u91 91),Z176,Z176⟩,⟨Z1035,(R (R Z5127 u27 27) u91 91),Z1035,Z1035⟩,⟨(R Z2133 u106 106),(R (R Z6783 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u103 Z341 103),(R Z4657 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1218 24),(R Z5261 u106 106),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7196 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3503⟩,⟨⟨Z547,(R Z4831 u106 106),Z547,Z547⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5437,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2522,(R (R Z7472 u16 16) u80 80),Z2522,Z2522⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4192,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R (R Z5022 u102 102) u106 106),Z924,Z924⟩,⟨Z1847,(R (R Z5658 u27 27) u91 91),Z1847,Z1847⟩,Z2787⟩,⟨⟨Z192,Z4453,Z192,Z192⟩,⟨(R u24 Z1098 24),(R Z5160 u102 102),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2207,Z6833,Z2207,Z2207⟩,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4754,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1327,Z5314,Z1327,Z1327⟩,⟨(R u45 Z2330 45),(R (R Z7345 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3614⟩,⟨⟨Z579,Z4864,Z579,Z579⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5474 u102 102) u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2556 113),(R (R Z7689 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4232,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z986 u91 91),Z5067,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 Z1879 45),(R Z5708 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u128 Z2868 128)⟩,⟨⟨Z264,(R (R Z4496 u27 27) u91 91),Z264,Z264⟩,⟨Z1146,Z5208,Z1146,Z1146⟩,⟨Z2238,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z2238,Z2238⟩,Z3352⟩,⟨⟨Z471,Z4780,Z471,Z471⟩,⟨Z1357,(R (R (R Z5354 u27 27) u91 91) u102 102),Z1357,Z1357⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7414 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3671⟩,⟨⟨Z607,(R (R Z4925 u27 27) u91 91),Z607,Z607⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5523 u27 27) u91 91) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7746 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4300,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,Z5098,Z1003,Z1003⟩,⟨(R u103 Z2020 103),(R Z5770 u106 106),(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2999⟩,⟨⟨Z300,Z4576,Z300,Z300⟩,⟨(R u24 Z1202 24),(R (R Z5235 u27 27) u91 91),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u60 Z2256 60),(R (R Z7076 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3455⟩,⟨⟨(R Z508 u106 106),(R Z4804 u102 102),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1453,(R Z5399 u106 106),Z1453,Z1453⟩,⟨(R u49 Z2505 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4955,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5553 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2661,(R (R Z7809 u40 40) u104 104),Z2661,Z2661⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4148,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4996 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,(R Z5610 u106 106),Z1820,Z1820⟩,Z2750⟩,⟨⟨Z180,Z4380,Z180,Z180⟩,⟨Z1039,(R (R Z5132 u27 27) u91 91),Z1039,Z1039⟩,⟨Z2156,(R (R Z6787 u16 16) u80 80),Z2156,Z2156⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u103 Z345 103),Z4734,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1222 24),(R Z5268 u102 102),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u45 Z2302 45),(R (R Z7249 u40 40) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3531⟩,⟨⟨Z560,(R (R Z4839 u27 27) u91 91),Z560,Z560⟩,⟨(R u29 Z1505 29),(R (R (R Z5447 u27 27) u91 91) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4206 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R Z5037 u106 106),Z932,Z932⟩,⟨Z1854,(R (R Z5666 u27 27) u91 91),Z1854,Z1854⟩,(R u103 Z2819 103)⟩,⟨⟨(R u65 Z221 65),(R (R Z4471 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1111 24),(R Z5174 u106 106),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2217,(R (R Z6857 u40 40) u104 104),Z2217,Z2217⟩,Z3318⟩,⟨⟨(R u1 Z408 1),(R Z4761 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1337,(R (R Z5328 u27 27) u91 91),Z1337,Z1337⟩,⟨(R u45 Z2336 45),(R (R Z7371 u40 40) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3619⟩,⟨⟨(R Z588 u16 16),(R Z4883 u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5488 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2575,(R (R Z7706 u40 40) u104 104),Z2575,Z2575⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4240,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,Z5075,Z991,Z991⟩,⟨Z1930,(R (R Z5718 u102 102) u106 106),Z1930,Z1930⟩,(R u113 Z2921 113)⟩,⟨⟨Z276,(R Z4520 u102 102),Z276,Z276⟩,⟨(R u24 Z1155 24),(R Z5213 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2242,(R (R Z6943 u16 16) u80 80),Z2242,Z2242⟩,Z3385⟩,⟨⟨Z478,(R (R Z4787 u27 27) u91 91),Z478,Z478⟩,⟨Z1424,Z5363,Z1424,Z1424⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7419 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3677⟩,⟨⟨(R Z614 u80 80),Z4931,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5528 u27 27) u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7772 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4028⟩⟩,⟨⟨⟨Z141,(R (R Z4322 u27 27) u91 91),Z141,Z141⟩,⟨(R u24 Z1007 24),(R Z5106 u102 102),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5798 u102 102) u106 106),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z317,(R Z4597 u102 102),Z317,Z317⟩,⟨(R u24 Z1206 24),(R Z5240 u106 106),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2260,(R (R Z7099 u40 40) u104 104),Z2260,Z2260⟩,Z3462⟩,⟨⟨Z512,Z4813,Z512,Z512⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5419 u27 27) u91 91),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u113 Z2509 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3756⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4966,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5568 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z2670,(R Z4095 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4162 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,(R Z5003 u102 102),Z905,Z905⟩,⟨Z1827,(R Z5632 u106 106),Z1827,Z1827⟩,(R u126 Z2762 126)⟩,⟨⟨Z184,Z4402,Z184,Z184⟩,⟨Z1065,(R Z5139 u102 102),Z1065,Z1065⟩,⟨Z2160,Z6800,Z2160,Z2160⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z354,Z4738,Z354,Z354⟩,⟨(R u93 Z1287 93),(R Z5279 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2313 109),(R (R Z7267 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3555⟩,⟨⟨(R Z564 u91 91),(R (R Z4844 u27 27) u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1528 93),(R Z5455 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),Z7495,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4210,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z959,Z5058,Z959,Z959⟩,⟨Z1864,(R (R (R Z5674 u27 27) u91 91) u102 102),Z1864,Z1864⟩,(R Z2835 u127 127)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4487 u27 27) u91 91) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z5195,Z1131,Z1131⟩,⟨Z2222,(R (R Z6861 u40 40) u104 104),Z2222,Z2222⟩,Z3323⟩,⟨⟨(R u65 Z441 65),Z4769,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,Z5334,Z1345,Z1345⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7400 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3639⟩,⟨⟨Z593,Z4908,Z593,Z593⟩,⟨(R u93 Z1581 93),(R (R Z5509 u27 27) u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),Z7712,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4260,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z995 24),Z5083,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1946 u40 40),(R Z5733 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u113 Z2939 113)⟩,⟨⟨Z287,Z4534,Z287,Z287⟩,⟨Z1187,(R (R Z5223 u27 27) u91 91),Z1187,Z1187⟩,⟨Z2247,(R (R Z7010 u40 40) u104 104),Z2247,Z2247⟩,Z3424⟩,⟨⟨Z488,(R Z4792 u106 106),Z488,Z488⟩,⟨(R u60 Z1428 60),Z5376,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7437 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3713⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4939,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1723,Z5536,Z1723,Z1723⟩,⟨Z2626,(R (R Z7798 u40 40) u104 104),Z2626,Z2626⟩,Z4058⟩⟩,⟨⟨⟨Z160,(R Z4334 u102 102),Z160,Z160⟩,⟨Z1018,Z5111,Z1018,Z1018⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6749 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u103 Z330 103),(R Z4604 u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1210 24),(R (R Z5248 u27 27) u91 91),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2273,(R (R Z7146 u40 40) u104 104),Z2273,Z2273⟩,Z3488⟩,⟨⟨Z519,(R Z4817 u102 102),Z519,Z519⟩,⟨(R u29 Z1468 29),Z5425,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3761⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4970 u102 102),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R Z1788 u39 39),(R (R Z5588 u27 27) u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2677,Z4106⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27868 ok27868)
