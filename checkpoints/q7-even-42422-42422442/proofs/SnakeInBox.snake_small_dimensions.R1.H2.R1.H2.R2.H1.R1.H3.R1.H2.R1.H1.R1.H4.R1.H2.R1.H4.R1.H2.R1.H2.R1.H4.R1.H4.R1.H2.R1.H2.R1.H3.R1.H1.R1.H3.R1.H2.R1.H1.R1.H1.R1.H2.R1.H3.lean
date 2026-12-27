import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s19537 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144052854756982908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11363716799950764785684) (lf 7674512142180183867400) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1810525) (lf 16712130777)) (node (node (lf 909820592747806859) (lf 112161729380396) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 2072765) (lf 1228822) (lf 2072765) (lf 2072765)) (lf 7449944167) (lf 3359035)) (node (node (lf 153937533648904) (lf 1144013269854847028) (lf 153937533648904) (lf 153937533648904)) (lf 57730333810761) (lf 132507057873069) (lf 3473789)) (node (node (lf 1333122667058085896) (lf 1144031961552699456) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 62128917192781) (lf 16577880275) (lf 548928))) (node (node (node (lf 2483134469) (lf 1080956277062369320) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578662) (lf 7969876220142187741192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 2089183) (lf 2089087)) (node (node (lf 122891) (lf 9372026947921477763116) (lf 122891) (lf 122891)) (node (lf 175926223028284) (lf 8560262118987189125158) (lf 175926223028284) (lf 175926223028284)) (lf 16577781927) (lf 3457357)) (node (node (lf 1351843) (lf 9372026952319524274228) (lf 1351843) (lf 1351843)) (lf 128107132035209) (lf 8855504637150434525356) (lf 107213658783784)) (node (node (lf 24741897609229) (lf 9372026963314640552008) (lf 24741897609229) (lf 24741897609229)) (lf 1089988771729391762) (lf 139104664576181) (lf 1144024269602144328))) (node (node (node (lf 2617368583) (lf 1134999473396383784) (lf 2617368583) (lf 2617368583)) (node (lf 16711606453) (lf 108861046964236) (lf 16711606453) (lf 16711606453)) (lf 1990887) (lf 3449251)) (node (node (lf 1543675923) (lf 918829986595995694) (lf 1543675923) (lf 1543675923)) (node (lf 112713432342661) (lf 1949806) (lf 112713432342661) (lf 112713432342661)) (lf 136904835915945) (lf 3473761)) (node (node (lf 99517413499013) (lf 12214599734) (lf 99517413499013) (lf 99517413499013)) (lf 59928820162573) (lf 140203907735787) (lf 1144008871808172067)) (node (node (lf 1062952877763674252) (lf 9298276018015710412876) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 135804116066455) (lf 69826975260727) (lf 16107462768))) (node (node (node (lf 335881) (lf 7896017206044386557996) (lf 335881) (lf 335881)) (node (lf 1564851) (lf 135249460641806) (lf 1564851) (lf 1564851)) (lf 7315693605) (lf 3211559)) (node (node (lf 5838659603) (lf 136351119769646) (lf 5838659603) (lf 5838659603)) (node (lf 44535120453701) (lf 8560262142076933308496) (lf 44535120453701) (lf 44535120453701)) (lf 16040943787) (lf 3408241)) (node (node (lf 100616656707719) (lf 1144024264971190336) (lf 100616656707719) (lf 100616656707719)) (lf 8707854107422429315212) (lf 1657386792662171728) (lf 98966986031156)) (node (node (lf 1071961176664227982) (lf 139654889193596) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14564376776) (lf 140204310323415) (lf 1135024766928781398)))) (node (node (node (node (lf 1335429) (lf 94569274638376) (lf 1335429) (lf 1335429)) (node (lf 99517816152213) (lf 90169080578056) (lf 99517816152213) (lf 99517816152213)) (lf 16980353229) (lf 16712016089)) (node (node (lf 3020005381) (lf 9150503889449974857772) (lf 3020005381) (lf 3020005381)) (node (lf 8523358271) (lf 118758262374436) (lf 8523358271) (lf 8523358271)) (lf 7986864231) (lf 3408193)) (node (node (lf 1810581) (lf 9298077846437966217268) (lf 1810581) (lf 1810581)) (lf 114912455614661) (lf 139104396091621) (lf 3383707)) (node (node (lf 11342749833) (lf 139646433230912) (lf 11342749833) (lf 11342749833)) (lf 7583965257) (lf 2007157) (lf 10939531328))) (node (node (node (lf 4630814725) (lf 109962437656616) (lf 4630814725) (lf 4630814725)) (node (lf 12282388647) (lf 8560181037701221892104) (lf 12282388647) (lf 12282388647)) (lf 1585320401457348688) (lf 1720444884026638398)) (node (node (lf 11745222791) (lf 810743594733699118) (lf 11745222791) (lf 11745222791)) (node (lf 565315) (lf 127556637229126) (lf 565315) (lf 565315)) (lf 66528037642281) (lf 3457359)) (node (node (lf 1351717) (lf 963870381587300406) (lf 1351717) (lf 1351717)) (lf 8560226109437932765320) (lf 69826572574823) (lf 94562295316515)) (node (node (lf 11068316684945203691532) (lf 136353133035596) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 65426781003847) (lf 139104664461493) (lf 112156629106723))) (node (node (node (lf 9597689991) (lf 6715398563727063498796) (lf 9597689991) (lf 9597689991)) (node (lf 16644489396) (lf 134149814779916) (lf 16644489396) (lf 16644489396)) (lf 1925315) (lf 3383707)) (node (node (lf 14161191059) (lf 1116988373153087534) (lf 14161191059) (lf 14161191059)) (node (lf 1026932878448541828) (lf 8560181070686570725444) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 136904835899561) (lf 3162467)) (node (node (lf 8412490009117514285188) (lf 139650191573046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 130306155323595) (lf 140203907735727) (lf 95668450885678)) (node (node (lf 61026049777679) (lf 136353804124246) (lf 61026049777679) (lf 61026049777679)) (lf 9076770979996205891734) (lf 113038991888536552793096246) (lf 16643981379))) (node (node (node (lf 110512261111941) (lf 819749694476828716) (lf 110512261111941) (lf 110512261111941)) (node (lf 1548349) (lf 82473304375316) (lf 1548349) (lf 1548349)) (lf 15906709733) (lf 3391789)) (node (node (lf 12282159251) (lf 9371909855430677545006) (lf 12282159251) (lf 12282159251)) (node (lf 48933703852103) (lf 127557308317776) (lf 48933703852103) (lf 48933703852103)) (lf 68726792478797) (lf 3195253)) (node (node (lf 127005338427527) (lf 1080976068271767616) (lf 127005338427527) (lf 127005338427527)) (lf 7449665551) (lf 132507192107217) (lf 1144013272338382900)) (node (node (lf 3557187603) (lf 9372026971011221946454) (lf 3557187603) (lf 3557187603)) (lf 761939) (lf 9372063017957968363734) (lf 136347495694403)))) (node (node (node (node (lf 1335431) (lf 783718700582027304) (lf 1335431) (lf 1335431)) (node (lf 12685058197) (lf 107761266884616) (lf 12685058197) (lf 12685058197)) (lf 6510338135) (lf 1711436585662906428)) (node (node (lf 13758472331) (lf 138550008840236) (lf 13758472331) (lf 13758472331)) (node (lf 12819292335) (lf 114360215797796) (lf 12819292335) (lf 12819292335)) (lf 6912794663) (lf 3522881)) (node (node (lf 1237135) (lf 138550545711156) (lf 1237135) (lf 1237135)) (lf 119310502125705) (lf 139104396091565) (lf 3506559)) (node (node (lf 3154485291) (lf 112163608428616) (lf 3154485291) (lf 3154485291)) (lf 16107839692) (lf 68727597867109) (lf 131954482479168))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (node (lf 16577454263) (lf 114358336749576) (lf 16577454263) (lf 16577454263)) (lf 942183) (lf 140203706269886)) (node (node (lf 5435940873) (lf 8855247898978539700270) (lf 5435940873) (lf 5435940873)) (node (lf 1614019) (lf 135253889826896) (lf 1614019) (lf 1614019)) (lf 108807456308923179341512744) (lf 3490135)) (node (node (lf 88255274378863047984037892) (lf 1135007169977516086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 630859) (lf 8523735147) (lf 963864889196724268)) (node (node (lf 95119232770189) (lf 8855401037858544992332) (lf 95119232770189) (lf 95119232770189)) (lf 103367511432038939215151126) (lf 1117027414004498612) (lf 1144026468625399884))) (node (node (node (lf 11208351879) (lf 783720899605282860) (lf 11208351879) (lf 11208351879)) (node (lf 499755) (lf 114358605185036) (lf 499755) (lf 499755)) (lf 1597603) (lf 3490065)) (node (node (lf 1220629) (lf 8855337970971087274030) (lf 1220629) (lf 1220629)) (node (lf 127008023060679) (lf 114362363281476) (lf 127008023060679) (lf 127008023060679)) (lf 136904835670185) (lf 3309923)) (node (node (lf 30239724216359) (lf 1080963973644025910) (lf 30239724216359) (lf 30239724216359)) (lf 121510062301381) (lf 9372026984762366017710) (lf 95668451147822)) (node (node (lf 96218744414351) (lf 16643981408) (lf 96218744414351) (lf 96218744414351)) (lf 66526963769431) (lf 140204444672231) (lf 16913031292))) (node (node (node (lf 109962438189190) (lf 9371765739143089799212) (lf 109962438189190) (lf 109962438189190)) (node (lf 4094074925) (lf 118757188632596) (lf 4094074925) (lf 4094074925)) (lf 16443613413) (lf 3359023)) (node (node (lf 14429905047) (lf 1144009971320225838) (lf 14429905047) (lf 14429905047)) (node (lf 48933166964745) (lf 135254426697816) (lf 48933166964745) (lf 48933166964745)) (lf 68727060930605) (lf 3277175)) (node (node (lf 8486322021408760414342) (lf 786496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1712209) (lf 132507124990160) (lf 963870381587324982)) (node (node (lf 12282388627) (lf 1144050653250650208) (lf 12282388627) (lf 12282388627)) (lf 1558297154291384394) (lf 2039929) (lf 138551552344160)))) (node (node (node (node (lf 1597579) (lf 819747497601056808) (lf 1597579) (lf 1597579)) (node (lf 134702322458773) (lf 127552476479496) (lf 134702322458773) (lf 134702322458773)) (lf 8523604055) (lf 139104597409980)) (node (node (lf 13758734477) (lf 1116987273641721900) (lf 13758734477) (lf 13758734477)) (node (lf 17114325167) (lf 114360350015526) (lf 17114325167) (lf 17114325167)) (lf 16577847527) (lf 3293509)) (node (node (lf 1826959) (lf 1135006070466150452) (lf 1826959) (lf 1826959)) (lf 114912455598217) (lf 130307497500845) (lf 107213658521640)) (node (node (lf 11745452171) (lf 139651399532616) (lf 11745452171) (lf 11745452171)) (lf 5839151123) (lf 13724936103172250681444) (lf 139648916504640))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (node (lf 135801968418967) (lf 78074720927756) (lf 135801968418967) (lf 135801968418967)) (lf 1990885) (lf 3293443)) (node (node (lf 149538950201356) (lf 100067235512366) (lf 149538950201356) (lf 149538950201356)) (node (lf 11953940561512800755778) (lf 1769560) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 136905372803303) (lf 3318163)) (node (node (lf 95119098552453) (lf 918834385984782390) (lf 95119098552453) (lf 95119098552453)) (lf 1053954476615417994) (lf 69826438291503) (lf 1080958479508570156)) (node (node (lf 130303739076749) (lf 1117004865827766348) (lf 130303739076749) (lf 130303739076749)) (lf 122610110881991) (lf 69827109511255) (lf 1335392))) (node (node (node (lf 13356032135) (lf 6715425585324827770924) (lf 13356032135) (lf 13356032135)) (node (lf 1414164371881738282) (lf 91268994875406) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7852597349) (lf 3178789)) (node (node (lf 12147925125) (lf 918829987938271278) (lf 12147925125) (lf 12147925125)) (node (lf 1035937878814244998) (lf 127556503011396) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040960235) (lf 3244397)) (node (node (lf 88859811120685952352403462) (lf 9372026953419035902006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8707854109071898132676) (lf 1144045712696983726) (lf 98966985769012)) (node (node (lf 855780147877691534) (lf 138554572243056) (lf 855780147877691534) (lf 855780147877691534)) (lf 6510288969) (lf 136905775440055) (lf 1080981571400237142))) (node (node (node (lf 11476770955) (lf 1080958476085624876) (lf 11476770955) (lf 11476770955)) (node (lf 1548469) (lf 114359142055956) (lf 1548469) (lf 1548469)) (lf 16443547813) (lf 3359031)) (node (node (lf 5972877321) (lf 9297978767246163886132) (lf 5972877321) (lf 5972877321)) (lf 44535120437257) (lf 68726792233005) (lf 3219847)) (node (node (lf 57727112241189) (lf 17046683712) (lf 57727112241189) (lf 57727112241189)) (lf 7584096337) (lf 7986896979) (lf 1144021519950659638)) (node (node (lf 1482805) (lf 9372081032898448162936) (lf 1482805) (lf 1482805)) (lf 1827027) (lf 1693419988130267224) (lf 1144046257687216240))))) (node (node (node (node (node (lf 1106053) (lf 1144052852273938499) (lf 1106053) (lf 1106053)) (node (lf 12148170917) (lf 82472499068936) (lf 12148170917) (lf 12148170917)) (lf 6510321741) (lf 136905641238745)) (node (node (lf 1155085) (lf 7896125292435443646508) (lf 1155085) (lf 1155085)) (node (lf 1564735) (lf 7969930271034297679894) (lf 1564735) (lf 1564735)) (lf 7986815079) (lf 3391803)) (node (node (lf 153937533632520) (lf 112162266251316) (lf 153937533632520) (lf 153937533632520)) (lf 48933703852041) (lf 139104127639757) (lf 3506557)) (node (node (lf 1333122667058069512) (lf 131948912312384) (lf 1333122667058069512) (lf 1333122667058069512)) (lf 6510223437) (lf 16577880243) (lf 1597504))) (node (node (node (lf 4630618117) (lf 1134999473396121640) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578646) (lf 8560172030501967134728) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 12986944728738600517712) (lf 1720444884563640414)) (node (node (lf 122887) (lf 9298276000423524368428) (lf 122887) (lf 122887)) (node (lf 175926223028284) (lf 108864805060676) (lf 175926223028284) (lf 175926223028284)) (lf 15503777959) (lf 3490125)) (node (node (lf 1368227) (lf 9372062981116543303732) (lf 1368227) (lf 1368227)) (lf 128107668906121) (lf 9298240007368015970476) (lf 1134999476013858856)) (node (node (lf 59926403964965) (lf 117661435084876) (lf 59926403964965) (lf 59926403964965)) (lf 1761367) (lf 139104933028069) (lf 13690830883))) (node (node (node (lf 2617434119) (lf 1144006672785342504) (lf 2617434119) (lf 2617434119)) (node (lf 16711606441) (lf 114358605185036) (lf 16711606441) (lf 16711606441)) (lf 1892547) (lf 3482023)) (node (node (lf 10109185075051545919507) (lf 11677466670) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1026932878649893058) (lf 1998964) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 128108608430249) (lf 3490145)) (node (node (lf 125906229502117) (lf 131953610063926) (lf 125906229502117) (lf 125906229502117)) (lf 59928551661581) (lf 132507192090799) (lf 1144008874291871788)) (node (node (lf 8707709974640019669132) (lf 9372062994310682837068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9076798002144061571270) (lf 69826975162455) (lf 16107044931))) (node (node (node (lf 598025) (lf 810742497369554988) (lf 598025) (lf 598025)) (node (lf 1564843) (lf 1163278) (lf 1564843) (lf 1564843)) (lf 7852564549) (lf 3309863)) (node (node (lf 3691175943) (lf 138550143057966) (lf 3691175943) (lf 3691175943)) (node (lf 48933166964805) (lf 8707836094666878156880) (lf 48933166964805) (lf 48933166964805)) (lf 1071986469458493610) (lf 3457393)) (node (node (lf 127004935774343) (lf 13690830912) (lf 127004935774343) (lf 127004935774343)) (lf 8707854109071898083468) (lf 1657386792662138960) (lf 98962489499700)) (node (node (lf 8781505959233624260750) (lf 1080981565830070358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16644776150) (lf 140204310323383) (lf 1144031966183538774)))) (node (node (node (node (lf 1597573) (lf 774711501327269928) (lf 1597573) (lf 1597573)) (node (lf 134702322573477) (lf 91268592222216) (lf 134702322573477) (lf 134702322573477)) (lf 1810637) (lf 1121531563521933528)) (node (node (lf 5167489029) (lf 9298077842039919706156) (lf 5167489029) (lf 5167489029)) (node (lf 4228309039) (lf 129753378816036) (lf 4228309039) (lf 4228309039)) (lf 7449927751) (lf 3440961)) (node (node (lf 1548429) (lf 12080382004) (lf 1548429) (lf 1548429)) (lf 119310502125765) (lf 132507057823949) (lf 3408255)) (node (node (lf 15637749897) (lf 1135039055815114816) (lf 15637749897) (lf 15637749897)) (lf 7584096337) (lf 68727597867123) (lf 6442999872))) (node (node (node (lf 9463472261) (lf 900812290893873192) (lf 9463472261) (lf 9463472261)) (node (lf 16577388723) (lf 108860778528776) (lf 16577388723) (lf 16577388723)) (lf 1585320401457315920) (lf 140204243271902)) (node (node (lf 95667109314694) (lf 98967723868206) (lf 95667109314694) (lf 95667109314694)) (node (lf 581699) (lf 1622086) (lf 581699) (lf 581699)) (lf 66527500509225) (lf 3539279)) (node (node (lf 29140078370853) (lf 100062001102902) (lf 29140078370853) (lf 29140078370853)) (lf 8560262138234951729288) (lf 8523751535) (lf 94568939257900)) (node (node (lf 11068532857727317475340) (lf 138552156323916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 47834326425623) (lf 1135043461982863588) (lf 112163273048140))) (node (node (node (lf 10134560903) (lf 783720897457799212) (lf 10134560903) (lf 10134560903)) (node (lf 16644489384) (lf 1146892) (lf 16644489384) (lf 16644489384)) (lf 1925283) (lf 3375377)) (node (node (lf 12013723795) (lf 1135002771931004974) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 108864805060676) (lf 1630279) (lf 1630279)) (lf 136905372803273) (lf 3195235)) (node (node (lf 8412526037914533249156) (lf 963870382258569270) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 114912724082829) (lf 140203773485231) (lf 11678277678)) (node (node (lf 11142112669538808283150) (lf 138552827412566) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 9076798002144061472918) (lf 140204444672243) (lf 16644595832))) (node (node (node (lf 92368171745412) (lf 819749696624312364) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362575925) (lf 7674521155976508391444) (lf 4362575925) (lf 4362575925)) (lf 16443580645) (lf 3457325)) (node (node (lf 14429642899) (lf 1080959575597514798) (lf 14429642899) (lf 14429642899)) (node (lf 57729796874311) (lf 129756331606096) (lf 57729796874311) (lf 57729796874311)) (lf 68726792478765) (lf 3277173)) (node (node (lf 6715398561535624495238) (lf 1135019264605519936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12322920488879407054918) (lf 132507192074449) (lf 107214598045750)) (node (node (lf 12282405043) (lf 1117024657037197408) (lf 12282405043) (lf 12282405043)) (lf 761931) (lf 9372063017957968363702) (lf 138546787385379)))) (node (node (node (node (lf 1597575) (lf 810740296198815784) (lf 1597575) (lf 1597575)) (node (lf 12148056213) (lf 108860778528776) (lf 12148056213) (lf 12148056213)) (lf 794719) (lf 1711436585126035516)) (node (node (lf 11610988677) (lf 139649520484396) (lf 11610988677) (lf 11610988677)) (node (lf 1564855) (lf 8560262117887677497380) (lf 1564855) (lf 1564855)) (lf 16040927463) (lf 3547567)) (node (node (lf 1564823) (lf 139650057355316) (lf 1564823) (lf 1564823)) (lf 128106595147913) (lf 132507057627309) (lf 3539327)) (node (node (lf 11745468587) (lf 8855355999663247949896) (lf 11745468587) (lf 11745468587)) (lf 16107839688) (lf 68727597867061) (lf 136350381572160))) (node (node (node (lf 13221601413) (lf 11275075624) (lf 13221601413) (lf 13221601413)) (node (lf 12282290327) (lf 8560262102494514708488) (lf 12282290327) (lf 12282290327)) (lf 106994141370981130044981282) (lf 1148553160883421374)) (node (node (lf 5435924489) (lf 9297969756748374245422) (lf 5435924489) (lf 5435924489)) (node (lf 1630403) (lf 1704016) (lf 1630403) (lf 1630403)) (lf 108807751456828358694338600) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 1144014369366474806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15772262603) (lf 69826438324271) (lf 94564442800163)) (node (node (lf 130303739125925) (lf 9150548943038434689100) (lf 130303739125925) (lf 130303739125925)) (lf 103367511432038939215052822) (lf 1135041812513980596) (lf 14362001475))) (node (node (node (lf 13355835527) (lf 9150368781461153497132) (lf 13355835527) (lf 13355835527)) (node (lf 516147) (lf 8707836057283482812428) (lf 516147) (lf 516147)) (lf 8929278100447367282850) (lf 3522833)) (node (node (lf 3556941843) (lf 9371846805035894243374) (lf 3556941843) (lf 3556941843)) (node (lf 118210990497927) (lf 8560262135479863541828) (lf 118210990497927) (lf 118210990497927)) (lf 9150666052579048063144) (lf 3342691)) (node (node (lf 88859811120685952419553314) (lf 1116992771199860790) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 130306155323533) (lf 1080995317913796782) (lf 1080959579020197934)) (node (node (lf 131403384971431) (lf 16912449632) (lf 131403384971431) (lf 131403384971431)) (lf 6510288983) (lf 140204444672215) (lf 17046986878))) (node (node (node (lf 109962438189188) (lf 918828887084367916) (lf 109962438189188) (lf 109962438189188)) (node (lf 8389107765) (lf 129752305074196) (lf 8389107765) (lf 8389107765)) (lf 15906676933) (lf 3457327)) (node (node (lf 963870385950048390) (lf 9298276001523035996206) (lf 963870385950048390) (lf 963870385950048390)) (lf 57729259986953) (lf 62129722466349) (lf 3424633)) (node (node (lf 8486322024707295297670) (lf 16107044928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6510223437) (lf 132507124957392) (lf 100066497658934)) (node (node (lf 16308953267) (lf 1144052852273938528) (lf 16308953267) (lf 16308953267)) (lf 1827037) (lf 66528440393833) (lf 139648916504672)))) (node (node (node (node (lf 1335443) (lf 11274813480) (lf 1335443) (lf 1335443)) (node (lf 9002857884217955877012) (lf 1114120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1040479) (lf 139104597278908)) (node (node (lf 918828891447050372) (lf 1135001672419639340) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2089151) (lf 127554489745446) (lf 2089151) (lf 2089151)) (lf 16040911047) (lf 3162439)) (node (node (lf 122058542596238) (lf 1144013269855109172) (lf 122058542596238) (lf 122058542596238)) (lf 128106595131529) (lf 139104127393965) (lf 918826693899681832)) (node (node (lf 15772016811) (lf 1117002666804510792) (lf 15772016811) (lf 15772016811)) (lf 16309215443) (lf 13724918087124272316468) (lf 13422362691))) (node (node (node (lf 7231862348606289805445) (lf 963862685677174824) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135801968320663) (lf 81373255860236) (lf 135801968320663) (lf 135801968320663)) (lf 1876163) (lf 3318163)) (node (node (lf 149538950201352) (lf 819750796135940142) (lf 149538950201352) (lf 149538950201352)) (node (lf 97926681079912863791333380) (lf 1900648) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132506789404873) (lf 3375457)) (node (node (lf 125905692598437) (lf 9150503894947532996662) (lf 125905692598437) (lf 125905692598437)) (lf 1679437) (lf 7449927727) (lf 1080971124496269356)) (node (node (lf 846771849111306380) (lf 1135019264605683788) (lf 846771849111306380) (lf 846771849111306380)) (lf 135804250415255) (lf 69827109511223) (lf 786499))) (node (node (node (lf 7305658333200028598407) (lf 810742495222071340) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564861) (lf 107761669537806) (lf 1564861) (lf 1564861)) (lf 7047258181) (lf 3195173)) (node (node (lf 98966046916740) (lf 9371864819434403758126) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466154191170060422) (lf 8560226107782356140102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726091) (lf 3211631)) (node (node (lf 100617059377319) (lf 9372080996614564446262) (lf 100617059377319) (lf 100617059377319)) (lf 8117504253868195217548) (lf 1974385) (lf 12080930868)) (node (node (lf 1071961176664260774) (lf 139654083887216) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 8120967257) (lf 136905775308983) (lf 1117010366271782998))) (node (node (node (lf 13624254603) (lf 1116987273641459756) (lf 13624254603) (lf 13624254603)) (node (lf 16980091061) (lf 114359276273686) (lf 16980091061) (lf 16980091061)) (lf 15369543845) (lf 3424567)) (node (node (lf 5972860937) (lf 12080119860) (lf 5972860937) (lf 5972860937)) (lf 57730333745221) (lf 110016382146554406048989228) (lf 3391869)) (node (node (lf 57727112241161) (lf 117654187327552) (lf 57727112241161) (lf 57727112241161)) (lf 794705) (lf 16577896691) (lf 109964249595968)) (node (node (lf 64324987297813) (lf 76974940848136) (lf 64324987297813) (lf 64324987297813)) (lf 1827019) (lf 16712130805) (lf 1144046259834699888))))) (node (node (node (node (node (lf 1138821) (lf 1144052856904466556) (lf 1138821) (lf 1138821)) (node (lf 12148170901) (lf 7674521149379438624776) (lf 12148170901) (lf 12148170901)) (lf 8389402717) (lf 16712114409)) (node (node (lf 3020005387) (lf 918828888426643500) (lf 3020005387) (lf 3020005387)) (node (lf 4362592311) (lf 114359276273686) (lf 4362592311) (lf 4362592311)) (lf 7047274567) (lf 3350935)) (node (node (lf 1220749) (lf 7896125296833490157620) (lf 1220749) (lf 1220749)) (lf 57729796874249) (lf 139104127639725) (lf 3539325)) (node (node (lf 11342766245) (lf 136347495694400) (lf 11342766245) (lf 11342766245)) (lf 7583965261) (lf 16309182643) (lf 117653516058659))) (node (node (node (lf 2483200005) (lf 1144006672785080360) (lf 2483200005) (lf 2483200005)) (node (lf 11437512780695877238806) (lf 107761266884616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12986944728738600517712) (lf 1720444884563640382)) (node (node (lf 385039) (lf 9372062976718496792620) (lf 385039) (lf 385039)) (node (lf 21475369022) (lf 127556503011396) (lf 21475369022) (lf 21475369022)) (lf 9076870068535266164902) (lf 3539277)) (node (node (lf 1400995) (lf 9372080995515052818484) (lf 1400995) (lf 1400995)) (lf 8560262142083443769540) (lf 9298240007367613317292) (lf 1144006675268616232)) (node (node (lf 59926403964941) (lf 13690994764) (lf 59926403964941) (lf 59926403964941)) (lf 65426915254343) (lf 139104933028021) (lf 13690830915))) (node (node (node (lf 4764917767) (lf 9372062974519473537064) (lf 4764917767) (lf 4764917767)) (node (lf 16711590057) (lf 118756651761676) (lf 16711590057) (lf 16711590057)) (lf 1892515) (lf 3514795)) (node (node (lf 10134659219) (lf 963865983540789294) (lf 10134659219) (lf 10134659219)) (node (lf 918844288368394372) (lf 2015350) (lf 918844288368394372) (lf 918844288368394372)) (lf 132506789388489) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 136351656640566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 100344827939109294114947084) (lf 140203907735783) (lf 810743593928343587)) (node (node (lf 1062952877763625100) (lf 14362083414) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 8191327264458147414166) (lf 69826975162423) (lf 16107724912))) (node (node (node (lf 4899282953) (lf 9297969755648862617644) (lf 4899282953) (lf 4899282953)) (node (lf 1466539) (lf 114358739402766) (lf 1466539) (lf 1466539)) (lf 7852564517) (lf 3326247)) (node (node (lf 5838659591) (lf 139649654702126) (lf 5838659591) (lf 5838659591)) (node (lf 57729259987013) (lf 9076770976141740277840) (lf 57729259987013) (lf 57729259987013)) (lf 1941613) (lf 3482023)) (node (node (lf 100617059360903) (lf 963882476215304256) (lf 100617059360903) (lf 100617059360903)) (lf 5436399631) (lf 1657386792527921232) (lf 1135006073083625524)) (node (node (lf 1466419) (lf 1135024762163822678) (lf 1466419) (lf 1466419)) (lf 16644776136) (lf 140204310192311) (lf 131954482479200)))) (node (node (node (node (lf 1138823) (lf 9371720700947792756776) (lf 1138823) (lf 1138823)) (node (lf 134702322573461) (lf 7969741112153366380552) (lf 134702322573461) (lf 134702322573461)) (lf 2072797) (lf 2072701)) (node (node (lf 5167751181) (lf 117659287601196) (lf 5167751181) (lf 5167751181)) (node (lf 8523341879) (lf 134151425392676) (lf 8523341879) (lf 8523341879)) (lf 7986798663) (lf 3473729)) (node (node (lf 1810573) (lf 131953475846196) (lf 1810573) (lf 1810573)) (lf 119311039013063) (lf 132507057823917) (lf 3441023)) (node (node (lf 1044928033423917192) (lf 1135043453861691456) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 132505178579145) (lf 66528306159669) (lf 13087014976))) (node (node (node (lf 10000343173) (lf 112161460944936) (lf 10000343173) (lf 10000343173)) (node (lf 12819292327) (lf 7969930263337716285448) (lf 12819292327) (lf 12819292327)) (lf 1585320401323098192) (lf 140204243271870)) (node (node (lf 1006739465) (lf 7896017207143898185774) (lf 1006739465) (lf 1006739465)) (node (lf 614467) (lf 127557308317776) (lf 614467) (lf 614467)) (lf 108807751488355205487820872) (lf 3359063)) (node (node (lf 88253503491431971867082756) (lf 1080963973643763766) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8560262142083443753096) (lf 69826572574767) (lf 918841537910636588)) (node (node (lf 11068532865973856059404) (lf 139651667968076) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 65426780905495) (lf 9298276040563618513076) (lf 1080976073842098252))) (node (node (node (lf 11208302727) (lf 7527055302971760164908) (lf 11208302727) (lf 11208302727)) (node (lf 16644473000) (lf 7969876222341210996748) (lf 16644473000) (lf 16644473000)) (lf 1990851) (lf 3408145)) (node (node (lf 14161436819) (lf 1144009971319963694) (lf 14161436819) (lf 14161436819)) (node (lf 5839069255) (lf 7969930296323065118788) (lf 5839069255) (lf 5839069255)) (lf 136905372803241) (lf 3228003)) (node (node (lf 8412526040113556504708) (lf 8855401025763917086774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 130305886871749) (lf 140203773452463) (lf 13087653934)) (node (node (lf 11142328850567594852390) (lf 139652339056726) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 9076798001593970114710) (lf 136905775538391) (lf 16912769148))) (node (node (node (lf 109960357789828) (lf 9150404810258172526636) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362575917) (lf 90169885884436) (lf 4362575917) (lf 4362575917)) (lf 15638241477) (lf 3506477)) (node (node (lf 12282159239) (lf 1116988373153349678) (lf 12282159239) (lf 12282159239)) (node (lf 44535120453641) (lf 130855843250256) (lf 44535120453641) (lf 44535120453641)) (lf 62129722662989) (lf 3309941)) (node (node (lf 8486322024707362447522) (lf 1144026463994478656) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 12322848423588385046542) (lf 132507124990184) (lf 918834390481076278)) (node (node (lf 12148170899) (lf 1135039055815114848) (lf 12148170899) (lf 12148170899)) (lf 778315) (lf 9150697582724241866934) (lf 138549404860512)))) (node (node (node (node (lf 1204363) (lf 810740298346299432) (lf 1204363) (lf 1204363)) (node (lf 16443154597) (lf 114358336749576) (lf 16443154597) (lf 16443154597)) (lf 8523620447) (lf 14020088509751603462204)) (node (node (lf 13758472325) (lf 963864884700430380) (lf 13758472325) (lf 13758472325)) (node (lf 17114325175) (lf 118758262374436) (lf 17114325175) (lf 17114325175)) (lf 16577798375) (lf 3178821)) (node (node (lf 1826967) (lf 8855401024664405458996) (lf 1826967) (lf 1826967)) (lf 119311039013061) (lf 139104127590605) (lf 774711505823563816)) (node (node (lf 11611234443) (lf 13422559304) (lf 11611234443) (lf 11611234443)) (lf 131955422757064) (lf 66528306044981) (lf 138546787123235))) (node (node (node (lf 11074183301) (lf 131952670539816) (lf 11074183301) (lf 11074183301)) (node (lf 16577388711) (lf 118756383326216) (lf 16577388711) (lf 16577388711)) (lf 1892581) (lf 3162371)) (node (node (lf 149534520999944) (lf 9371756733043346669614) (lf 149534520999944) (lf 149534520999944)) (node (lf 1663171) (lf 129756868477016) (lf 1663171) (lf 1663171)) (lf 108807751488355205487591464) (lf 3391835)) (node (node (lf 88255274414894044026257412) (lf 900819987475267638) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13758980235) (lf 7449960495) (lf 94568939520044)) (node (node (lf 130303739125901) (lf 9371909871923351961676) (lf 130303739125901) (lf 130303739125901)) (lf 119311441748167) (lf 1135043461982748852) (lf 14362894422))) (node (node (node (lf 11208417415) (lf 9297942734051098345516) (lf 11208417415) (lf 11208417415)) (node (lf 516139) (lf 118756651761676) (lf 516139) (lf 516139)) (lf 1876069) (lf 3391763)) (node (node (lf 3556941829) (lf 112161863598126) (lf 3556941829) (lf 3556941829)) (node (lf 127008023044231) (lf 8707836088069808390212) (lf 127008023044231) (lf 127008023044231)) (lf 9150634525732254580904) (lf 3178857)) (node (node (lf 88859811084653856798556166) (lf 1135007169977778230) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 130306960629957) (lf 1144046262788374702) (lf 1116988376039227438)) (node (node (lf 131403384971407) (lf 17046683744) (lf 131403384971407) (lf 131403384971407)) (lf 5973401673) (lf 140204444672183) (lf 17046683715))) (node (node (node (lf 1006739467) (lf 11543248940) (lf 1006739467) (lf 1006739467)) (node (lf 8389107757) (lf 1212436) (lf 8389107757) (lf 8389107757)) (lf 15906676901) (lf 3522863)) (node (node (lf 1543675913) (lf 9372080992216517935150) (lf 1543675913) (lf 1543675913)) (lf 48933703852101) (lf 68726792429645) (lf 3449251)) (node (node (lf 1384489) (lf 16643981376) (lf 1384489) (lf 1384489)) (lf 663629) (lf 132506990739664) (lf 107214598307894)) (node (node (lf 16308920467) (lf 9298276037806919712880) (lf 16308920467) (lf 16308920467)) (lf 1810643) (lf 1693419988264583256) (lf 139646433230915)))) (node (node (node (node (lf 1597587) (lf 963862685005905960) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 7305793433487435923464) (lf 1499191) (lf 1499191)) (lf 17114587351) (lf 139104060407996)) (node (node (lf 1171471) (lf 1144008871808598060) (lf 1171471) (lf 1171471)) (node (lf 175926223028284) (lf 1359910) (lf 175926223028284) (lf 175926223028284)) (lf 16040911015) (lf 3211591)) (node (node (lf 303139) (lf 9150666023434607001652) (lf 303139) (lf 303139)) (lf 128107668971721) (lf 9298240007368016167116) (lf 963862690173468712)) (node (node (lf 8633859947400709554314) (lf 1135017065582428232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14430134419) (lf 139104933028083) (lf 13423370312))) (node (node (node (lf 1105927) (lf 1080956277062631464) (lf 1105927) (lf 1105927)) (node (lf 9076653868811560468630) (lf 90169349013516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876131) (lf 3326211)) (node (node (lf 149538950184968) (lf 9297978763947629002798) (lf 149538950184968) (lf 149538950184968)) (node (lf 11953940559313576148996) (lf 134156257230956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132506789404841) (lf 3408225)) (node (node (lf 99517145063557) (lf 9298077847537477845046) (lf 99517145063557) (lf 99517145063557)) (lf 59928820162629) (lf 8523735087) (lf 1116987276527599660)) (node (node (lf 1062952877763674276) (lf 1144026463994642508) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 118211661586583) (lf 66528440148023) (lf 1597536))) (node (node (node (lf 1122313) (lf 7527082324569524437036) (lf 1122313) (lf 1122313)) (node (lf 1548467) (lf 114358739402766) (lf 1548467) (lf 1548467)) (lf 7047258149) (lf 3309861)) (node (node (lf 1237015) (lf 11677728814) (lf 1237015) (lf 1237015)) (node (lf 1035945575395639430) (lf 114362497499206) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906726059) (lf 3285391)) (node (node (lf 96218610196615) (lf 13422362688) (lf 96218610196615) (lf 96218610196615)) (lf 8707800064226900869260) (lf 62129856913489) (lf 963869287243235380)) (node (node (lf 1071952929991475342) (lf 138555109113976) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8120901705) (lf 140204310421719) (lf 1117010368419266646))) (node (node (node (lf 11476787339) (lf 1135001672419377196) (lf 11476787339) (lf 11476787339)) (node (lf 1548461) (lf 118757322850326) (lf 1548461) (lf 1548461)) (lf 9003074085041038983332) (lf 3473719)) (node (node (lf 153933104447496) (lf 98962489475124) (lf 153933104447496) (lf 153933104447496)) (lf 48933166948361) (lf 139104396091627) (lf 3416479)) (node (node (lf 57727112224777) (lf 1080981565829988416) (lf 57727112224777) (lf 57727112224777)) (lf 925777) (lf 16443662547) (lf 524323)) (node (node (lf 11363464594523139899412) (lf 78074452492296) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1728715) (lf 136905775456473) (lf 1135043456478969976))))) (node (node (node (node (node (lf 1204357) (lf 774711499179786280) (lf 1204357) (lf 1204357)) (node (lf 16443154611) (lf 7969732104954111623176) (lf 16443154611) (lf 16443154611)) (lf 8389369933) (lf 16712114393)) (node (node (lf 5167489035) (lf 8855355984270085161004) (lf 5167489035) (lf 5167489035)) (node (lf 4362592303) (lf 7969741127546529169444) (lf 4362592303) (lf 4362592303)) (lf 7047274535) (lf 3375425)) (node (node (lf 1548437) (lf 918833286473154612) (lf 1548437) (lf 1548437)) (lf 57730333745161) (lf 130307900154029) (lf 3359103)) (node (node (lf 11342766217) (lf 138546787385408) (lf 11342766217) (lf 11342766217)) (lf 6510223433) (lf 1108019665060905138) (lf 117653516083264))) (node (node (node (lf 4630683653) (lf 7527172394363048755240) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503480342) (lf 7674737322161552801800) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1585320401457348696) (lf 1720444884563509310)) (node (node (lf 11745222795) (lf 9372080991117006307372) (lf 11745222795) (lf 11745222795)) (node (lf 21475369020) (lf 1605700) (lf 21475369020) (lf 21475369020)) (lf 1908841) (lf 3359055)) (node (node (lf 1466531) (lf 12214337590) (lf 1466531) (lf 1466531)) (lf 7969930299079227113608) (lf 1957999) (lf 783720904101576748)) (node (node (lf 59926403915789) (lf 131955086458956) (lf 59926403915789) (lf 59926403915789)) (lf 48934106488855) (lf 136905641205941) (lf 13691805772))) (node (node (node (lf 4765048839) (lf 6641611587432091074604) (lf 4765048839) (lf 4765048839)) (node (lf 12215287976) (lf 127552744914956) (lf 12215287976) (lf 12215287976)) (lf 1990891) (lf 3547567)) (node (node (lf 12013707411) (lf 95663954591790) (lf 12013707411) (lf 12013707411)) (node (lf 1026930679425286276) (lf 7674737355146901635140) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 136904835899593) (lf 3539297)) (node (node (lf 8412526040113757855906) (lf 138550679928886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 114912724082885) (lf 132507192058031) (lf 819750800632234030)) (node (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (lf 9076798002144061571222) (lf 69826975031351) (lf 16644333688))) (node (node (node (lf 110512261111943) (lf 9371756731943835041836) (lf 110512261111943) (lf 110512261111943)) (node (lf 104466222563498) (lf 118756785979406) (lf 104466222563498) (lf 104466222563498)) (lf 6778560549) (lf 3457321)) (node (node (lf 5838921751) (lf 8855401021365870575662) (lf 5838921751) (lf 5838921751)) (node (lf 40136939708425) (lf 118761215164496) (lf 40136939708425) (lf 40136939708425)) (lf 62129722712141) (lf 3178869)) (node (node (lf 127005875364007) (lf 112156629106752) (lf 127005875364007) (lf 127005875364007)) (lf 7449747471) (lf 132507192107241) (lf 1135014320561684532)) (node (node (lf 3691421747) (lf 9150666042126304673878) (lf 3691421747) (lf 3691421747)) (lf 778333) (lf 135805189939383) (lf 136350381572192)))) (node (node (node (node (lf 1204359) (lf 783718698434543656) (lf 1204359) (lf 1204359)) (node (lf 12685058213) (lf 91268592222216) (lf 12685058213) (lf 12685058213)) (lf 1826911) (lf 1711436585663037500)) (node (node (lf 11610988683) (lf 11543511084) (lf 11610988683) (lf 11610988683)) (node (lf 8523341871) (lf 1343524) (lf 8523341871) (lf 8523341871)) (lf 7986798631) (lf 3506497)) (node (node (lf 120958896734348) (lf 136351522422836) (lf 120958896734348) (lf 120958896734348)) (lf 114912455614601) (lf 139104396091597) (lf 3473791)) (node (node (lf 1400875) (lf 1144052852273938496) (lf 1400875) (lf 1400875)) (lf 14027423944) (lf 68727329415221) (lf 131952334995520))) (node (node (node (lf 11074084997) (lf 918826689403387944) (lf 11074084997) (lf 11074084997)) (node (lf 12819292311) (lf 8560226073697495678984) (lf 12819292311) (lf 12819292311)) (lf 843877) (lf 140204243140798)) (node (node (lf 5435940877) (lf 810743596881182766) (lf 5435940877) (lf 5435940877)) (node (lf 680003) (lf 129756331606096) (lf 680003) (lf 680003)) (lf 108807751488355205487820840) (lf 3424599)) (node (node (lf 88255274414894044227608610) (lf 1116992771199598646) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1663051) (lf 7584210991) (lf 11544059948)) (node (node (lf 11068532865973856010252) (lf 963882476886474828) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 103367511432038939215151174) (lf 1135043461982863540) (lf 1135019269370642508))) (node (node (node (lf 13355786375) (lf 95669054717996) (lf 13355786375) (lf 13355786375)) (node (lf 516157) (lf 7969930265536739541004) (lf 516157) (lf 516157)) (lf 1990819) (lf 3457297)) (node (node (lf 945853788350218387) (lf 900815589428756526) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 98531217821732469624815622) (lf 8560226106682844512324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132506789159081) (lf 3260771)) (node (node (lf 1368103) (lf 9371909859828724056118) (lf 1368103) (lf 1368103)) (lf 130305886871693) (lf 1144046262788374758) (lf 95663954444323)) (node (node (lf 11142328850567594852366) (lf 16107044960) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1777753) (lf 136905775538359) (lf 16912449603))) (node (node (node (lf 900812293645844612) (lf 9297978762848117375020) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8389140541) (lf 114359142055956) (lf 8389140541) (lf 8389140541)) (lf 15638241445) (lf 3522861)) (node (node (lf 14429642887) (lf 1135002771931267118) (lf 14429642887) (lf 14429642887)) (node (lf 57730333745223) (lf 134154378182736) (lf 57730333745223) (lf 57730333745223)) (lf 68727060930637) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 14362001472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12322920488879407054862) (lf 1085498367919587536) (lf 12215148598)) (node (node (lf 16308936883) (lf 1135043453861691488) (lf 16308936883) (lf 16308936883)) (lf 680011) (lf 9372058511608756486326) (lf 138546787385411)))) (node (node (node (node (lf 1335435) (lf 819747495453573160) (lf 1335435) (lf 1335435)) (node (lf 16443154581) (lf 118756383326216) (lf 16443154581) (lf 16443154581)) (lf 778327) (lf 139104597410012)) (node (node (lf 112711552835717) (lf 1080958476085887020) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564847) (lf 107763280150566) (lf 1564847) (lf 1564847)) (lf 15638257863) (lf 3195205)) (node (node (lf 1564815) (lf 1080962874132398132) (lf 1564815) (lf 1564815)) (lf 128107132035269) (lf 139104127590573) (lf 92369916002344)) (node (node (lf 15772000427) (lf 138551887888456) (lf 15772000427) (lf 15772000427)) (lf 1728595) (lf 68727329300533) (lf 138549404860480))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (node (lf 16577388695) (lf 127552476479496) (lf 16577388695) (lf 16577388695)) (lf 1925349) (lf 3187075)) (node (node (lf 1225023080049508360) (lf 819750793988456494) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1728707) (lf 134154915053656) (lf 1728707) (lf 1728707)) (lf 108807751488355205353373736) (lf 3473755)) (node (node (lf 99517413531813) (lf 112162400469046) (lf 99517413531813) (lf 99517413531813)) (lf 15772246155) (lf 8523735143) (lf 107213927219244)) (node (node (lf 130304812884133) (lf 1080976068271931468) (lf 130304812884133) (lf 130304812884133)) (lf 135804250415315) (lf 2023543) (lf 786467))) (node (node (node (lf 13355901063) (lf 9371729710346070769708) (lf 13355901063) (lf 13355901063)) (node (lf 417835) (lf 90169483231246) (lf 417835) (lf 417835)) (lf 7315726437) (lf 3424537)) (node (node (lf 12147925139) (lf 7896125293534955274286) (lf 12147925139) (lf 12147925139)) (node (lf 1035945575462789314) (lf 118760409858116) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7449976939) (lf 3211625)) (node (node (lf 88859811120682653817520134) (lf 1144014369366736950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 130305886822541) (lf 1144046262788341934) (lf 1144009973803499566)) (node (node (lf 131403384938639) (lf 136355548954736) (lf 131403384938639) (lf 131403384938639)) (lf 8120901719) (lf 136905775440087) (lf 17047249022))) (node (node (node (lf 9597722763) (lf 94564442964012) (lf 9597722763) (lf 9597722763)) (node (lf 12685058221) (lf 7969930269934786052116) (lf 12685058221) (lf 12685058221)) (lf 16443547845) (lf 3391797)) (node (node (lf 5972877333) (lf 819754094670823476) (lf 5972877333) (lf 5972877333)) (lf 57729796874309) (lf 68726792429613) (lf 3187075)) (node (node (lf 22542605918217) (lf 16912449600) (lf 22542605918217) (lf 22542605918217)) (lf 663625) (lf 7986913395) (lf 1080971125167358006)) (node (node (lf 8929043885775664726162) (lf 9372063014101892137072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1810635) (lf 1693419988264484952) (lf 1135039060579942512)))) (node (node (node (node (lf 7158066364012550996100) (lf 92365419708456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424633159703) (lf 7674728314962298044424) (lf 65424633159703) (lf 65424633159703)) (lf 1827031) (lf 1139544861982818492)) (node (node (lf 3154239499) (lf 9150666019036560490540) (lf 3154239499) (lf 3154239499)) (node (lf 175926223028284) (lf 7969930279830390702118) (lf 175926223028284) (lf 175926223028284)) (lf 16577781959) (lf 3391821)) (node (node (lf 319523) (lf 9298239976024551850036) (lf 319523) (lf 319523)) (lf 119311039013001) (lf 9298240007368016167084) (lf 92369916264488)) (node (node (lf 1417261) (lf 1144024264971386952) (lf 1417261) (lf 1417261)) (lf 16309182611) (lf 136905641320629) (lf 1135017070347386952))) (node (node (node (lf 1543626759) (lf 1116985074618466344) (lf 1543626759) (lf 1543626759)) (node (lf 12282405033) (lf 91268860657676) (lf 12282405033) (lf 12282405033)) (lf 1925351) (lf 3416479)) (node (node (lf 1204243) (lf 9371765740242601426990) (lf 1204243) (lf 1204243)) (node (lf 125907840344261) (lf 1933420) (lf 125907840344261) (lf 125907840344261)) (lf 136904835915977) (lf 3440993)) (node (node (lf 125905424130181) (lf 9371864823832450269238) (lf 125905424130181) (lf 125905424130181)) (lf 44535388872717) (lf 110621361578709332567834670) (lf 1135014320024813612)) (node (node (lf 1062944631225090188) (lf 9372026965513663807564) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 135804116164759) (lf 69826975260759) (lf 16107044899))) (node (node (node (lf 73733) (lf 98967589650476) (lf 73733) (lf 73733)) (node (lf 1548459) (lf 127552879132686) (lf 1548459) (lf 1548459)) (lf 7852630117) (lf 3162407)) (node (node (lf 3691175955) (lf 131953073193006) (lf 3691175955) (lf 3691175955)) (node (lf 1646665) (lf 118760544075846) (lf 1646665) (lf 1646665)) (lf 16040943819) (lf 3375473)) (node (node (lf 127005338443943) (lf 109957605818432) (lf 127005338443943) (lf 127005338443943)) (lf 8707854109071898132620) (lf 62129722695761) (lf 98962489376803)) (node (node (lf 1071961176664260750) (lf 139654620758136) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 136903762043081) (lf 140204310421687) (lf 1135024762163740739))) (node (node (node (lf 13624270987) (lf 1144008871808335916) (lf 13624270987) (lf 13624270987)) (node (lf 16980091053) (lf 135249997512726) (lf 16980091053) (lf 16980091053)) (lf 1892455) (lf 3506487)) (node (node (lf 153937533648916) (lf 1135006070465888308) (lf 153937533648916) (lf 153937533648916)) (lf 57729259970569) (lf 132507057873101) (lf 3441021)) (node (node (lf 1333088032240467976) (lf 1117010363385823296) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 5436448841) (lf 16443662515) (lf 1335360)) (node (node (lf 11363716799950764785700) (lf 81372987424776) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 122060556353738) (lf 16712130793) (lf 1144050655733727352))))))
set_option maxRecDepth 524288 in
private def p19537 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c0364027804e0f2a25ac1ed019d10be25b842f09691b7636a84ac85b7013c16d46d38842046a368c33501011b3e31c86628be717cc22d80270dae1a5c5e245f388b612c224bc5f3095d0aee19f82ba890b12140e2416f893a05ba16dc49705b503160628b8c8d9b09d45ca46c582462d1a361c2b117351ae608e8b5c8d2710645b5412f823a04ba09ac11d026904b608e812c8267047409942b985520ae20acc11f02b10b3e15582ce82ab047c0aa4153823e054a329c6930ca51a8e36286c28d0b1b14351463d8d0a18f231cc6b90c711a8637286a08ccf1b94333464f8dca193a31ac6fd0c69096637e825881871bf4061469f8dfa1a7a32ac7090ca919e638486788d6f1b7437840018dee0002219c6d308651ad636884328d671b3c21946838d9a10ca1f8c6b707e1195635983f08c6b1ad41f842598d060962061c6550185000631a80008c7318e4000463d8c7a00025b7c04b17592ce60908b9085bb0ad416e419d824a06720b7c12302dd05b6091816c86730ad419c414d824205320a5c1210295051e0908146829304840a4416b824605aa162c2b105890b2615882c885b70acc16d41f7824e07da1d0c2b707410b0e15882c28477015411d4b1b852a2dba02cc05916710af62048b1a838b0bec15e41bf837e097c0e24bd189360b625e7c4d90a392f36025806a961b0a4458646658d0a19925e5c33506bd08a61148266979301ac5bdc00501552dd65bd84b0968703cc003806a857b009c5ba8b33057908ee091823b168508d60918235094205b25d2c12317490af6154845b05790e9e15583a6978f03241ff4bc585520af25e1c27b04cd05ce02a8123047605ca1d3c3a7059d2f060298b3e974b12845d24bbf836a099a59dc05916752ef633284330d0a1b4a5b0c41516c1118e231859a977700b403746818e121a0412c4bb9888e154a5dbc02d00d92cde0918b36976b176c1e442c785620b1a5d9c02d00d52ec61fe83fb07852ebe13281d8975b00ac0354ba786362e9a5d5c23701e52ea611b824a8df30934125829304230844102826689f7135c27d46cb8b96114a34cc6f90d9610ca0b8c12302e118ee31d8698974f11b426a4ba5846a05c25d1c4d90aa52e862b384930aa5123e0cd826682af047c247821f02ad2e7e155848d074a0b3a5cec3fb06b10f2e154846305790f261e483f907952d1602c8b44973715ec23b84528cbf0ac432f4b9980562e225cbc57b0bf617b216bc2b305ad2cde02c8b3690cb09bc135826d10c916d61f982950c5d16be2ea8b5a828b048401881448a4b16d421c85ae8a47149421b8522972b101c0468b6909f206b45c9c7010cd71b94335466f8d2619ba5c8c47b029919261be8648971f15ec2d64b8d81d2032c10d8248846308c411582668ce719cc0e74b8b818a036a5c4c07701352e1e0918173894205ca5c2c0ab032a01dc0e14b8389de2baa37ac41f07851ba6111870d0cf71bd433d469d8d3a1be43744b81824a065400f4b7f8022114a375c6dd0dd52df6091849d08a52dee2ab86d48dff000432c86f70c691bee143829e8c7f1bec31f86bd084d1bce37f85f50c8319043794b798cb21a6e37b869a826304740984b7784e6183a15dc2a908b60bdc15d457d8afa0ffa5bac45b05f612ca5b9c421053618c25b8cb65084d2dbe20e85e50c5d2db6265838d0ae92d561438b5496d716e43114b6984ea13e43094b6788522d961518b638d861b143474b07880e13bc583447188121872039c61b0c3a15ec238845280e301cc001807085bb137c19c405780ae0b725b0c42916bf18a432bcb030d750f0637a865685bb0acc1e0849f05b92d7622e813096b70a543164b5983e6099a5abc03701b52d5613782a296a703140794b5184da2c7231dc63b0dd92d3e32d86d6969b1ae434c465b8df2196a5a5c49705b12d260638266843300d410c80da85b30acc16c44a38936128c0ed4b4585662d12387c52703bd1aa638786a8968f05cc24e84a10c652d1625182d8968712840b84b41824605ca353c6a70e121aea59fc2b305b92cf659a842896770acc25182dc9673048c25181728ddf1c2435346d98dde1b6234bc6f90d2d2cde25181708d5b1c2435646438c861aa2334c6fd0cd12cd658286bc8d631b1435846af8c821aba599c6970df21b5a598c593165f09cc30846df8dbe1582596c19303b52cae0c98519027606f2594c4350bd52c9e22084470a9d2c9621a84370a9d1c1e24c85ea8dbf1c1c38486de8dc7190c3714b23883614ac3114b21824a049c1334b1f8326070258ec52b15f52c6e13f851b0c3d2c6614286c8962f1b8414f46518d1e02e4322c6450ca12c5609b827703752c4e34486778dfa19da588c2b5056e0ffa587c20316152c360f58b0b832609dc1334b0981a203fa580c593053e183c370cb050d11192613a84f10ac21b7c37086490c7e1a9c37d861307ce2c02364c1e70445197e23b82c68aaf1bdc32f45558aaa10fc2ab4691853e191e32386908ceb191c33a46378c6e1b2421946738ce618a2387c6e50e1d19ce38786e50ce519c63848670960f158430986e1160b1bf437d4b038e121c1a580c3eb06dd2bfe13b81bc95fb10cc36a86f70d912bee1448af988362bde3148af5854610b638387090d0d0a9e1bc82a5882610a2127c2a7049e0a92215c42d07ce10aa579c2850549) (ReplayFast.packedGroup 6 0x149c667c4210c551576665855c999b034406e80fc99972afc663c4f1111d329665289a48abb0914127868b07821a343278241112e254413c855c9987075408d455d907a01842ae840b1986043c0688bdf01fa174c662c0e713c5330e14c883d00c2020c62a80b5013a0d942108bdf0236015c5b78a128abb26dc1c884f906ea2aba0e6c245048209bc12786890d1a2c143278cc3039a09dc2058099021e084c0df4235953a08d45ef41cd849e1a34333864f0d0e19c413b8cc5136e20bc49c88d900c20a140a8818102fe04a40df81bd0106063c05e855d03993316127868d0cce1a24582827704de101c6528611107a2544475858900c205440bf8129037e06f413281050435330e14c8cc719863312664c54d08a533160c9829904ee09144db882f00c20df46624cc7994a273a661c19304ee02646614cc5817a020c661cb0b1983080c0e14cbf8bbe114a65ec0a519770dd405d4cb9811a307e1ba8c1e993713e464d4cb7811a02e25cac19717292c5e1428b16996b0df46578560996709f404c81c0996317545ef4caf8a4e2dca656c5490ad932ae1378c210d9a1c1412a869099530a4c13341cf814a073a653c277026e304410d4ca589de30c264ecc9d0c25328e15f847c994309940e14c9f8412070a64ec7050c8e093a2ecc0610201173e2e785d908a5326e04681ac993309dc0a18c97832606f264ac08d18a9150e2a1854708a531be1378c6e8cbf11dc32f413388ca04ca62ec37318b919ce20d867297e70a345f94c7d84f631f25f2c04717c90c2e01b830a960309bc58041b988ea06e263dc20d18f52f1623b8bc4968300e45a04c47881a311a59cc0391671324e2018381085130a661481a8981710541bc8c0a99230584024818c97e710645f94c8f8b9e17646384c8d88320a242dc8c3b049d322e136829c8cbf0b0c205865e991310542134c87990a114c0f78b0a990b057c2a38b2c990715245b94c8187a610aa32bc4270cae189a5f4c29117d12f7e2108bde98ff2d8c2144c7d8b4a1862608c26504ba04dc0de46d384c6096c28981c08d9700dc608462d8a3611c22e8c2990a9218b21d4c3a90c690d562e886ca869b0a6c2108b730c5e1514365425385361b4a0dcc03103720532113c34d06aa0ffa112c22704a6089229fc4d70a7d31ee063857e978b00dc1644b758052119c5e24b5380962d4a099c1fb026505565ba81548be70bec2f941318052119c0984b7f80262dfa5a7cb4f0d712cf659e86128c7700c463d44638c76118a63dc4750372052263cc4990aa531de344829c8cd719ac3464c75847a092a5d0c4d9174116762ce858698e7167430d4b7d89b22df2638c4ff0a16114a637c405181931b620f85db01e20f1a635c281081a311c30e859d18b531a626585d705a2151c0af84a48cf70a8433d868a98cf137c1ff4c65871a0b041964c6381d603bc00f4c6187ca0f2262fc19903bd31762018c1e98b7142427e845298b316842d4845298af10545f78657084d315603080bc8ce70644052867298a7104420a898098a3110421a85b08ce70a3c29e867297df0a345f74c4f885602e4329c6530d8d019603280bc8cbf11dc32f82c7189b025408741af87fa0fec1e341ab835e09440d54adb959e28bc1738ada98970be417b8a3695b32b44512830515b131260ad81dc988f0a0430d4bd797ae0ffa30ac40717d61852611c40d184530961368c2498030a640f0c5d3083a18ba0eec1e104c607725b4c40318022da2622c50f06b131062a48c40988714945614c41853218c261fc53d039d30f614f8c3b885a189a0b6c4a102d930e60c886cc986f0e740674c3589522aea619c475029119d60e7867506dd30c62038612985f17d45fa86268e1f02743874c2d88ea051a615c5d50c5d30a612b81fe984f19c40e7447988f211d430f4bef882a2fba612c1910359185627c84070c29308e140861c9843101c5b44c1f86620d1260ec5a50c35306e144852b08361b7a60cc5b70479305e286850108a5301620c8c04982b0a243134c078836301a609c3fb06bd304623982c6981f2c5c3084c0d853e1b843094c0b8a561b7a604c3fd06bd301e2958628980b16e4313456589521592110c15104412c1e198836e870b0e145834c038a221872600c7030d46108a36fc6df0c512ffe1e8842a97fb1aa41b54bfb8a7a18a25fcc6290d520dba5fbc41b17e12fd6320870c97e7171c3134bf1851a2fbe2dd86268ceb19d435546858d0a1c0a5f6c33907fd2fae38086a106892fa60ad81d888df11bc0a34be7805e052216dc31305b52f962488154978716c42d581eb17852f8e06381f697c32f4c13343a780a20e9a5efc29b0c5d2f460298bd082df01440b74bb988822ee223dc03102910ee623d83b88aff15fc0fb4bdd80aa08cc0b84bdb80660b12185c30b058d2f6623d803905912f5e03d82dc97ab06741334bd389c206725cdc447086e16c21dcc039058d0ed61dc83b507fd197e01b865e8297084c0a54b958666138a5c8cb7b00d92e3623c814a96d70fcc1e34b5d84ee2c7a5a3c47b02952d0623d814886c7005406d435d86ba0fdc1b14b338a2615ba1d3c1d7093a2d020b7c1d702dd011602283a68e13109c31a86bc8dfb066c22946f78dae12b2378c4e100f20672372cb330959134e24984690ace134a15dc29504cd008e01182ba896f)) (q (ReplayFast.packedGroup 6 0x184a0b6c18102fe11740b642d78b8217140b6c6370db905ae0b6805902d601541e441cb83f201dc03886c304de0a74346864f0d0e092c6918061133e018414d84210c6218bc2a285b70bfe18042e98a19142e0b5c0e58a1305de233a415c06100c620aa0e5c0611a4202940e5499f91e234844cf4a09941205e451b4d23902220ac0318d21814a347e1bb80ba874f108414d83a69a0b34144aa4d1d84de1842319c5e50c65346e2d28c469a33292c0568a629a2f2c744f64d15826e06fa689c41b0c4d344627989ba9a1f020c046810f081626ea683c67116e6149c6834d0d8a2606fa1a6cb730a820d3263bc26d0cd231da679c08d013a33ca362cb1100e50e9e36283a7199d342e13181c29a13143c2384d0791de226c0c881ce9a0b21040a888ee97f7106c5fd41cb8d8624d446781cb10550ee61dc8d0387ea0ff41b04d01824e031241ecb1d1079304e1f98c1299ff065c1334cfd8816269267dc5270add33e65d280ba995b0264656466d8b6e2f7a322c6450cd90b361bb82cd06d9072e33c867102a2072a67bc1ed1615338e0548ce28d0b30843428cea989b036462641cb8442095c0e54b33871a2cca618c4e5186133d620583f099e70dd405c4bd7821a02645eb4cf18156094a677c0d701b2007a676cc8313a933ae20384f9197133a613b8265041206ea362c1730d8a014412943a7874e1b1402a811a99cf146465143bb84ca097c1dd4ce586fa02ea671c0a7003d332e0f7858688c7118c0134cbf850a0a8a65ec4f1110916064db8cab112d07361b0831506bd03160f6801e80ef242c4ea81cd00ee03146418b73118e21dc2a285411872259c1c685810a16329e26285748c9b1a7c32640c593aa242c0e68077018a320c1f88ca716e532b6205810e994f142c27f85450b03108414d8bdf04f2102c5908b1108a607bc2c08267162a0ffa650c083021d178e2f18cbe9937057405481dc97530d5c1964ba58c8a1a3a11ac1db046a077a58ac333066a0672475cb21162a099a37ec2990bc6177c1ddcb210dfa099a062c9d51216073403b83bb11d6031258ac207040607bc651845291d7133c2ba838d07e103160628b728e43018465e40c591d6149c125826f0d860a7434486690d0e19e437784cb16da15d45ef83710b6e174c39080c5013a094c06e8b150446089412b815110a2326c46c4b15814a22ea361c2870d850316062829c91d7090432e43f1911e32ac4d243bb93aa242c64181cc857301445d2423580a205c2062c68d0c9e018405d4077818a08d45b987890f1a1434280834d00ed08d60628b730f121e3415c8253053623ac0ca85450a822f7c11a8237175204dc0df81050126329c6318b9685730a6c4758195199602ac02888c717be0ae42ba84c5099e0eec40f8cd712550ae63c687890a82332c14d823511d60654055805100920dc41c6856b12ce101c15c83ab826e063215cc9670662207c5ef829b11d60654055805300920444125806116360ae45098a0312f6193c20b83ab07e108d65ef829b11d6099413b834d0bf6050c10d8105037d031606282348d870a1445d40c5818a2dca1ddc5e31959031665080778a8a15242b4856704ee0a6c5ef8b2100ee094c11b8ba900ae05cc09b818d00ce1b0c19283bb172e031407946c3846e140415886c3182e03142ee80f280ef0a6c5ef85450a92159c2868cad074e092c09b818d00ce02ac03e80771629337e0f78266994315142b4856704ee0a6c5ef8b210b96180460b883b85620acc19244579942086a11acccb08ae08d441d84c5099e12ec66f4ce184ce2c840cb845299bf108414d86331752046c1258cad84ee07ac2ef8267032a065c5bf80aa9077332c13b856f06e220ec11f8137037a06fc131808311ba2d54346864f017202f404e805d04a6063421080550d8920ee2b783711996093c346864f08420a6c319824b05730a6c210827703d608dc2ef85e304ce046c0ca8197013a02ac05c8b7f0106050c0df4235999615142a0842105362f7c11a84c5099e23ac5d48195023602ac5bf85df049508d616f8575071a15d41b8826f1996149c11a88dd16aa1b8415c423597be0a6c21082350496093c55d8b1b046e1a1c346811b0dde193c04e872102f602ea22bc2df0996093c346864f08ad1c86408882f10760cc40528375082e0dba22bccad048a17c413b855b0aea15b455f823515760dc42a0848708ae0a6c2568b210dae196c390817b02f2286c05d8a8f013a050466ecbcd04a51c860cf8721025e0d340a18a8e99b700cc1644cd9802a03ca0e6c1cd12e10d4e1a9839099af054454e4cd5865a0c940278b3e99a701340b54cb58092094a0e6c1cd09ca093c34686e3196a273a663c0af1495330e2728613080e2692230c39106fa2aca0e6c1cd08c22afc66389ce8cbb197412581eb052a09e42108bdf16e6099c5d484e10236329603e819c8cbb0a6412581eb04f210845ef8b7304ce2ea4661446184ee093c3448b051996334c09b89cf08c202640e1819717be31e45b9446184de329215cc13702ea09dc0cf8c11157e06fc0de8a8f020a04940cb846117be2dcc10d812f09321624361865d0c222a9c5a684070571334e13b824b03d60a545ef8b7304ce178c0cb855299970a640c988eb84ee06f42aec20304cd07361228241039a1574665883d12a223ac0a8823499a3) (q (ReplayFast.packedGroup 6 0x322c346868b0c9e0f0407e8c8313da28dc1be8d0f017903f6097802f113625544c3828519161a2c1e0868d0c9e1a2433486870cf209b44f98d17048a2104097889b04f207b406e810101fa0f3c0688d0f017a0dc41bb8375133a26ec265840b14162db40878bcd175107b61228841025e226c13c804b13ca039c2e380fd14fe088c06885fb04ae0794094821a809704bc44d87f10fda053c14b841f03da046c67989ba805f09140fc802f0c4201dc4cf402f825e09140a7804b125621ac3b9877512ae09bc14482a30d0e286c6558b03005e24e45408a0b03da01ac4a5841b009e189c1d68aaa80970914097814f052e09e40fc8a1b164201c403b802f1502039c025864d04ea0cec58e87e513c607b42c0464d90ee225c1378b1c809701c4265864c805f0914038829704f2044408a804b179a2dbc53181711766001c0178a4b015e099408780f304362acc1fa83df0bf60c3c1e1464d851a01c4097814f1502039c326833b19562bcc3438b030836189c31485b7043e149c54e8573166e0c7c1c683c9135d193654080e70e6e21dc4fd889504de2bcc29381ed0d1215b44428b0518610cee0a782970f1a25ec20f811b013a07b44b38ceb0c9a35520f6c297083e046c05480a7141607b400f80d7186d0c8661a837d06422aca0f6c1ed024e0cec5058d5119c527ee43b886b113a0a141378af882d3127406c80d719c6317c0ee8169003d1276092812303b503b60af81dc81d303b4074801e82e3077c0ec849d02e1257e13d8c1c919f353c03b882a80fb01f45e947eb80c2207a0d4c0611015053e0a7827b199a06a2362cb2108e11b0e4fd8a0f015a02c452144ab8526227444c880b191a018444a80b5013a1bfa238c40d18461b1426c8b72839f102423885030d89053e097814f047e090432e81a9825e352446e81a90ce627520d4c4ab1139053e3f5814f025e226c4c3826d0d860a746838686825309e409482131a1e06a20a7c7eb0c4204bc13c81f900ee233c69f819104ea053c361829d0d0e19c45b98527039d0f7613c8bad01b200ac087414f8fd618840fc8077029e26141ee895e975b32d40364a0b881609e462648cf90a2231c13a8cf5119d053e3f583a7025e09e4122814f113623bc4208d0512aa01846938a0b17662eb46878a3e829f09143f58621029d1fae4ea87eb1abe19cc6af812f1aad357e47888c711da22ec6adc24f0d0e2c0c5fb47eb91ba04bc1228d5b0fd619cc42147eb91ba04bc1228d5b0fd619cc4ab4d5d97662eb408747eb848a1fac46e4d5b90d61fac4054b298af62ca42d54d519622102c3d54d49918e21dc3398988972730845c98d50999b1034611829b16e62c8426c86c498570a5461548cf919e352403183770d1a1a2c32783c1017602f404e808304a6333408744ab851212ac127466b8cd606b26acc28f014a14f420d8375066219d26abc87711361b7444e4ca983d632a26aac375196d354e29385729aa3023427c81aa9a9f01844204d4d962a099a6a5c4090a1e187a69acd350c250a8e14482a29a931b0c14e4d4780c2040a6a2c04900d503f603080fc9a87105c37786ad07df0dbc1f783b0987f0a3c0528c3e9a8301844194d3f825e223a69ac3e70c511bfe20f80f10235128625085ea825f04bc37f8c46977f037407f46ff825e1bfc14b8bbe8dff04bc13b862d025e16a413b840d042e043c04982c91a6a04dc0ba819f177e044c08b8a8f154e29d45408a6311ba04741548131005200fc06086fe9a7b10845884d3b8a22308a69cc3751a6f029405c4d35825e346c1258293177d2fe620d8bf88d8b2f7c5b9842109321b125dfc277081a311c6118217040e2efc0874d33842e043a698ca1b153a05dc5474d2f84ee05046914d2d888611242a7412f825e25c2695c39b0b9a167c6654a2785ca289a1eec3dd07ca2ae265ac04b196934a650d804914c5349e030815119ca01240528a589a4b286c676ca7501ea2a02672c15114151bfe04f86fe99a7346450d4a0f93fa28e40598a5c93f727f44fd80af142928260308a09141d330e104826699332e8c5c24bc980922f22643c04b01e52d0e0258b42961f001c079412f825e274a51bc0d101fa0374129809d19c91fae03081511436334c54e412f825e1fac1378b1d139d1fae51b814f83f201dc038883300c2286a097c277025e064c58787ed0fe205b40a78137037a140414b8c868b8b0a5c585416d8a1a32620a7cb0f108233b4144812f0326093c343868d1606193c33381cb0be2053c1208954829f01843f787eb0ab60a5c20d86270c5217042e285270a62077c0ed809d029e02ec1bb816c961f04bc137824f0d122c14587819304ee330a587c297161d330e0dd81bd0132330a691c093037533b6676812e933f01c450d41cb961a092a097c9d3039609146918289039604dc0ba826f0ab6067c0fc899f05420b7c267868716062a3c55d845d025e196c36b84b1090612043124d23839628de1228a369a43026468a4a3783f201dc4cfc3e5132a2ae41ee89d08397072c46e86dd84de0a2415184ab8d0e2c0c5fd41cb8396090412781f900ee20cc0e581eb0d1a1a2c33383c10c821b7447888cf11da018414a84ab07ba06042fb8101029e16dc06e823c8dbb1a3432781f900ee20cc0308d211329072e13786c3053a1a1c58181cb17f62372177c4070682) (ReplayFast.packedGroup 6 0x1f458d8237020e2a0453a80f703db0f8c55c41d3939e2f7c0e981ed020e2a0453a80f70697180455c41ed939e32c45b981d304a6134c5ef85cb05360784210852706420e140178b2104ce2fdc0638015001e03345408951015604bc0f684c908162aec08783ff069e0d2c55f855f15650c8614d82810d89074e0888175139e0a6c2f88cb103c2074c085810714c634645258a75143602bc65a8c871566001c03684d1063e0c3c18c8abb15722aac2428aa683a7273c3c6829b03c232c42f8802f17be08e406e817516e6126429385b708422c842388267070a245c2708c1d08aa13240ce81c703a6015c55d8a9d1556121c5f285570daa12cc16f838883db148c0f6839106422aba3c6c00d002a27b21c2cd510fe21f941c2878c93db0a6c65881e101e5254666289509307121c5a784b292ab24ac4aa83851271245e48b8950895724644778987050e09ac2554917930627b41378916847308e46034c1d8b960d545bf801b01e5245e4c1891717eb0a14255465d800a1972115c22b17ea33fc63c4c198a2e168c30c41cf9642073a603c0cb17ed01f65fa807c97ef160c0fb4bf5845608dc13381d504a501f6115823704ce01f412949e5883602944f24bf183a208f25e9c12b103d2f3e57a8bf297872fd42fb4bbd897e0caa5d9c27d19592ea60bd8a9c96df09ac58e4b4785820d82595cbb3005a003c06d4b0f83922a72100c26b0401273e4e789d495fb00d40dd49cf92e2273c144824f0d0e2c0c60341ed83da344444d4af984d609b44314af7823e2ef40a9438584de0e1251bc26f0c25283e2e6839b078527ee2e685d7182d27be1bf80bc8dff10d437f49eb8a2632ca4f2c53d0dd10d8e0028362912f2c945e741ed83da13bc65e41ed83da225a316c27f0c59278e13f8c72936f149c44a499f84fe099a4cdc2990326099c5958583025d0e261c48393156525ee03f83389297005400780aa926b16141ce81f691d7139460f48cf83ce07fa44ac15b05222cb241ec28915ed20ae0fa82668fd709ac15147ab8b7217d23baca75020a292a39bc4d116951bfe21b85588dd30cc41ba836e8d9f02ac08d44bd81ce12f2322c2ab0c891b36142828912ad1946328824e8cf70694340466b8812145430bc5a30c2d18ce14a86328cbb000c055464d85261bfa322c0470d9e2f92307c4e50ad916061428c8a89a7075403e44bd851a171c3748bf2895719ec58c43f1851a301a11ac52704690df601c8b4682d3001c007806a829f07040de8031171904f61448c06825f152c66440fd84ae2c3c04d402f825e053c01780fd027a09ec14b8b2108e2311c61184e5081a05a412786890cd2223c69984e5010615340c7820704cd05a64c4898306fa14ac20d86df051a08fc495413d988e16a42d0827b1846342409e801900161cdc3d5809b011a292a09ec27b052e2c842068c5b0a86057c25e816903ba043c5cc8b89027a063207ec02f188e16a42d085a51846139413d814f052e2c84238840d025e0fc45e1818f01fa134c12786890d1a085c334864f021e020c255854d84da06b2269c989130a207c4c184a90a562aec2698ac081fb00bc62385a9029e0a5c2d085a507e22f0c0c7812f1846139413d8b2108e210346848217021e020c4b880fd113a210c4de826d06ea06b43228c5481fb04bc0178c2309ca311c2d2827b081a085c087808312e216a40a782970b420fc45e1818f03d60a2407e8c8b04da19aa1f8c02f188e169412543dd8222349219dc1191622338a190c37d06ea26da12bc00d0006026a111c3f9023507b627c89b68317066404886d08253026c087404b8346183a017c02f047e3504097802f047e090432e802f04f204bc120814f052207ac133818f13aa03f4094898713de093c646868d13ca193c078804a825308fc50d80710482053c366818b103e261409483211305062e11f829103d60a2412786871606106c31385b7134a282c5e6806b02ca08f2094ca1b00e2259c505838d00d62acc694804f06ca2aaa07ec29110ee2264144824f191a106c343889516061bfc078862703a23062017c14f025e00bc12580fd00ba062c44d8955130e0a14136806319162674344868d0cd21b8c0f687f1052e09e46418b7313da149c2a5854d06fa2acc2b085630722139425388eb031e074c094818c83db04bc44d8987050a322c3438b0313de27542dd8d12831703f40a781f903161884641807707262acc05980b11496298c082811119d9062e07e802f049604bc4ea897104de093c14486870d122c0c58281ed00c632ac0c5825704462c7420d895117e227aa12bc99b17ee24d2111c4cf071a15d42b984e50a4e34d20c5c9b917ee24e207ec9d301fa286c310812f03f201dc1ee840b07e225c207ec02f01fa25544c389ef1ab627ca07ec02f049605d450d818703122a3c0c58abb08ba04bc0f68971049e1a1c3468b030c9e27546558275163a33f454e8487023e053c14b827916420a2411187751272106c505862901fa149c0ee42238512106c5f886270c521fa425785c10a622bf20f6c87710d6227444c826f03530a2420d82a1085a2fc207ec279013a338c05a80d7194100be097824503f200bc0d48d4f119e09d43f5828919161a1c6558b0301fa018441e40fd90560184265882f08360e346a98628805f04bc13c814f005e226c4aa8987050a)))) (q (q (ReplayFast.packedGroup 6 0x19617583051439007603287bc8033007400580190502103468d8d3b01b604a2032c37b00ca2aca173c3cf05c620ec3ce42c587520daa032c4090ad21e0c611840906e201942558527190e29f43eb42b5851a2d82032c37b1566102c204835906f60ad4158838d0ad20d842048443089212ac2ac84090ad2308c255852705660ac417380650f4226841624065880a020c228801d001610545b0842905120a34360877b0ed6193c171806506761c64326824307c50b9e158879f13420b9c55344098f7a34b43e5840908e234b42108b110e9a1cb41c88aea881334b42388d3d089210ec20485208e5b1cb43fb873f09e61eba238c47113da34b2238cd2d0fb211442248443087611c428e85531a5a108413e82b717ae2c7a60ecc1d0855312e6258ad898e710543eb49ed98e60e423ecc2b50562102c04c835a8813102428f47919a861aea2b3c567195a12ac171842116220e443ce877788860acc009800b0562335437bc6f7064d159e00e80130eee159c69e8401195a0f3c3ee86c10c9e0f844f6842116220a6c25582b30562046c04e838b07220ca402e80ba8eef0a6c0f08cb109561f643c8877709560f4c2088d3d0802114421386c70c8e311423887f696e309ac65f4993850e10441e98b708f9712ac37246cf87222b9a2fec38b13250bce1798a1e8acf17f45ef4359856a0ac42b5856706b112ae367845108e231cc64187cb07b612ac3e84cad85360782650c08d1a711b3e00e801300321084641829b13da1b3a64cc2e30f39321e20284030f5d31fe05286e89623102c5884c73881634f262fc50f1845315613f85110c31300e13f8c028e77102439d422b851208aa626c281021d1e9e204895e845709ac115474d881a2c42255c7a70e9a1e0c1c184ab16a931161378cbe98770a2432b4be3870610a23d6c0dd01ea046c04e80b68e770ad41588c448e5b1cb43d684f90e751cb627784f10e590b8e5f182e2986f007400580da85c70ac415982e294430acc15b8a20944f0bfc5134be385be2686009800b00d90b9e1598aab05ce286a3eec413084d1bde268806a8dcb0e2c3e2469d87b60f4c3ee469787b61f2a116c37105620acc19283db0f96132c15387c48047008c17b86e4845308b411442e5886a10fc29042c5858a0b92231c0470aee2e7c34e859a88630f6c56b402788b6009c231869708621bda026c04d00d520ee265883a829700d40a546458a5e14f44d0411f823e1912332c11f0aee087c219866502b1234e2028aae91a3234c29588d096cb12642ac4155808e05521c0c38109de2cf2585c20917c50556243815495bb2d8c65f4ad7851210145b24a2b8a5a2d82512c27509e22cf2178c277161633fc2a942e385c60bc451542e985d22b7456582f515bd0bc656582fd15bd0b8e1718a3505ce2b5a171c2e305e22892174c2e915ae0b8457342e985960ba456882e315b904d60148134986b0a2420c8c3b139d264e1c38383132530c613b8265198112f60f384bc955f10541378aae96cb09bc5b28c88969f16945a74c2986f214ac60fc2a7183b158437186c098330a84255c4ab0d1d303e0a2812b1521301e13582a087a310441e88426858b0b1417f82f3154511c6140847097f709fc60c4be7851e2fea099c02502652f861388c28967b101459e4b5f84f233bc680821a96a70f644ae4a33851a22da510c5db0785286620a8b5f084d22fe1448287050a22fa414c3d910510d5e51082f7146501e603c826685770d5c15d4a1384760f0a162caa505ce2aa201cc0390589284620a8b6685cb286450882e514252d3e13d861e95eb105460a4abf882a2abe1448b66954310ac549cb63049d29160908a449513103430f4a8786520ac415f845294fb0a245b04a7180c604022afc2ff159905de0bb855e948b04940de4a178806258a506c40311a9281e20287d0939f09bc15144c984f233bc68084c8939309ec2068267040e187a2afc3870abd266e127841518fd25ae202897692ab16ec2e3897e92a30f4c4b7445785121b1201cc03908ad245e20187a6904f09ec62c861e8caf105432b435988160d623f8c47517cd157613b8ce0858711cc16142bb88e6336a107c20f0ab905ee0f582ba82ef05dc0bd817902fa28320bdca0702f62a1a0bbca93146605dc550445784ee00cc01b84568fcb1014201896a8f1b09e4062cb21018a099a362c26f181d188652281a7151118561ed89748abf0e0c413422185160882269c405080626aa264c10f003e0fd406744b394fa285c07a8a7089571a8c215448587a60f6c4e4446187b617da22accf9049d0e261e983db12fd0e160068cd8847313e413a861484572bd460241cf8536073a0a2cb41185a05141ae41d38b12186a0b9c9d30b26242a03ec01503e22f8203bc9cf005e01dc1268cb1048d01de0178077049205cc03e41398272348a0b9c27d139e2dcc14d822b17bd01de03b89cf05360784658807d04fa2c841908b730a4e10845ef8385150225440b9899b08c105ce4e78b7300ee094c540807d17be180455c809d04fa126407c8d291436062464c4077939e0a6c0f08cb100fa09f4017832117be2dcc24c85270b6e108431080dd047233fc133819302e60e1448b8c1d027613240c685fb196a2d4c6438cad000e01b45478ac314ea25540fd8077095501f601789cf16e60a6c5ef81d30492) (ReplayFast.packedGroup 6 0x1d5a296c78900d61ddc140832118460a0c14b8d090f321394296837b0f1e105436f46618e561e643398777052e1d2215dc6c1056d04ce14b877680d7002400881a700d6069c091812105761ddc141829b022e1b0c1b88661141204cc3028c468cc31c7c38b87150e361c941368403142104ce099824a8bc70234612452d8f1e1d2429687988b5b15a40ee45ab8d8e191c57944338b2e163c219451f827a2f9c3a9449784de2c5c30843d1966a0f42241c4051a3910c61eb85bd0be90aee1498776834f069c3bf41c58c022f7a0d3c133048a17c40ba8431034e17ec302860709060a042068c23021e0aec0e24483887a113c2d941c594ea2ae455d8ac5154e120c0e241a7886204cc1228243188e16ac216810b10ca1d6c3b784210536112c21e80110036048414281e7195a03cc08d872f0b021a1c0d3878d0a3d069e24b81a703f628f433d8a8a8b571ee43e98c470266091443287cd082a0a241508687160618a4293868f0d4604cc2028c6f056610a427283710f8213342b7443182660914004801b01b504ce099877f08621f1c082802f024a093c345868f07821a8c06883db020610ac02e83710d86045c10844318efe04cc21e844f024e04840178279043616ac3bb840d052e043c041837b049e1a343278d370e9510b614d8b208267092411f813305261d643c9843d089e1ddc3cb85ad0b262b0a099c133085a10c224bc7a1157910c611f84310e79069e5368a3b034e29ca218c293087a0494227812702422a3c1338777020e16b453a8ac303f61d843b284310ed110b6008801717be08dc6784133847e1cf40ba8293088a10f409181250022049c0e38be903b60444293823d0b6e10b42f28497167e048c5558a9d17ca198432d8121151e178c0838ac3026629d2216c42d049e1a1c3478b030d461d5414487770fe620041ed84050fb91d5631287770ed210f4092844f024e04842d688010eaa042c133442d8e860a24127842d0c491d562c987a116011cf639e826d0f6216dc0918125024e0a4c3bb823d0fce1ff408880f1080a2fa43ed89930ea91ec63d887ff052a1ddc3fe87e70f9710143e2c24f0f7b1a3c3dac6a3056d1ec61448c8b0d0e2c0c57a87e68f5f103462647a19492069c546479f82422a3a3b0c7e70ec2164c3f6451d8a3a291239cc7390ff219cc3a9479d8b8e1b223c6c011002e320c05547838e0a1de63238c068eef0a0459045e3887a00240928011024e005c2f1826705022e3a398c731049d0fee27e87770c620fcc1fd861d04be138a3bbc25b04c618741fb84e28dfb12ac5ad44538bc21bf20efc1df08a60762329c0bb0ca610a224ec1df093a150a3b5c51b19650e1e1c3842a8ecf194c05d475d87a6109a3a6c39d01d60f1a39dc5e10bba0cf2398cb63084d1c761378c0c8e072e9405e46fd883a18aa0dbc1b3036e099a37bc71d0e6204ac3ae46f58c360fcc3178b2106a91b9613f89e317f61874282833c89b3126430e84d900e51a7626c849b06791a5e1ae8b391521136e160809506b511de2f6817b0bd100ce01982bb059211dc30f407b89b601ec19c400b80162d7a2aec00b0ab9191600588268993002c26440c5801603122f1c00b0f19173e0058cee81d3002c0744567801627ea097c00b025d150e0058ce28777002c1dd434d80160d32255c00b0bc5125e00586fc86ab002c1aa44598016323a229c00b16f911360058c168893002c2a144438016173a21dc00b18c5103e0058c6a86a7002c62d4343801631c21a0c00b18b10cfe0058b8080e7002c039433d8016114a00fc00b003d0c9e20e85d30c550b9e2418459092d04a6202841502510b8e32288d0856f0dec15242b387162d9a0d5c12b03550ac641983d3106108b64a88970803b259c4de8907135e08ac4dc401980320074527833d149900761a08343159900665718a53067e2b52009c5b91829002e3de801d00160dc41c582e70f89002e3c1800b003a0f3c1168697089230dc0098019140e159c55f87d6803309bc135876680270a0415b400b803a08b434b85670fae1e0c13c800b081a006430f84e50f8a0e2c60d400b8f06007434b85670fae0a2420a8449079e0acc009800b05621f44503826f05c61344035832706e22d9a171c2b305620c941b88aae856f10343a680190c3e043c20f83530eed08b600e82b70d2e16243c1801d0ace16943e884490fae281c20a8d1d0e061a8c11642b7803a0f4c15b874d083e1ed215bc2e30b120ada171c01d0876113434e85ad083e1d3215bc5670f0600741e782b3056e0f4c1718767100a1f84135841505120a843438b03182a16dc37a42e38ace1e0c00e83cf080a347438187050d46191c62282e3081e10542218a210ef10b8e00e83cf05c60acc009800b056210a41b8879d0dee0c9200ec7830f421b9400e84ab0ed500763d0801d0f3d1b963d0874d081e2a4c213842b08060dc437284ab0e761ec23d0cad71526322421587d1122e0dc41c5873b0f891e7e3fd877b87162a823b5c805080a2a4c63984268e7f0e341f040198502342400c422d879e08b4214445b89ca308a173c2e70d2d008e22d8022803b00745b9472d8106313a38cc38b0a430a3c515447194c62c3c5604451882a2f8a224c3cf1931110e20a84110fc5102604e8c4e87530744114435986620cee147853d014a2fe2094c63f0c25)) (q (ReplayFast.packedGroup 6 0x15407944db86e614f453e437986f214ac53e449f83261daa02bc49f167e015c029825287f3175461583f909b616d42d785450a8201cc30b804289b707cc2ce44d992be31f413d85a507ea0fcc28484fd0dea069c13085870c56151403944d58bae1734021447b85ca2e8a1fdc54107f507860f087ba87d3106441e42ad883e048c08d42ab8f0628da154cb130401078615681e109b61f3c154856318be1f0c23d878085530f6426c84d50f36105415487c307160fa421442a985520aac62f812100660b4456544db8faa078419087ce89b30f4c3d943e987d21af2235c091012a007a234c46b08d21a4226ac3db0f910abe27884da83c30abc3ea82ad07b61f2415683d306f60782264c2b716c631120f0c29b080a104c65881e10ee21e1c142826f16cd0abe1bd88d30f010ab615687bb055e2b5c3c042af8f9e0ab43dd8781055e0dec21586bb160604f429442af8f4a100c15744a987fe01ec61142af882a1322156c2af09aa0ab425487ee855b0abc26a82ad0f9e0a043c0851f0a85114e2a2845289ab13643fa87e90f1600bc3b18593049e1fa434586410cda17d2157c4d50ace173c1578cad0fbd0abe26c87ba855b0abc15684130e11173e2b388030fea136620984d8896b0e7407580d70969159e19087d48acb104c1b645638f76150e20187a489b31014264447b86f211ea26ac7bb09aa1e021e8c40507a22cc226ac4d509b210143d287cf0502147a294cc5f0f85147e3bd8d090f8514761c5844a89b3104426444d58822100c264c2af055a1c2201bc5890f5500ce140840d00661ebc01b8bc5059211cc34844ab8c0e186a254c3210fe911ee20d82ab055a11ea248c4370671105e073841688f704f42958bfc88e3041457e80da84a30294143837b0826147c5b382b704a2309c35d446388261a1c34786ef0d460dbc1f5842488b306c4107444f805e154c40784451049113616d811a88970f6c550444983d6086c11f847a83e32ecc19c41bd832609740f881bd163e00c400f4347868e2f1c5ab433b888a0fac19d43e9855a0abc31a43af87d20f9c2dc83ae8303132c1c6832c82e705cc4e8403f895201842b28563020202ec0c181810bf217dc26b8529007e11943324445851e0dec29e8b6088870a1c5b3443d8806114221dc26d157d103e0c88d588013002433043cb80121bf21d2c0090d390d56004873a86a7002426c434d80121b92005c00900150d0e004864486830024543433d8012132218dc0090b9d03a600480e8862700242b3412f801204ba16dc0090a850b36004834c845f002425541a780120d520abc00908b104ce004844c824f002422441258012110a091c00908750486004840e80e700241a9406f80120d0a023c0090681011600480728087002419e401f8012007a012c04302ad005e19882cc8023139467d40098012005c0ba81250df200240128011002e048c0938293047a17fc2384025802e05d40918121004a0904117823701e22a3c2388d31158a1ce430482db0dee2ae41d28aaa804b0024008c01702ea091c10b81f90be2005c0ba8123002204845478a9d08e234c42ff8ac308ca18245dd8313158a2ae416f84631555006e07b80fb1405002600b817502460024008812114ea2a3c2388d31004a006c2f886050bfe2b0c56281fb08ca15dc2cd86ed169a01bc16f831b07962a9a00dc017024604846988471153a2a3c0ba8445087a004400d84d5174e0b7c1918313154e2ae45558b75008e124434a869b008a0b3c5cf8a8107462eac5624017802e1c5c0d3827d024a048409985f1037604140cf81230012004422584cd031a01b416f8a75151e2a7455d802508ba260a216c40304d62afa099c717034e0484092827d0376005c2258099148a1114091844f085a2a7439c82930226045c14b85eb150204cc5628569043e2acc3b983830ed9112e225843d04fa026428e47178e2e005c38f87cb0e451d2634786a30e490bfe56c8c4b15d20bfc5184747850a1d0e209873d86f62d9a39cc27d16411cd62018a9308a11cbe1c18abe8e570a1c393c5930d891c9620282b68e370e2c5124715813a1152389c13b192d1bce59b8a128dbf16e460283d717850306060803f00011aae20285930de62cc2348c2811511085610a8b8c8cf7001c00180f289b709d464e41df852209940f981de88cf102c26d4013882a004a17bc2f7144d0eee20f874c826b119c09a434f84c60eea03dc34f00f50b5e2838b94858716ec16b40fd870a03f201cc2c30071105e1358bf4859b105c1664661883a1cec3174553880a20da2a8c19313d5147e14383e707d60dbc33a86ab04a21a4214cc29904cd11c6091879f153a05e455d420183ce0802085c2850137104c5b34017802e09fc59082970526044c08b810b013611c422584450aa2311c2fd813288e3112c2228551089e17ac099c123153a2a045628471043e1d1a085cd3b002d026e00b827f085901ae0568a30802f01ac085842d0266005c39a87510ce61fca00bc6610eee0a0c04d864b0c9e2c0c346801719161d0a04dc06b0eee0a0c0418553002e1c4c3238c8b0a5a1c9a00bc009002e01ac04d810b1a12147a2a9c7f30eae14b61bd8d3680d701ac225844502461ddc1908297022e1564238872680d704cc296806b18be004400b80ab04da112c22281230aa62dcc2388739163a) (q (ReplayFast.packedGroup 6 0x11442f8819f074608d414b8193024e03c4077811108be04e40b8445f81d609f409180db011e043c1fb8080824f0e8c0cf84510be201ac11a8297056e1aec581841f0236049c00380930567064c13e8471163e06ec08781b707ea0acc2ed8bf685670f3426083c68273064c09c4235856e1b1c32386bd160a1aec58184150dfa1b641448af5056619bc3148489043a09bc309848316aa117c26b85770e8a1722093c117082a0b6c09381930c0616dc2ed85d7046a188a301c39d083e0eec1e684c187be1302093c11704fa064c16d882b073a027420f812707220dec5428267018e29e430184c107be03dc5734603879a18041e244c1968a2f4459641f1879a1c8c1e24127832610542668c8502661c4c09380430ade138c1b8838f065e10a41ef86bb078a1bbc165836c80d707c4035864d048d07c62288c470222045c13e81f1000a000c04980ab0b561eba0f8cd3b081a308c1a685050bae01b42aa894b0942014c02883c90c061292036c41f014e1c5c16d406b88a201b469d839103e21d2c1bd86a50d762c0c69d8415083e046c14182970c4e15542db840d18460d3453285050982198c035871f094101ae049873b00d62942036c1f11a760e44036874b81d603bc397c4a101261cec361406d9a760e44019840d083e046c14b8555069a175c26086630e5e1cec250806d07be0eea39dc0930e7300b43d7472f85120bfc39782d10bfa0b8c53e472f87920ca41e782e31431198e16a81630949128606d801f011e1eba0f8c1170942252c61181f1001e12a65bd80da83e31414206841f0f5e023c0f881b507fe267c1cd824303ed128608b840d083e09f40c985ab02721ebc16d839d095111463e2824d0d4a1aec581824905261934078841506f61bf413e819302720b6c41584510b6e188c293889509422cb2228c39d083e0eec1e683e5061a0c445188a8504ce03d40638a7885670a2420a866304d60acc2284723879e16dc61d46f9988e2e6c206841f0df21c7e00a8717873a2fb237ccc47081a107c61185170a0a16c42be833900f6124600280db0f5d04e613e813883eb064c14b841f081a311c37c899f0afe07d400a839d0b6212441ff47098a52238a37ec52911850e2604783888df309f40c9829116b2311c61185170b611bde1ed89de8ddb1c4c093466b89a619ac1ed8c57127a136c45e46eb86f6234a372c4d30f89198e26989110cc6240a27dcb5515e623e224bc52911c6311445c445184d60a2420a84d308a21e8c49b88d51356125c155883d0b2e163c27d46d989a6114429488d488a30a2422887790d8d1ad60c981ba8d4b10f44b14683880626b2337c8b309b62422335c52911e5026e1c1809a8cc709bc397463995ea17463da87108b9f014c00f422984522d6409381da8b9708bc2e8400f801e000c06d45ab832611c4063899e8af30d241c84571863633a40ca899e8a8712144e24539824e15c2276c6370da9015602a81d8807f00fc4e2442d8bf2198a01fc63f085a317c01f442d89da14e44b7863f06f610b45498542885b105468d857908521b1c3238289191610b22bcc403134510b6441842d10c1150e21e842b07b626ca29cc63f06422732276c03f1a7618fa22dc45b18b90e26049801e83c32dcc5ef866b09d900fe03b89c7007e0e2429c888d04da0782276c5cb025d139e136838b0806023427984ed19260fb41a286a50c8e19bc27344ed84da1af436386690c8e139e19d825519150e2631f853912fa0e2c4c0838912a210aa1c4c38b0d821b8c295845b0ac10cee04684f3035900fe03b863f0676127c29c8543007e0e2434186b48713150c1c489e913621054144843d08062d9c363826b0c8e2454579824112990e2620683890f8a100c4da8b6f12090e261208b4f0c7213941c48403181626d21c4c2b70b56173a01fc543038e25f44b2898118a6100c21486bb0d821afc581864f0cce1b8c1e0864109ce25fc1c48c2317de00fc2728929103a26dc2b044e7880610a435d86ef16061e142f883f106622c8c614848d0caa13b427385790b911ade28b850500850cee03b833b03db12140f6433b8a720cec36c863f0baa23a435b85a5057a1cd446b433b8c7e0c8419d46d991ce14a44f446b796de22b219dc543118a0cec4c046b592fa112c4f34683890a1dea29cc3210c7d14ce099856c89f714e4299868309f51ace2fc86948d5710142148b35184118e61448285129d166e2cd86eb0c711aa613e80991766099c58581c28d3b18f421945c98b921adc31c46838db21a0a34dc0631a3d078658e89cc807f078401f40c183c20302219c1e108651a660f08af685870784161463d83c218f2000c1e100011a0e0f086828d2b078435a466583c21a6231cc1e10d6518de0f086368bf3078431c416d865e0d7a04bc2970a2609dc0c9816d16ba337c04b85f88cc3018c4f746498a26026460946458a5e0294324463f8c7e2712157c405055d18fe4e587cb12dd18d620982b28c570a2c364448d8a6e188c246836a8c2f064c13e829702da337c69785f9824e33dc24e45f7813234322eac52f04a1173e4a78379129916d61bd844a8b5f079c110458793ca1aa45f345678a4e0ad22b1c3db0d5511de66f8476870309cc1c045438716271a294c37b0675147e09981bc8197145c097405581960152278ca93054d03ce31f8b3080ab) (ReplayFast.packedGroup 6 0x43c1fa80ad005a12d420f80d9079e0f9421586bb0d7e19e43208127022e081c1c8830d063e0c741e685b7028204dc0ca819703662d942b641959952099c1e186e503ca24cc4668221089d05062db865d04fa1ebc26981bb04ca0cfc10d80510b122ca450485f5047e113c31c8844824f193415c40d9883e0f141e382cb0b6e020404e805305e602ac0ca8ca88103193404040398032050420f80ad005a12d406c830b021209f401c8117024e12841328197032a0cfc19c805107fe0edc11e82b8824f045c08480d1024e0b246018390859302745598d2901661dd201cc41f015a00b425a80d906160064326803905730f0c0fa4141883e02b401684b501b20c2c00c827d0282045c17f837b018e0e441c782b905920f141cd84a10613099419f8049065612ec262855c8593036413e805305a20cfc66f8cc30266070a15cc38f07220dec26982c917b20c5c18483190a1a0f2468a82b90b6e2824227863908962112063c4d3083e0c2c57386150dee0a2424b80c7195216dc19f805307910c4e30a86f706f2111446f42ff842e311a0a0c41f015a00b425a80d906160064326803901030f0c1b44039883e02b408d8263005a12d413e8c47043206ea00cc0ad005a12d420f801901020f7c01c81410072009e1c7837b004e29e20a0c30b02720504038803a804f0e3c1bd8ad103f20bfc171855b0be218243038ae9004e2bba171c55505c62bb201cc27d0cbe00e217fc38f048a182403882fe810309f400c810f07ea00b40568d1b083e31b41e283c70b6e020404e82cb05e6185c1c8837b15ce29e407b8a8485e7134c10686e506f625b415b83310d4e1592106c441018d020620f827d021e0fd41e385b709a6046c14180c703e90066179841f015a00b425a80d90616346c6958019022e0204029804900a20f242eb820d04ca15740a185ff14120914372844e841b00b400c811704fa1282040c02d096a036400c811704fa12a200cc02d01b202b420f811b04c609f41068081067a0b241418d1b09a634ac00c81f5082a0adc06386bb0b6e2c0c1e4862905aa0b4c027852716fe0e5409984e28033107c08d828307fa00641e282d3009e0e5200cc4d3083e0ff40d783c50b6e0c4c169838f018e1b944b68b530031020604081af066e1352106c263028606ea056c02d096a09f407880ef0226044403580ad08e20f94093820d021e0fdc2288141062a130409c824a89830f0c372837b119a02945324315863e0c5401d43c389a6105415b84970d760f0c58186290a7a23245f788b689530cfc250cce904cd11c605682f387be0e3c103c37b1565078e56d82f705e62b1a056c27d00d61284087802d096a03bc0898111024e081c07881e3015a0da637286f708e22332056c4d3082a0adc24b86bb06f618541e18b0314aa299c573862906d202b41c78adf061e28d2250c02d041b12d407781130419125e375866a88830a241e1420784fa00b403584b501de044c08881270882043c1fb845101e2107c0f1820703e911c60528a6683c712d403583f708a205041fa80f1083e09f40c986170272070c379889703c5081e26982b70d762c0c20a847106f60f0c31385b7040e0e3c5a98ae687870a3c519420784fa043c1fa8207078511c626982b70d8e191c24b42079a560b4423885a7040e1572238c14104fa086c1328d2e88a303bc091833f0101110625a80ef041b036419f8210824f1ebc06c8c47067e08344cf406b811e049a016c02d00d62ecc316897904fa114414b8193088211c2228c3bf0c9a114434786a30e4a2782228c8bf180e13ec45a4395872a17f42284483897e131c021444d87b226621a6c37b15410c2e14b844c80d700b403581f58dca25e2035c6f900d6103413e84aa80d710340168c0307220c2c0fa86f700d60e0c573430b9846141428b840d18060d3426a83bb06160f2416a82d1094217f439d834995ce2a1407c8a30861703bc088872e85b3103413e899f038607dc282839b17d901ae4b689bf0baa236a016c06b176600b415983bf0326045c5d9827d1692064c5d9827d08e10ace3268248818f10542e88626805b00b40358bb30c5a0264205841f04fa0d241ef830b05b2045c1df819304ce031c15942d987be0f3c20f811b05060a5c2bb8657143216dc16c83cc86170ff41ce8b571a060d6c289839285b3003c5db82d9169610d418586d307260bfc1714349805a01ac5d9862d0132107c1a48117077e064c1598441976609f45a443bf801e252c25443499766003c20f864d0236098c65985190a0e13541e383c9073616cc241402d81e2092420f806b0c5a03c40898111176603ac06d8b57006a0d241ef802d077b17dc1c9402d9766036c01680990d850d265d98035005a09242058349077e17342eb82d7008614642ff85fb08f90d2604c840b06920f0c5d88a0f1a060d6c28985190a0e0e4c5de804286932ecc007840b077a0b5c241834905b2110421a85b286932ecc63d85890132102c168834906c215f428c80428693026420a827d04ce064c1a4835d06e213042bb84290d7a2c144bb8b2f11f515de20287088983234c384434986921b0a241c60b0e6e091a228ca3114ca02b452842d798ce0b5a11ac0ef0222048c19f86d082e30b44021406b80d6100c50b84d312060a246038687160604f469d89a6824f024c091406b80d6))))) (q (q (q (ReplayFast.packedGroup 6 0x286a00cc193053100260048cad0031002600c829b00720094016840d083a00240c9849f0e3e009a004c00906f6185401c8025056602741df87af01061942013c02704a6193422f806b000a1ebc01a82d8804f02a401380ac805b14145cd8690804f0a6c13e85aa804b006401c802d096a0a6c206841d04fa009c01283cf0c2a010c1288527199e17742f086b706861a440cb8cff0416138c0e183fd066e024c0358389078a014c1564043941a1f12016c4b5083a00b4049806b061500b613e829b0326337c2e2840d0f5e00b402180cb199d009600c802506f6024c14d808f055a02743964025804a006401c8d3b004e0e4414d87af00f603bc2b8407b8ef604b469d894306f6094c13e840d05361ebc016812d074e01ec54f8ae5043e2a0a012c019007234ec0138391004901ee01980c707c9009669d80d908561afc1e086c10c9e04b41d38033053607e420e819f00f62b3454f824b02ea04dc54881350cb2155c012808300d6041454187ad14ed0096206827d0f5e034401680ff004a2b9203dcd3b01b200cc25a812d0536103420e83e5024e0e2465a82d30652092c23484c300f60ffc1cd855d0d6e304203dc08f00f60ce40cb89c8824f10ac35f83c10f5e031c0688bbf04a5031e13e840d05361ebc0168ccf083a027405983b507fe0e6c063832908d22e8424980430ab9031e02e81408167137c4bd402d8bba178435b8343008633fa013c4b50536103420e827d01322ecc28d82bd141608d401685a904a6065c0138355018d00e600486150dca00e400c8b1b024e092201cc009003200e426987c50c2900e65ef85e10bba2c6c14d80b3032600e2096c29b083a18cc2f2864d047e03c40b7803c824f00645ef8b730a820d540a185f6807300e435440098032002458d824881b30e2c1c189688013049c1bd812d00320a6c0048083011e024c20482ac8013036414d85010a1a002206ccbdf1a2a0362096c0190536107413e839116e62f7c58d8ae70bc20edc12582f117ae04dc61886b51745049e25a8019053610742058099141608d4129830b004e02cc2898d15018e03662f2824a818f0f341e48c6107fa0732059c29b16e62f7c58d85dd0bc231e401c81970d5102b61c487ae80b70fd45b5404384ca327a01ec1eb047900e628c85070085009e5d980d7141609f4013402d8a360af410c81c2803300645d9802d04fa026425a8a0b046a00e4109803c80a3331c559403d883e046c13181ba807300b400c8a0b096a09f408b8039004f014c013833f19bd00e601684b50032282c08b8099176609f425480190c5a00b400c8bb30426006404e841f0132102c01c839b07fe06fc2898579156634a40598a4a8073107c00c802d1416026425a8235007200f4024805100b60b7c08b830b081607e40cf83a3015a05d411f80c7079217ac383847f092a2ccc06c86f70aee0c4a06ccadf152a2954167802116f204b2063c0c70bd612541d540c7879a0ff40e685130a32141c2aa8b7f09861292056c099015a0f241e2824b01b2146415f8d02815b01445d98099081602b41db82d70496179c5bf82170a320afc651831d06b902b66748c7480b72ecc04c840b07ca016c1e2403980322ecc01680990072107c25a8a0b046a046c131827d042606ea01cc02d003234ac25a8117004e00e2040c5a50579009e5058bb30132102c13e805306360cfc19a8cc30386144c28c850700860b441c98026807300b425a80191416045c20f8099046a00e45d9809904fa050c10481b719fe13541e483cd07be0ee201cc02d096a006450581171a56107c04c8235176602041e483c50bae0ff401c820504fa33fc2ae84830b4e339a01ccbb30132102c01c408187be180420f8019013200b425a8a0b046a2ecc20583cd00b70ff401cc3bd004f0d6c365835e80330dec0138039083e02b401684b50032024c18580c70102311c047801f00b604dc10a405b988e1684019805b05aa1adc611405b883e046c2d082630c9a016c1c78aff0a220ba417140c78072009c01684b50032023c049801f083e02b408b8053009201441e483c50736031c62385a901b211642f58495031a092a06cc1eb0bce1572063c41f015a00e401684b50032023c049801f00a60f141cd83c9022e0274013830b010609f41bd80c707220e3c06c84b5011e024c00f805304fa32a42f38197036a0c242ac83170ad903661bd83c30dee313a01cc027005a12d400c808f0126007c20f80ad06160f9416980390c9a046c1318127188e168402d81370c76308a02dc24b00ce016c0b186b715fd00e600c809d079e020c1bd8c4e804f00b425a80190126107c056830b020a00e41ef8bdb004d00e613e802d015a006408684b5011e024c00f803909a6107c18580d900a60f245da819481b309f401680ad0032043408284b5011e024c00f803909a6107c185864d0236098406c8137028618ec0b582d3079206562db820d03e905ae20f830b0c9a05ac08d828304c6134c695801f06f601c402d82d516fe06541068b610b6e149c0d784e2832b01c420f830b02d61b9449988cd12c2113c0318ce481b3086c30285fb048a0f240b582d3009e28241c7837b10522b9a01ccd2b169e145c28286b709aa0b5425583c8803302b401684b5083e006406c803882831d9c21540d9861604e40e54039803200e43d7837b04fa) (ReplayFast.packedGroup 6 0x26c0188241001200b40a0840d0502311c09085a30a8e12e40b3864d01e2090c0a3815d0152011c6ae84ab053205da0a0c02d0072002401882410216134c4d682890e8504fe085806d041a2d44440406d85421a3c35182a7134d00c6018832100da00b401c8009032e04fc136888080db00b40b28038806300c42da8038806300b401c80310012270449d88890e921602018c009007200b404d864d028201b40cb816507b604fc136810b00621dec4434165801205920cbc37b0399059644489c306f6036421d4141801200e458d837b036504fe144837b0429042e136826b10b902ce03081408073258c016c37b005a026c60080388163100c43e887909de307a01cc09b005a00e40b280b30162042c036864c821709b420184e70216250a058c039032e0592036c281081a0a5c058854b03aa075c036817b16b200ac126812f08d204fa0cbc0090806112c278889e816700b401c800902ca0e442918b1b15d6112c20180b3195613cc4fa4165805a0c8401c83910012148c0b2808d15d607040bec4f313150596004887d170621e209fc13f031900e60168039013502ce45184c910d900b61c18165080600b40be80b3032e09b4273810b12b1065e00484031142072c34786a3054d02ce201864d013a02cc04680b90c9e0aea059c64d013a002420981f50ca6090c059417d82ca100c4cd402d82ca100c0be802d011a308c272841305a900b60168009112500b60be81650012100c21e86c70c8e1fac21d802d1a36217a016c02d0806059421d8009036d00b60b2843d0d76107c32680f1013a1bbc20a8403066200b416581f1072e19520bec55b02ca002404d817d032e066c13682828337065c04d800902ca156c0be88a704de0a0a0cbc165080610ec0b2809b0012156c0be843d0d8e191c00482a304de08620bec403038e193404e873508260adc35d86bd0d821bbc582864f0dd200b42458cb7114e1d0451b8d1d09ea13a429f86db0cca162c2c788a50482219a0b2c3830806059461184e5056605f435e82a482fb1a7c0468c5c82cb0acc0b284150d5625da0b2c197131d02ce030880c808f0a0420681210486311c2a381671aba181c0ae838f069100f6059819b067100c6140864d0152029c078841f052e12d40f5816502fa0c6c01e830b091e00c42f3804704350ace00488748507104c1418add05650b56136842916ce1af412a86690a990b4e1cd859c81db151c07642d1992a208a159c95b0d5621c20edc5470565066e0cd81da859f103461182e5042d0b2635588790702216a0b2c281052207ac1338199091e10340b381650686011c0be831b0a12112211cc59304710af600488808383100c0e042b989da12c2013c0a5004d0ace25d8572855709b4137888a85330f644c8407b84fa01ea141c40317c509fe209871a846b0a3411a4263801200fa11ac0e70f3908a614b849c844309fc288861e843f0fec10f401180220aaa10fc27b042e011c1fa86190a1201cc1aa8cca81370dec04d421784f6011c30d420d8806269a105c931184221a20e0c6ab184213e41f68bea826f24b429089328137026c46a809b041a07040048413026e10141378442826f104c143888b04da134c5b3409b841a0704004809b0416100c2098be30d8e191c09b826f0d560a8c42b413791ea215410f8289180e09b44598215048223ca04dc0090382083404d840308262f8c35d86c70dde191c09b821f0d56085a10fc8550b0222f204dc00903820834201841301362f8c137826d0d761b1c3778647026e0866579886e842f3114424409b850e100c04d421587b63062106c32103820024106821511b621341368a0d157d085629489ac841b08342018009064207042098be30d8e191c10a8289180e085c21d8d1b108d085e0e083210012083410a840308262f8c36386470512322c00481c10896214a10ac40308262f8c35e869f10ae023422d420d80120c840e0820b850e100c20984db17c61b1c3238c07040a219c0fa8241039507060e08009041606520e0ccad12c6082c00481c10fca083420986ab10e90836209898d10fa0f6c21286c10c9e328209bc41f0c661934293813684170c8410588c1001221cc339896c8417002419088c310ea08262078978840f09ec2d48618840b09b437d4137813a04da0dbc1f5036e10f4363864708962bcc43641b7889622220d9c1b3036e10ec0e68cab089627e20dbc1b711a607d622588a483cb212c04688c0832b065429481c18382232a0e6c44b1385072e57988708383212c0cb88c08367101420181b2836f112c45141b3889627020cbc4130d550046008883c832b263c466887f187225b20c2c02b096d05f618d87ae829b053401a80310f5d00ae015873882d7143411440ef832603ba0b1c17d151d049e0938a9082bb0b4425f85d70949052e6428193030a057435a8c97071220ac099407b9766026403d4143871e2aca09bc413160d04d652b8a5f02f22962093ca9902f22ab2028c05114c503be0b2826703e6059c28f40d9880626a2065c3f31739031e13280cf067d02c620e8632802b01640c64007802a001c4a582ac80b301645c383c8809301245c840ad94ee28b407a8a8280f706ec0a5806b838211d40dd4053926a099a021c30705f6287a01cc41d188100b6209833106e60db2013c5270dd100965598a630162)) (q (ReplayFast.packedGroup 6 0x70454983d30f4e00c44a38af30d160f0404d82450aa5070601f8cad0f4e14a44f041b7835a06dc6588241116a07041e98ad683831014131884706f610ea0d6c405035906de0db8cad0c1a18fc0dec405006d06de45f826f080a1d0a0d9c3d9070d06b63de8b548097079c1388689009619dc467404b8d0e1a243408b05009506ae616846f0ad9067655d8ba91435066e5488c2d0d2d05f60be80438336010c03e419b85ea0c041818a2282fb0d5c516401b8966006c53480f913fd05062a183d713a103be0a0827b16e605f42a280ee832f1b9c2cc4195975e08f20a6c281081a11e40a6417d88a6087a0bbc289179d05ae0b98c4280b70f2402d83a50c390596318862f1772126463c85ed076e319a0afcc77035505562c48be0826f20ac114407d959e2b8417e8a2e803309f400c40399846142469d840d07f60a0414a8137007201f2077cbdf01de17b200bc017005a00fc01986c70c8e093c4b1413787f6085c21a813682830fec5b98bdf0a8a177c1178073040d04de2a283ca82170f4c3bd401380261a0c0854013826e042c2008017005a00fc009895f1206285c06cc7eb0d1e1a8c019c37b1901004e0168017021604dc01f83d301b200cc1f18a1700260a2438687110dbe1abc35184a7075e2ffc16582eb06e20c944c8413789a6042e085802d006e00fa085c01712c503ce1ed80f281df2dcc2a08c8317be0a6c2bd858318aa099c0ce8ca5021501f61e5854500fa01cc5ac86f109220672058c29304fa03ba018c4110eb9005e0188321002d00e61fd85cb0a12187200bc017007200b431f405585360152013c287180d005e0188403005a0e0c00b803f08220f4c21286bb0d7a1bbc34f8b0506420e0c2018331004e02c40468c2102fa0d12058ccaf0161009e6418b73004e065a085c38504a5005e00b83210061005e018840304c60f4c1c18411084a1aec37780171962042c5b9852704fa00640c9826308220a6c01686e9013a015602a825282170f4c20888c308060e0c09b401784c60f4c0188017070600b408540179906100c13183d30706104421286bb0dde005c0aa814111950556641855b0806098c1e983830822109435f864107821aec356867902be232445b80e7013610c42de822508c20ecc538859102a9057e201826307a60e0c2088137884a1aec377814080db039c31540179906098c00b823f08060f4c1c18411084a1b04327881b0e42230a00bcc830ab6100c13183d30706104421286bf0c821aec37781370f2a263446588ff18fe029429385350a76005c66785b70bea11842c6859500da0ae209bc2630822100c1e98383084a1aec3778c83026e05066578c7e826f23241e888a8816f09dc2d28c7d17f6141437a4047808e00fa018c031005a00e401f40479526320201cc403006f10441e98730806325e4016803f07a6314c2018141016e00dc01c8383087a1aec35e8b030dde2fcc0b2827b007e0f8c1678c23088e10fc26e85e9195200c4578403982d600de05b8141005a00fc6298403006e0e0c21e86bb0d7a1b0458186ef0c9e2fcc01c804702be00b401f8383087a1b043278c950d7a19a41e98291048602341c18813104209c4279833b183a313c0c7870e808f0e0c64a8403008e090c09b88b6808f203c38c8820807310f435d8b030dde1af41c18403007221e201bc0b7028200b401f83d318a6100c023843d0d7a1afc34f8641006e02344758c22806f21ec01b8c46808f0f4c1c1843d0592066c0bb86bb0d7a262c43e8b030cd202342798046816f0504016803f087a1aec5818bf3016e249c21e86c10c9e0e0c43a8c95047e206a0b5c383005a00fc1e9814118a610f435d8b0317e61af4582820b0d82193c43a8b69192a08fc41140b7805a00fc21e86bd0d3e0504629840302d602dc61184e5197221d205bc43d0d762c0c5f986c10c9e1af4582838307a6082c0cd8195048602dc5b482d0816f0e0c21e86bb16061bbc198848d038e10f435d8b0317e61af4582820b0be21afc1e086c10c9e0e0c2ad83d308061ca443e82730252184427484f50b1e10cc31b86d5016e201c34c84af099a056c54d40b780c2351c08080d501a6039431e8087014202da0cac3830329065e1c181e511960704425416b805a00fc0a0819712ea0a04206843d0d7e19041e9816a832f10f435d8b030d7e190435e869f07060f4c62981770b721a4c29381970337216c5b488fe832f100c1e8846110fa129c04688eb0ad905de43d8b69131905ae2dc81d30be90596120815f807224b20a0c02d18a6050421e86bb0dde2c0c35e8383005a00fc201803912e50506016803f087a1aec5818bf3124e09f414986fd01df064c0b580ee827f2d2406d40ef83260a4c13e8b1f011e03bc13381d9015206f2085c3e30d9d026e07385d880db108c35f83c10d82199c0308d470ca607ec0e4817e808f09c46028255035900e6198852b058a2c8a018c9550b7224ba016c09b0062300401c802d008e04fc08582bd04da26b40368b1d0419042e0168039006200240238141027e026c62381211a3616242d184b90216053415086890cee042c49b88811206079c10081ff0256034441687af01da057c5cc818c828300b400480390556011c2698743027f0a24142893e808f00240188039005a0904023813f051226b209fc10b027e26fc3418634808f) (q (ReplayFast.packedGroup 6 0xc428e890e813700c447d405f808e00c6018832100be026c6418b73195a32c45ef8527007e16dc0de819c8137017c3e5803100be00de1908037007e174c19385270136276400b840b05360e2c3bd824f079e0f64343868d132e1bbc32786e3082613c4048856107d613941b7836b013a0b2c129818b17622d1c091409b849e1a3c35181c100f705ec15b403787a61dec0bd803680bf017c656803080bf00fc0188321084208b403d897319062dcc6158bdf0a4e16dc02f407b80620c844b58411084e1b04371842103f2156c00b838b013601ec14d827d176602640c98b4901b600d40e184e50a32141c2b081a719a1026e2ad807b0822005c205838b12d6109c36086e30c9e1aec37781f9176602644bb8273167a230c27280a5013614bc1b7815102d9025638d887480630c8401840918106025404880dd017100c606b827301fe00c44ba840516361d1c4a2403181fe035c202803f00621b1c323824f12e903fe06b866d0ac5035e4ee85b512ed026e297852d01ae1584041832f09ca340c1ff407396b201ca02fc63f0336101449383d30822039c07f828b06f61f740e786bb0d7e028433c86ad078208941d883b3013604041cc805f023d03fe07383d30d9203fc33f419b8822232c49880a505160dec1e980e70335067613583d306f6105c45e8287014a118c14e419b83361b220a3c1470dfe06aa0cdc67d0cfe190c35883ee80af015c5ef404f8996013a06bc41301ad02de28580b6828312140a04043879e010a0b2c5cd05a5058e02388ae819b03340b2415186a20d1a0a5c27d02950526489812b107104b63108ab481970aa465f407b92ee01ec43a40c58256066a04bc8e512f217544ed407b84fe25ca028c1eb12e500b61e989cc804b0274059400b802e00b4122802d03f2011c0058097004a01c4265838d00de2db42cf81ef0fe209e403d821b020a0142012c1f9008e072401f802507c20542012ca0b03f2011c0e48279005a002c04b84cb071a2db40ed81d31866058c1588ab90e7e009203dca0b04f2025c0eb807b0a1615ba02ac3f51811013e1ef8c64801700b4122800b03f2011c5b9802d0f4e09e4505807b005a2f7c0fc80470bfe32b402a804f0b8a073203dc297014e02a40ea80c4809f2f7c1298cdd04760672005c02d048207e402381c9007e00b41e9800b0c122ae2005c02d0f4e09140fc8047039200fc02783d30292282c14b800b1a8a058c0ce81d1041d013e0c9807a801707b40fc80470316072401f8a0b005a09143d383d30196002c0a48163179a013c1a5812c829310442a981e5084d032e01681f9008e072401f81ed141609e4122829704062d040a48c33091e10e421a81b70c160f840f880cb0236072c5a1834083e30c342a781dd17ba04b20f2c6c70c8e104412781e483db07e402381c9007e00b4303815082c72aec0b18a1a83d714ac4bc41d7814e02a40058245029101be1c681db00de02dc29c402d805a0e8c0f641cb9676072c0ee405584ca07ac02a41d3852e15cc2ba81d519be01ba0e6c837106a09fc40441cb83b22c9c592849b069d00b60fc8047007e00b40e4c297096a282c16d818b055906de21c84350bdd05ee20289d88183030453d4081880a238a023c081008e230a0b2c58503ed05461e98ab88103020402388fa825b2a0455583ad1589035e1bd80a506dd02de1c68ca68103072402380b70102035a06ec09d0559035e13c842105362dcc5ef8c790932138423b817b005a1854205816515710206040815101ae073400b40d787a60e8c13c842105360dec05280dd03d6005c2058d4d07fe09e46278083021e035c1d085df17bd03761e980dd002d03fe35187dc8103020431f8615025a00b4131815101bb02044b58413084e1afc1e083a70816282c13c81cb036e0174041810f01a20a6c07f80dd04a608441098ca5162a063421b84ff06c2133c163415182a20f4c040896b103601840e54151810218fc096824a816f09140e48241008e075c05b815103a6205c1bd80a507a602ca0e9c63f04c604b443489430c8a24c20a8c0470392075c05b81f103ea05442088553002e0f4c07384271766074c35f41f58822075c05b81e502a3054410e83a7153907c60e4804703ae02dc656863e83cb201c410871b1045075e0408cad196218fc12281d71262205c1e98061080a072a0ebccad17be16dc65883a7010218fc5b9852719ae154c1e980e706f602940e7c7910fb9072602381c883970dec05287670fb907262948978836f0dec0528c4e81df0dec21540b784f60a6c2d280b70c322dcc0e7847a8103136407740478102011c2da88e08103020402385b504a214a42938b731245020604080470b6a175429489d701de277a0d6c65d171102060238080821702943284081835a16d44ee40478216005c0eb8047010222aa023c1d7036e0e2c08581cb108e011c1368cad163a22d2085c1b70216075c0db81c9055e213a0ebc5d5036d074e1e08b08839306dc0e0c5d511c5042e0858262836f06dc0e081c91962090445885291241072600b8c5f196209040e488b2839b144c69041c1836e07040e6891f116214a41908920839b27640e5c7a7002d07060e080170396317c45941cb802e1e9c47141c1802e07040e586c70c8e2bcc10288f90c5a21620e5c017038200cc01f8cad18be072629489248383) (ReplayFast.packedGroup 6 0x6aa0f1c40718422cc407141e1827a308409741db84e62ddc3098593080e069a0cac2910329073e030824f0d1a193c65d4081839e046a03bc1550032040c135801303c601dc12781e103b61a3404e864f0d360204267857283c7006412641e1989201de293854915f601da09bc29704fa04e409b813283b70dc444a8c4901e6027422a865100c60234040838d0355075e0eb8091051e01f20ebc289050e017a0e9c57f17a9073e12d8d0a80cb073c0f182f700c9073e0f181cf05f20b8451441cf94460bb456441cd851230f20e5c39d01b503360668266839301442dd816c838701ec029868500ed02162c380848383026c2c380dc830f11b4239857482e7061c0264009801205ca00ec009003906f600486cc8377002439941b7801221420d9c00911dd06be004874e835700244dd41a7801226e20d2c0090f51068e00487b68343002445d419d801223da0cdc0091271065e004892a831f00244a9418b8012255a0c1c009132905f600489a482f700244a04171801223720b6c00913a105ae00489d282ab00244c341518012259a0a7c009130904fe004875e827b0024431412f8012241a094c0091215047e00488fc8207002448c41018012246a07fc00910d503ce004889a81df002444240e5801221da071c0091131037e004881481bb002440840d98012202a06bc0091031032e004881e818b002442040b98012210a059c0091065026e004882e812f002441f409580122362048c009118d021600488ec810300244ce407d8012262203dc009137901de00489f280d700244f8405f801223c2029c0091139002e203800a80a300244ea404f801221dc4c389671872231a025c009111d011624085f2808705f4021804500fa0be45694045860a157a01bc00912e100d6004887717a623f2019c00915f100c613e833f071206ea017c00902d500b613580ca804b0a14139804b053d0066004802e802f002449c8c3910d5004e00480768023019c0c6400b84e60a240084009803200b400b8013004a00240058c5f0dd62442016c01700260094004800b1202317c3e58924804b00240058017003200941e98263122624345a8885e804b0d3400cc00b11f60026016801900661fac34786a30e4a002400b8013006200d401f80190aa200b401984150fd61a1c5818c150b6e09ac34786a301de0f3c1dd83db03661a34327883d0a4e009414b800b1122265c4ee82b706f60e34048805f0aa6326c00f8069009d00d600c802d01b200ce3e58036805b005c0098c5f00110096053818a8013006400487eb0d0e1a3c58186a3004a04f403d40258012105400c87eb004a09ac41e868716063054244868d0c9e1a2433b800b002e004c018860d005a17c414b8045006a1efc4a181e70b820dec2988091006500d65b7801880671ebc068820103fa119431b8196805b01141244025801200643f5868f0d4600cc01f400980320094004802d002e276c44982af13c100b60128019083e00c414b802d001209ac00b80130816002c140804506f6093c34386890d1a1a3c33b864f0d4610ac1e78893089a252414281e701221ebc0688681040207f40c781a10b12052402980bd0d2213441ff822700ba15e4196402d8032005c37b85b50069009600c8017005a009201ac0170ef627da012c0170ef6276a00cc06b002e004c0188051006a15440128273003210140058017002625d45a9838d09961c941bd86bd160a184c2728081048615bc2b38926810321d4607881a804b00c400b8013006a1544028806b04e6101420a84270d7a2c1430885970d7e0f04360864f025200643068017002600c43be897510ea13ac14b837b012a18fc20f8025124e0a3415a86570a6e10cc040895d00c629c408180df01c603543d680850c7902062ad82df010100961bd82430c9a009440d409584e60dec09484eb003225d43be8405082a109c35e8b050c221afc1e086c10cce12f44938243103601846a385d9025602cc06a80d301ca060c0bf80a1090e1a7201ac05100d6105401a83d304c602544b9403580d610540288273025213940058017002600c44b9871b10ea098c13e819301322ecc0e184bd124e00d4148813e81030b0c1c683df09962b82028c977002e004c62f805100d602041318097131624c44b5838b0a560ad204bc06b124e25cc43a828d03ce09c41f88c0b0e16139412c86690cee1a440d281a302a90206028806b097a249a028c00b002e004c0188051007e25dc022c64d015203c42058281008a176c2558c6d176a0eec0d7839b08d61ebc5ab8d0306b6145428181710725011614082910816311c6118b9b18a2145402285b103e62fc45ac405192ee25cc00b83d306f6308c2728051183901ae00b897880bf05d406240478a2208840c98895029d00c604b805f00d6011c3f5868f0d4600c404082b680d700c4461405f80d6017c04bc031002e239202fc031008e230c5b788de806314a4023805f04e6101400b803112f1017e02f803700d7005c62f801280bf005c04b4037802e2782018c413050e1cf200cc405082a03ca00bc031002e320c02340178016026c01880d7002e1f2c48f4017813600c400b80b900320abc42f4019806e026a00bc05f04fa006400b809903262f7c5b9858300d604ba06bc05f002e078404d803101ae16d448e40d780be005c0f080b98136)))) (q (q (ReplayFast.packedGroup 6 0x340038c83049e1a341b881c70032193c33386a101ee018405d80bd013a01d4123821d0c9a00fc025816b011a02240d2812f00f604ac05189cf186a05fc34485c302b200b4216401180be1c8405c4007871a0064000800d06e2004404d8095000e01840528cf88023000400c838d001a004403080df01ba09ac143829d0d0e1bbc33c89e501720c845ef80c50b6e101c3938097196232b406b806d007d0046000838d001a0dc400b8715002227f200bc001071a00341b88bc908aa004605080a3014a06bc00c8163048e0934326806b196200fc0d981d700be101c6038457186a1c74344858f0b2e03ac2e184e9005a1a5404585f8801b0dc406581510032047c030800d000a024405d864b0dde19e44f2807d17be16dc2d7819719620932006c019048e0934058806b01ca00d45c98154800f04bc01380948003004400c824906e20e3400080110032133c00b8007001a071c0ba855b043a056c03b824f003a1a24077813d160a078a00ec24f15762a746558689090e054c0978b050aae076c36a84f701cd0036006801d012a32ac0d9401d840a1a3432780290d122c140198cab03c200742c981a6805332840d5401d840a1a2458286870ce20644143861107d60f9c0528c3f0cea32bc0e1400d81de038c09e80f3036e101c395400780320dc43068c470006162401c80070c1a0034001401786e203940a8814f023e023419882390006055400b800d82b6308c00685ac802f0544072804f012200e41044011803200dc020800100d621941c680170386273c344869f160a078400e8243002100761c68001139e1a1c581828900d6133c0bb863f07be00742c4860b0b6e073431283e70a4e183c38e401d8d8a009420380ee802f320c6588cad17be005c01f85b715e6105c3448b0503c100460cd8ceb01fd00360a6818d173200f2003c007001a075c01f801d00f2029c03e805f011a042a003c293029a103432680f1083e001c0d6865d1922007c3d781cb00fd000600c827d099e00040c98297029600a40ec40018002041400880670486019c2f88371071a00c41c68001021a0414047827d033e133c0ba855b157629d407080d50dae196c35c8a8f037206c40c4856d1a4a0b740898115019a0ffa033cd3b005d0046000809304fa133c2108bdf002230ac0768b728023092411b80110461011603380908063031c0b140018062133c13e800f06c6000466980290155000601881091806133c0178363001e156c18c830f00d202ac12180008063133c0188319063e027c0ba855b157629d455c8ac1008a2a9a034c069013f15a40c481be80d30a5c642819304fa04dc58f406781ea0542020c243000500c6018809d19a500c61ee8a62805304e40c9829705b63214415853302661bb2000c06700d2067c0ba81730312092454780310be2047405f80f91536297c5548aa5008204c401486590002155c04f8be481f3038436b86d50cb6155c0988a5b15462a5c0528be481ef036404d8ceb018903d62c3807c818f04bc1ac810080230a4c0da81b1018e058400840c7970a088c06340ed8ad615a45ef8545074e0b34656813b172e063418c847c81d71c0c12740e985be12b2073c2df0961038616f842e81a70dfc0c140d186ee060a061c3d50305011e5868046810b128c042406380c6060a00bc017034102b605680c301ee03ec50240c394ee29ac07c8a008087010c1968182810b2cec5e081d880e72e4c0a8403d81a21424140860d00060a4c0358019007a030c0ef808504ce16b40cc86c3005603a201ec2810c1a000c1498111007a07440b3807281a30a04306800301a2193407883a90079034600c814d190601ac01f83e3014e050409640a7827a038c029822b01c900f606180a701521834001829300d600642068c5f029a1ebc01e811907fe032400f802b188e15f42d88469031a0932061c60d00060a4c035801902360fcc1408085032a0d4c0ee408582b6093203fc3ff00fe046a032c32900ca060a03cc4190b720f5c617406b8c1a000c61185110096308c12084e50a1e00dc1fc817d00d60a24028406b811a04a40af82430165016e08886c280b332b4124402d81c207a4069839901850056137827501c9000e0b58013000634ec01b801500260c840de8c070d1a193c02c817b005a012c6aa817c805b06f4603868d0c9e1a1c33c82811a96162401680d10f5e020c05a80f503922c6202cc17b188e162461184e518be04840de8c070d1a193c34486770cd21a1c33c820101a21ebc025817d00a2020c0af8661046a30940598183007e31a40b84015803204a2001c16b002634ec001816a801b069c042806a800b029404840038642004c001809d0032001401f800d032e067407f818b037a301c6468689031e19a40908c5f184603b40cd84e50bc60682006c03f01ce00342e38050801b092462f8c47001a17ec53f400d8cf603f45c587ae8007000c002c019048d000e140840d002602740f2841f00320534002811b04c20034001802b049212ac2668014801b00640098059001a10346118c5f09fa095c19c87af03960ffa02cc281081a004c124812118be059421a843f0bae1c7c06d84ab00b601641e4801b02ba0612002c013022603ac00281230502311c06d857f00f21eba002c281000a09240908c47087e074a0f2c0ed0032048412441cf839e) (q (ReplayFast.packedGroup 5 0x2bc52f82470c9a00fc2f886c30816003c3d7810f04ba096c00b855b0a160b340ab801d14c202cc2e18135004601341608a5a803709340028015000e0514008801b08ce0ccc1fe840b0582003c01d8bc90222043c12f825b04ba007c0138323002602dc2b9816f005a091a013c0390649007e188808518da091a00dc111000a102c007810f04ba00440038d4500360d6c1fe80cf049a007c19a85ce803f00e4032401b800a3514088840b000e0054007810f04d20514547824d006a007c00d81c5004e004a00fc015000a001c00787af0816043c12e825b0022005c08c822705b60e7c0378012802f2f2c1ae82c100aa304c00b801f00521b0c5e6811a80530514547803506ba0afc0548013049a0b34014401782d2016c067400f80260014008802b001e0d8c59582c101b6041c00380310d86045c0558b4903aa005c265824c80630b0406d80c91656089c08c86c2805b049411e402b80262cac0028007002a0514008824d099606041ef8065167628240594015800e001404c801506ba144c0094015800a001c0088bb301320df41608b8b16ae004c2a885130c92252c0404011800e018c03880d11429001e01b800700e2018c1b88455013a091c326803f01860f8451a40078002004a002c01902fa091c002864d013a004402e8bc91a8a00ac003801301620054018824f0d121a34582864f016a0bbc05d4011849a004401e8039005900f600083908073132c009402d800a091c00883df0bb60eec078804316ae0dd4056401181a6050a002c24d007e091c002811f025e004c09f85f100d632c40818101080e09bc1448c350b7e170c1f484570e3a135c27a859a800b05f401c803f048e004c035801106ea0012008c26b04e60552002ccb100d6018401e824f08aa03ac3448087011a022c582802d002202c407981bb00a6101c0028d1d09d230d42e18433014618f2008c06b1962093c346864f0d1200b403080eb0116021c22a8011008a101c00284e9008101162c381b28083093c3448b051a3a13d42c78c350b861b7405181af0d6500f60aa800509f203940588044800b018420386130e021c143278647192a02ec12780e50162001201cc03f0026032c01c80c5064201ac05c8c8d012d00e604d80df0196091c20380391962025c12786e1166100e604d80cb048e02e465580d901620702018c0e5006a01ca014c01d005202cc095804a8053058c36e8102804f075c0a38a8f003a106c547804b053e1a1c58186290a7a058c09580dc803b052402940178ade004a006c001071d001e0aa81cf018900060008019000e00340588246801b000400c800d00d60932006c38d0002) (ReplayFast.packedGroup 3 0x320c0e2800100c6030c0078a34800300040c38324801f01245d6867b04a5001e00c8058800b006400280110026001c12680b70599001e0028015000e051454780350066003c041801d051202cc14e80610d1a193c05a80bd003a00d4019836715f5003e0098007003e290c00d8a5d00ea001400a8145151e00441268039155a1174010800f14de091c326803f0be2047420587af021e097412d80170ab6142c1668157003a2ac405985c3024e03a411980c10da9007e00d8005000e00540a28a8f048e193412680110072004c00f8a47147202cc0bc8a3f16760d94520401f803600440028007002a0514547824d0072))) (q (ReplayFast.packedGroup 2 0x9cc0d18051000a05d420d8afb03520734244853102da1704266800b0aa2012c01285970c6e1b541738aba80170004028841b02fa0034005400982f62dc40b8868716062f9c028400780a208ac0b6400180022c6c210800118560064190852500120f8c0a08ab6800300640038249007e2f7c16685ff00ae) (q (ReplayFast.packedGroup 1 0xfc343868d0c9a2c0c327809d17ce2bec62f840d050205c4293817d008e35540254005800600643068005048600ba001c17b0002156c00180370012) (ReplayFast.packedGroup 0 0x2600640948037000a09ac001800100a205ac03580070fd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19537 : (runProg 6 (evenMask 217) (s19537,get4 s19537 0) p19537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h39 h42 h64 h72 h76 h78 h79 h80 h88 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u92 := (R (R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88) u128 128)
  have good : Claims4 f s19537 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4730,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1330 u28 28),Z6756,(R Z1330 u28 28),(R Z1330 u28 28)⟩,Z2329,(R u92 Z3088 92)⟩,⟨⟨(R Z244 u77 77),(R (R Z5474 u42 42) u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u49 Z2576 49),Z3589⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5607 u96 96),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,Z1835,Z2764,Z3877⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z5742 u96 96),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,Z2044,(R u113 Z2933 113),(R (R (R Z4527 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5369 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1382 u28 28),Z6841,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 (R u79 Z2424 79) 109),Z3211⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z5505,(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z7612,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u113 Z2616 113),Z3675⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5649,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1863,Z2783,(R Z4296 u112 112)⟩,⟨⟨Z1101,Z5785,Z1101,Z1101⟩,(R Z2133 u106 106),Z2979,Z4588⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5410 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1443 92),(R (R Z6973 u24 24) u88 88),(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u113 Z2512 113),Z3333⟩,⟨⟨(R u1 Z408 1),(R Z5533 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1751,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z1751,Z1751⟩,Z2663,Z3761⟩,⟨⟨Z926,(R (R (R Z5688 u42 42) u106 106) u112 112),Z926,Z926⟩,Z1940,Z2815,Z4365⟩,⟨⟨(R Z1145 u88 88),Z5814,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2235,Z3012,(R (R Z4658 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z5437,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u93 Z1489 93),(R (R Z7116 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2529 49),Z3500⟩,⟨⟨(R u12 Z516 12),(R (R Z5569 u42 42) u106 106),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1819,Z7797,Z1819,Z1819⟩,(R u113 Z2720 113),Z3827⟩,⟨⟨Z970,(R Z5716 u96 96),Z970,Z970⟩,Z1975,(R (R Z2864 u24 24) u64 64),(R Z4450 u112 112)⟩,⟨⟨(R Z1199 u88 88),(R (R Z5852 u42 42) u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3042,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5320 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1341,(R (R Z6805 u64 64) u128 128),Z1341,Z1341⟩,(R u109 Z2363 109),(R u92 Z3098 92)⟩,⟨⟨(R u8 Z259 8),Z5478,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u29 Z1557 29),(R (R Z7505 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2586 49),Z3615⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z5623,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,Z1845,Z2771,Z3881⟩,⟨⟨(R u92 Z1029 92),(R (R Z5746 u96 96) u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u8 Z2049 8),Z2946,(R (R Z4534 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5375 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1388 92),Z6850,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R (R Z2459 u16 16) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u79 Z343 79),(R Z5510 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7654 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2646,Z3684⟩,⟨⟨Z883,(R Z5657 u96 96),Z883,Z883⟩,Z1867,Z2792,(R Z4325 u96 96)⟩,⟨⟨(R Z1116 u24 24),(R (R Z5799 u42 42) u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2203,Z2990,(R Z4601 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5419,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u96 96),(R (R Z6979 u24 24) u88 88),(R (R u92 (R Z1462 u76 76) 92) u96 96),(R (R u92 (R Z1462 u76 76) 92) u96 96)⟩,(R u113 Z2516 113),Z3341⟩,⟨⟨(R u65 Z441 65),(R Z5539 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1763 u106 106),Z7735,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2669,Z3765⟩,⟨⟨Z932,(R (R Z5692 u42 42) u106 106),Z932,Z932⟩,Z1953,Z2822,(R Z4378 u96 96)⟩,⟨⟨Z1167,(R (R Z5840 u42 42) u106 106),Z1167,Z1167⟩,Z2239,Z3023,(R (R Z4663 u42 42) u106 106)⟩⟩,⟨⟨⟨Z183,(R Z5443 u96 96),Z183,Z183⟩,⟨Z1500,(R (R Z7176 u24 24) u88 88),Z1500,Z1500⟩,(R u113 Z2549 113),Z3528⟩,⟨⟨(R u79 Z550 79),Z5576,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1823,(R (R Z7807 u64 64) u128 128),Z1823,Z1823⟩,Z2742,Z3843⟩,⟨⟨Z981,(R Z5721 u96 96),Z981,Z981⟩,(R u39 Z1996 39),Z2869,Z4466⟩,⟨⟨(R u29 Z1260 29),Z5859,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u45 Z2298 45),Z3046,(R Z4699 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5335 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1345 92),(R (R Z6819 u24 24) u88 88),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u45 Z2383 45),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u78 Z282 78),(R (R Z5492 u42 42) u106 106),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1590 93),(R (R Z7545 u64 64) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2591 49),Z3619⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z5636 u42 42) u106 106),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1853,Z2775,Z3885⟩,⟨⟨(R u29 Z1044 29),(R (R Z5754 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),Z2957,(R Z4540 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5397 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1393 92),(R (R Z6862 u64 64) u128 128),(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u49 Z2496 49),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u8 Z360 8),Z5517,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7665 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2651,Z3722⟩,⟨⟨Z906,(R Z5661 u96 96),Z906,Z906⟩,(R u45 (R u39 Z1873 39) 45),(R u39 Z2801 39),Z4346⟩,⟨⟨Z1127,Z5803,Z1127,Z1127⟩,Z2212,(R Z2996 u106 106),Z4620⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5426 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1470 29),(R (R Z7015 u64 64) u128 128),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2520 113),Z3397⟩,⟨⟨Z459,Z5547,Z459,Z459⟩,⟨Z1799,(R (R Z7747 u64 64) u128 128),Z1799,Z1799⟩,Z2674,Z3773⟩,⟨⟨Z941,(R Z5698 u112 112),Z941,Z941⟩,Z1961,Z2835,(R Z4402 u112 112)⟩,⟨⟨Z1186,(R (R (R Z5844 u42 42) u106 106) u112 112),Z1186,Z1186⟩,Z2248,Z3030,(R (R Z4668 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z5453,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u29 Z1505 29),(R (R Z7231 u24 24) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2553 113),Z3536⟩,⟨⟨(R u79 Z557 79),(R Z5580 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1827,(R (R Z7832 u64 64) u128 128),Z1827,Z1827⟩,Z2749,Z3855⟩,⟨⟨Z986,(R (R (R (R Z5733 u42 42) u96 96) u106 106) u112 112),Z986,Z986⟩,Z2030,(R (R Z2890 u88 88) u128 128),Z4491⟩,⟨⟨(R u93 Z1292 93),(R Z5867 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3052,(R Z4704 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5358 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1353,(R (R Z6823 u24 24) u88 88),Z1353,Z1353⟩,(R u45 Z2394 45),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u78 Z293 78),(R Z5500 u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1594 93),(R (R Z7570 u24 24) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2612 113),Z3639⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z5645 u112 112),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,Z1857,Z2779,(R Z4272 u96 96)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5773 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2096 45),(R Z2967 u42 42),(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5402 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1402,(R (R Z6889 u24 24) u88 88),Z1402,Z1402⟩,(R u113 Z2508 113),Z3325⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z5525 u42 42) u106 106),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R Z1733 u42 42),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2659,Z3756⟩,⟨⟨Z921,(R Z5675 u112 112),Z921,Z921⟩,(R Z1920 u103 103),Z2805,Z4354⟩,⟨⟨Z1140,(R Z5808 u112 112),Z1140,Z1140⟩,Z2220,Z3005,(R (R (R Z4654 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5431,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7095 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2524 49),Z3488⟩,⟨⟨(R u78 Z502 78),(R Z5554 u112 112),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1814 u103 103),(R (R Z7758 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2708 113),Z3813⟩,⟨⟨Z962,Z5704,Z962,Z962⟩,Z1971,(R Z2839 u103 103),(R Z4426 u96 96)⟩,⟨⟨(R Z1195 u88 88),(R (R Z5848 u42 42) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u12 Z2260 12),Z3034,Z4680⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5460 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z7271 u64 64) u128 128),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2557 113),Z3572⟩,⟨⟨(R u12 Z574 12),Z5596,(R u12 Z574 12),(R u12 Z574 12)⟩,Z1831,Z2754,Z3868⟩,⟨⟨Z993,(R (R (R Z5737 u42 42) u96 96) u106 106),Z993,Z993⟩,(R u39 Z2038 39),(R u49 Z2907 49),Z4512⟩,⟨⟨Z1307,Z5872,Z1307,Z1307⟩,(R u109 Z2318 109),(R (R Z3078 u28 28) u64 64),Z4718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4731,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1335 92),(R (R Z6767 u24 24) u88 88),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u45 Z2331 45),Z3092⟩,⟨⟨Z247,Z5475,Z247,Z247⟩,⟨Z1553,Z7370,Z1553,Z1553⟩,(R u49 Z2577 49),Z3591⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z5618 u42 42) u106 106),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,Z1836,Z2768,Z3878⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z5743 u96 96) u112 112),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,(R u8 Z2045 8),(R u113 Z2934 113),(R (R (R Z4528 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5371 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1383 u28 28),Z6842,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R Z2456 u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z5506,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7643 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2617 113),Z3677⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5651,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1864,Z2784,Z4306⟩,⟨⟨Z1102,(R (R Z5796 u42 42) u106 106),Z1102,Z1102⟩,Z2189,Z2983,(R (R Z4593 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5411 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u92 Z1448 92),(R (R Z6974 u24 24) u88 88),(R u92 Z1448 92),(R u92 Z1448 92)⟩,(R u113 Z2513 113),Z3335⟩,⟨⟨(R Z429 u13 13),(R (R (R Z5535 u42 42) u96 96) u106 106),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1759 u106 106),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2664,Z3762⟩,⟨⟨Z927,(R (R Z5689 u42 42) u106 106),Z927,Z927⟩,Z1943,Z2817,Z4366⟩,⟨⟨Z1146,Z5815,Z1146,Z1146⟩,Z2236,Z3016,(R (R Z4659 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z5438 u112 112),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1490 93),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2530 49),Z3505⟩,⟨⟨(R u12 Z520 12),(R (R Z5570 u42 42) u106 106),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1820,Z7798,Z1820,Z1820⟩,(R Z2731 u125 125),Z3829⟩,⟨⟨Z972,(R (R (R Z5718 u42 42) u96 96) u106 106),Z972,Z972⟩,Z1976,(R (R Z2865 u24 24) u64 64),(R Z4451 u112 112)⟩,⟨⟨Z1200,(R Z5853 u112 112),Z1200,Z1200⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3043,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5322 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1342,(R (R Z6806 u24 24) u88 88),Z1342,Z1342⟩,(R u109 (R u78 Z2364 78) 109),(R Z3099 u128 128)⟩,⟨⟨(R u8 Z260 8),Z5479,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u29 Z1564 29),(R (R Z7507 u24 24) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2587 49),Z3616⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R (R Z5633 u42 42) u106 106) u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,Z1846,Z2772,Z3882⟩,⟨⟨(R u92 Z1035 92),(R Z5748 u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R u8 Z2050 8),Z2947,(R (R Z4535 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5377 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1390 92),(R (R Z6855 u64 64) u128 128),(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R (R Z2460 u16 16) u64 64),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5514 u42 42) u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2648,Z3688⟩,⟨⟨Z894,(R (R Z5658 u96 96) u112 112),Z894,Z894⟩,Z1868,(R u39 Z2795 39),(R Z4326 u96 96)⟩,⟨⟨(R Z1118 u24 24),(R (R Z5800 u42 42) u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2204,(R Z2993 u106 106),(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5420 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u96 96),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R (R u92 (R Z1464 u76 76) 92) u96 96),(R (R u92 (R Z1464 u76 76) 92) u96 96)⟩,(R u113 Z2517 113),Z3392⟩,⟨⟨(R u65 Z446 65),(R Z5540 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1765,(R (R Z7740 u64 64) u128 128),Z1765,Z1765⟩,Z2671,Z3767⟩,⟨⟨Z933,(R Z5693 u112 112),Z933,Z933⟩,Z1954,Z2828,(R (R Z4394 u42 42) u106 106)⟩,⟨⟨(R Z1169 u24 24),(R (R Z5841 u42 42) u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2240,Z3026,(R (R Z4664 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z5449 u112 112),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1501 29),Z7180,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2550 113),Z3531⟩,⟨⟨(R u79 Z551 79),(R Z5577 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1824,(R (R Z7811 u64 64) u128 128),Z1824,Z1824⟩,Z2743,Z3847⟩,⟨⟨Z983,(R Z5723 u96 96),Z983,Z983⟩,(R u39 Z1998 39),Z2872,(R Z4472 u96 96)⟩,⟨⟨(R u93 Z1281 93),(R Z5863 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2299 45),Z3047,(R Z4701 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5341 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1347 92),(R (R Z6820 u24 24) u88 88),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u45 (R u39 Z2384 39) 45),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u78 Z290 78),(R (R Z5493 u42 42) u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z7546,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u113 Z2602 113),Z3620⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z5637 u42 42) u106 106),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,Z1854,Z2776,Z3886⟩,⟨⟨(R u93 Z1070 93),Z5757,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),Z2959,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5398 u42 42) u106 106) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1394 92),Z6863,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u49 Z2505 49),(R Z3263 u125 125)⟩,⟨⟨(R u8 Z366 8),Z5519,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2652,Z3733⟩,⟨⟨Z907,(R Z5662 u96 96),Z907,Z907⟩,(R u109 Z1905 109),Z2802,(R Z4349 u112 112)⟩,⟨⟨Z1128,Z5804,Z1128,Z1128⟩,Z2214,(R Z2997 u106 106),(R (R Z4651 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5428,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1473 29),Z7017,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2521 113),Z3399⟩,⟨⟨(R u12 Z462 12),Z5550,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1800,Z7748,Z1800,Z1800⟩,Z2676,Z3774⟩,⟨⟨Z958,(R Z5699 u112 112),Z958,Z958⟩,Z1966,(R Z2836 u103 103),Z4406⟩,⟨⟨Z1187,(R (R (R Z5845 u42 42) u106 106) u112 112),Z1187,Z1187⟩,(R u12 Z2249 12),Z3031,(R (R Z4670 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z5455 u96 96),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z7233 u24 24) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2554 113),Z3540⟩,⟨⟨(R Z562 u76 76),Z5584,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1828,Z2750,Z3860⟩,⟨⟨Z988,(R (R (R Z5734 u42 42) u96 96) u106 106),Z988,Z988⟩,(R u39 Z2032 39),(R (R Z2891 u88 88) u128 128),(R Z4494 u112 112)⟩,⟨⟨(R u93 Z1293 93),(R Z5868 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2313 109),Z3054,(R Z4706 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5366 u42 42) u96 96) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1358,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z1358,Z1358⟩,(R u45 (R u39 Z2396 39) 45),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R Z296 u72 72),(R Z5501 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z7572 u24 24) u88 88),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u113 Z2613 113),Z3642⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z5646 u112 112),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,Z1860,Z2780,Z4278⟩,⟨⟨(R u93 Z1083 93),(R Z5780 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2121 109),(R Z2970 u42 42),(R (R Z4563 u42 42) u106 106)⟩⟩,⟨⟨⟨Z87,(R Z5403 u112 112),Z87,Z87⟩,⟨Z1406,(R (R Z6905 u24 24) u88 88),Z1406,Z1406⟩,(R u113 Z2509 113),Z3326⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z5527 u112 112),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1735,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z1735,Z1735⟩,Z2660,Z3758⟩,⟨⟨Z922,Z5677,Z922,Z922⟩,Z1924,(R u39 Z2806 39),Z4356⟩,⟨⟨(R Z1142 u88 88),(R Z5809 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2225,Z3006,(R (R (R Z4655 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨Z139,(R Z5432 u96 96),Z139,Z139⟩,⟨(R u93 Z1484 93),(R (R Z7108 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2525 49),Z3489⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5558,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1815,Z7770,Z1815,Z1815⟩,(R u113 Z2713 113),Z3820⟩,⟨⟨Z967,Z5707,Z967,Z967⟩,Z1972,Z2840,(R (R Z4442 u42 42) u106 106)⟩,⟨⟨(R Z1196 u88 88),(R (R Z5849 u42 42) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u12 Z2261 12),Z3035,Z4682⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5461 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1533 93),(R (R Z7335 u24 24) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2558 113),Z3575⟩,⟨⟨(R u12 Z580 12),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,Z1832,Z2757,Z3874⟩,⟨⟨Z999,(R (R Z5738 u96 96) u112 112),Z999,Z999⟩,(R u39 (R u8 Z2039 8) 39),(R u113 Z2921 113),(R Z4516 u96 96)⟩,⟨⟨Z1327,(R (R Z6719 u24 24) u88 88),Z1327,Z1327⟩,(R u109 Z2319 109),(R u92 Z3082 92),Z4720⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1336 92),Z6771,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u45 Z2332 45),(R u92 Z3093 92)⟩,⟨⟨(R u8 Z250 8),(R Z5476 u112 112),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u29 Z1554 29),(R (R Z7376 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2578 49),Z3613⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5619,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z1837,Z2769,Z3879⟩,⟨⟨(R u92 Z1017 92),(R (R Z5744 u96 96) u112 112),(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u8 Z2046 8),(R u113 Z2939 113),(R Z4529 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5372 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1384 u28 28),(R (R Z6847 u64 64) u128 128),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R Z2457 u16 16),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z5507,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z7646 u24 24) u88 88),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,Z2626,Z3679⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1865,Z2786,Z4310⟩,⟨⟨Z1105,(R (R (R Z5797 u42 42) u106 106) u112 112),Z1105,Z1105⟩,Z2197,Z2985,(R (R Z4595 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5416,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u92 Z1454 92),(R (R Z6975 u24 24) u88 88),(R u92 Z1454 92),(R u92 Z1454 92)⟩,(R u113 Z2514 113),Z3337⟩,⟨⟨(R u65 Z434 65),(R Z5536 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1760 u106 106),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2666,Z3763⟩,⟨⟨Z930,(R (R Z5690 u42 42) u106 106),Z930,Z930⟩,Z1948,Z2818,Z4369⟩,⟨⟨(R Z1147 u88 88),(R (R (R Z5838 u42 42) u106 106) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2237,Z3017,(R (R Z4660 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5441,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1493 93),(R (R Z7151 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2531 49),Z3506⟩,⟨⟨(R u12 Z521 12),(R (R Z5571 u42 42) u106 106),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1821,Z7801,Z1821,Z1821⟩,Z2734,Z3830⟩,⟨⟨Z979,(R Z5719 u96 96),Z979,Z979⟩,(R u39 Z1984 39),(R (R Z2866 u24 24) u64 64),Z4462⟩,⟨⟨Z1254,(R Z5855 u112 112),Z1254,Z1254⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3044,(R Z4696 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5326,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1343,Z6811,Z1343,Z1343⟩,(R u109 (R u78 Z2365 78) 109),Z3158⟩,⟨⟨(R u8 Z263 8),(R (R Z5488 u42 42) u106 106),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u29 Z1566 29),(R (R Z7509 u24 24) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2589 49),Z3617⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z5634 u42 42) u106 106),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,Z1849,Z2773,Z3883⟩,⟨⟨(R Z1038 u88 88),(R Z5750 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2068,Z2950,(R (R Z4536 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5383 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1391 92),Z6856,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R (R Z2461 u16 16) u64 64),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u8 Z354 8),Z5515,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7661 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2649,Z3716⟩,⟨⟨Z904,(R Z5659 u96 96),Z904,Z904⟩,Z1870,Z2796,Z4336⟩,⟨⟨(R Z1119 u24 24),(R (R Z5801 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2209,Z2994,Z4608⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5422,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u96 96),Z6994,(R (R u92 (R Z1465 u76 76) 92) u96 96),(R (R u92 (R Z1465 u76 76) 92) u96 96)⟩,(R u113 Z2518 113),Z3393⟩,⟨⟨(R u65 Z452 65),(R Z5541 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u39 Z1770 39),Z7741,(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2672,Z3769⟩,⟨⟨Z934,Z5694,Z934,Z934⟩,Z1956,Z2831,(R (R Z4396 u42 42) u106 106)⟩,⟨⟨(R Z1170 u24 24),(R (R Z5842 u42 42) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2241,Z3028,(R (R Z4666 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5451,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z7203 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2551 113),Z3533⟩,⟨⟨(R u79 Z555 79),(R Z5578 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1825,(R (R Z7814 u64 64) u128 128),Z1825,Z1825⟩,Z2746,Z3848⟩,⟨⟨Z984,(R Z5724 u96 96),Z984,Z984⟩,(R u39 Z1999 39),(R (R Z2888 u88 88) u128 128),Z4478⟩,⟨⟨(R u93 Z1286 93),(R Z5864 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2303 45),Z3049,(R Z4702 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5347 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1348 92),(R (R Z6821 u24 24) u88 88),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u45 Z2385 45),(R Z3183 u61 61)⟩,⟨⟨(R u78 Z291 78),(R Z5494 u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1592 93),(R (R Z7551 u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2603 113),Z3632⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z5639,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,Z1855,Z2777,Z4254⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5769 u42 42) u106 106) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R Z2082 u72 72) u112 112),Z2961,(R Z4545 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5399 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1395 92),(R (R Z6868 u64 64) u128 128),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u113 Z2506 113),Z3317⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z5520,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7668 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2653,Z3735⟩,⟨⟨Z908,(R Z5667 u112 112),Z908,Z908⟩,(R u109 Z1906 109),(R u39 Z2803 39),(R Z4350 u112 112)⟩,⟨⟨Z1131,Z5806,Z1131,Z1131⟩,Z2217,(R Z2998 u106 106),(R (R Z4652 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5429,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1474 29),(R (R Z7021 u64 64) u128 128),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2522,Z3403⟩,⟨⟨(R u12 Z473 12),(R (R Z5552 u42 42) u106 106),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1811,Z7749,Z1811,Z1811⟩,Z2678,Z3793⟩,⟨⟨Z959,(R Z5700 u112 112),Z959,Z959⟩,Z1967,(R Z2837 u103 103),Z4410⟩,⟨⟨Z1190,(R (R (R Z5846 u42 42) u106 106) u112 112),Z1190,Z1190⟩,(R u12 Z2251 12),Z3032,(R (R Z4671 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5457 u42 42) u96 96) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1509 29),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2555 113),Z3543⟩,⟨⟨(R u12 Z567 12),Z5586,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1829,Z2751,Z3861⟩,⟨⟨Z989,(R (R (R Z5735 u42 42) u96 96) u106 106),Z989,Z989⟩,(R u39 (R u8 Z2034 8) 39),(R (R Z2892 u88 88) u128 128),(R Z4496 u112 112)⟩,⟨⟨(R u93 Z1299 93),Z5869,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2314 109),(R (R Z3075 u28 28) u64 64),(R Z4707 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5367 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1360,Z6839,Z1360,Z1360⟩,(R u109 Z2420 109),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z300,(R Z5502 u112 112),Z300,Z300⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u113 Z2614 113),Z3644⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5647,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1861,Z2781,Z4290⟩,⟨⟨Z1091,(R Z5781 u112 112),Z1091,Z1091⟩,(R u109 Z2122 109),Z2973,(R (R Z4564 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5408 u112 112),Z88,Z88⟩,⟨Z1412,(R (R Z6947 u24 24) u88 88),Z1412,Z1412⟩,(R u113 Z2510 113),Z3327⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5530,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R Z1736 u42 42),(R (R Z7679 u24 24) u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2661,Z3759⟩,⟨⟨Z923,Z5678,Z923,Z923⟩,Z1936,(R u39 Z2807 39),Z4358⟩,⟨⟨(R Z1143 u88 88),(R Z5810 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2230,Z3009,(R (R (R Z4656 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨Z141,Z5434,Z141,Z141⟩,⟨(R u93 Z1485 93),(R (R Z7110 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2526 49),Z3495⟩,⟨⟨Z512,(R (R (R Z5567 u42 42) u106 106) u112 112),Z512,Z512⟩,⟨(R Z1817 u103 103),(R (R Z7775 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2714 113),Z3823⟩,⟨⟨Z968,(R (R (R Z5710 u42 42) u96 96) u106 106),Z968,Z968⟩,Z1973,Z2846,Z4446⟩,⟨⟨(R Z1197 u88 88),(R (R Z5850 u42 42) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u12 Z2262 12),Z3037,Z4684⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5462 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z7336 u24 24) u88 88),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,Z2574,Z3577⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z5603 u96 96) u112 112),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z1833,Z2762,Z3875⟩,⟨⟨Z1005,(R Z5739 u96 96),Z1005,Z1005⟩,(R u39 (R u8 Z2040 8) 39),(R u113 Z2927 113),(R (R (R Z4525 u42 42) u96 96) u106 106)⟩,⟨⟨(R Z1328 u28 28),(R (R Z6736 u24 24) u88 88),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u109 Z2322 109),Z3086,Z4722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5316 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1337 92),Z6799,(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u45 Z2337 45),(R u92 Z3094 92)⟩,⟨⟨(R u8 Z251 8),Z5477,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u29 Z1555 29),Z7494,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2579 49),Z3614⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5620 u112 112),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,Z1838,Z2770,Z3880⟩,⟨⟨(R u92 Z1023 92),(R (R Z5745 u96 96) u112 112),(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u8 Z2048 8),(R Z2942 u125 125),(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5373,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1385 u28 28),Z6848,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R (R Z2458 u16 16) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u79 Z340 79),Z5508,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,Z2628,Z3680⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1866,Z2787,Z4314⟩,⟨⟨Z1114,(R (R Z5798 u42 42) u106 106),Z1114,Z1114⟩,Z2198,Z2987,(R (R Z4596 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5418,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u92 (R Z1460 u76 76) 92) u96 96),(R (R Z6976 u24 24) u88 88),(R (R u92 (R Z1460 u76 76) 92) u96 96),(R (R u92 (R Z1460 u76 76) 92) u96 96)⟩,(R u113 Z2515 113),Z3339⟩,⟨⟨(R u65 Z440 65),(R (R Z5537 u96 96) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1762 u106 106),Z7733,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2668,Z3764⟩,⟨⟨Z931,(R (R Z5691 u42 42) u106 106),Z931,Z931⟩,Z1951,Z2820,Z4374⟩,⟨⟨Z1148,(R (R Z5839 u42 42) u106 106),Z1148,Z1148⟩,Z2238,Z3018,(R (R Z4662 u42 42) u106 106)⟩⟩,⟨⟨⟨Z177,Z5442,Z177,Z177⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7157 u64 64) u128 128),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2532 49),Z3512⟩,⟨⟨(R u12 Z522 12),Z5573,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1822,(R (R Z7802 u64 64) u128 128),Z1822,Z1822⟩,Z2737,Z3842⟩,⟨⟨Z980,(R (R Z5720 u96 96) u112 112),Z980,Z980⟩,(R u39 Z1987 39),Z2867,Z4464⟩,⟨⟨(R u29 Z1255 29),Z5857,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2297 45),Z3045,(R Z4698 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5329 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1344 92),(R (R Z6817 u64 64) u128 128),(R u92 Z1344 92),(R u92 Z1344 92)⟩,Z2382,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u78 Z281 78),(R (R (R Z5489 u42 42) u106 106) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1568 29),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2590 49),Z3618⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z5635 u42 42) u106 106),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,Z1851,Z2774,Z3884⟩,⟨⟨Z1042,(R Z5752 u96 96),Z1042,Z1042⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z2953,(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5385 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1392 92),Z6857,(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u49 Z2490 49),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u8 Z357 8),(R Z5516 u112 112),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7662 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2650,Z3719⟩,⟨⟨Z905,(R Z5660 u96 96),Z905,Z905⟩,Z1871,(R u39 Z2797 39),(R (R Z4342 u42 42) u106 106)⟩,⟨⟨(R Z1121 u24 24),(R Z5802 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2210,(R Z2995 u106 106),Z4616⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5424 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1468 29),Z7009,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2519 113),Z3395⟩,⟨⟨(R Z455 u77 77),(R Z5546 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1789,Z7742,Z1789,Z1789⟩,Z2673,Z3771⟩,⟨⟨Z936,Z5697,Z936,Z936⟩,Z1960,(R Z2834 u103 103),(R Z4401 u112 112)⟩,⟨⟨(R Z1172 u24 24),(R (R (R Z5843 u42 42) u106 106) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2242,Z3029,(R (R Z4667 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5452,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1504 29),(R (R Z7230 u24 24) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2552 113),Z3534⟩,⟨⟨(R u79 Z556 79),(R Z5579 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1826,(R (R Z7816 u64 64) u128 128),Z1826,Z1826⟩,Z2748,Z3854⟩,⟨⟨Z985,(R (R (R Z5732 u42 42) u96 96) u106 106),Z985,Z985⟩,(R u39 Z2001 39),(R Z2889 u88 88),(R (R Z4486 u42 42) u106 106)⟩,⟨⟨(R u93 Z1287 93),(R Z5866 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2306 45),Z3051,(R Z4703 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5352 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 Z1349 92),(R (R Z6822 u24 24) u88 88),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u45 (R u39 Z2393 39) 45),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z292,(R Z5499 u112 112),Z292,Z292⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z7568 u24 24) u88 88),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u113 Z2604 113),Z3633⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z5643 u112 112),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,Z1856,Z2778,(R Z4270 u96 96)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5772 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2083,Z2964,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5401 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1396 92),(R (R Z6873 u64 64) u128 128),(R u92 Z1396 92),(R u92 Z1396 92)⟩,(R u113 Z2507 113),Z3318⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5521 u96 96),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7670 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2654,Z3738⟩,⟨⟨Z920,(R (R Z5673 u42 42) u106 106),Z920,Z920⟩,(R u109 Z1917 109),(R u39 Z2804 39),(R Z4352 u112 112)⟩,⟨⟨Z1139,(R Z5807 u112 112),Z1139,Z1139⟩,Z2218,Z2999,(R (R (R Z4653 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5430,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1477 29),(R (R Z7083 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2523 49),Z3434⟩,⟨⟨(R u78 Z491 78),Z5553,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R Z1812 u103 103),(R (R Z7753 u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u49 Z2682 49),Z3794⟩,⟨⟨Z960,(R Z5701 u112 112),Z960,Z960⟩,Z1969,(R Z2838 u103 103),Z4418⟩,⟨⟨Z1193,(R (R Z5847 u42 42) u106 106),Z1193,Z1193⟩,(R u12 Z2252 12),Z3033,(R (R Z4672 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5459 u96 96) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1531 93),Z7265,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2556 113),Z3564⟩,⟨⟨(R u12 Z569 12),(R Z5593 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,Z1830,Z2752,Z3866⟩,⟨⟨Z992,(R (R (R Z5736 u42 42) u96 96) u106 106),Z992,Z992⟩,(R u39 (R u8 Z2037 8) 39),(R u49 Z2895 49),Z4500⟩,⟨⟨Z1304,Z5870,Z1304,Z1304⟩,(R u109 Z2315 109),(R (R Z3077 u28 28) u64 64),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5368 u96 96) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1380,Z6840,Z1380,Z1380⟩,(R u109 (R u79 Z2421 79) 109),(R Z3209 u125 125)⟩,⟨⟨(R u8 Z303 8),Z5503,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z7605,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u113 Z2615 113),Z3672⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5648,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1862,Z2782,(R Z4294 u112 112)⟩,⟨⟨Z1095,(R Z5782 u112 112),Z1095,Z1095⟩,(R u109 Z2128 109),Z2976,Z4584⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5409 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u92 Z1441 92),(R (R Z6959 u24 24) u88 88),(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u113 Z2511 113),Z3331⟩,⟨⟨Z406,Z5531,Z406,Z406⟩,⟨Z1750,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z1750,Z1750⟩,Z2662,Z3760⟩,⟨⟨Z925,Z5679,Z925,Z925⟩,Z1937,Z2809,Z4364⟩,⟨⟨(R Z1144 u88 88),Z5813,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2231,Z3011,(R (R Z4657 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z5436 u42 42) u106 106),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1486 93),(R (R Z7112 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2527 49),Z3498⟩,⟨⟨(R u12 Z515 12),(R (R Z5568 u42 42) u106 106),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1818,(R (R Z7781 u64 64) u128 128),Z1818,Z1818⟩,(R u113 Z2719 113),Z3826⟩,⟨⟨Z969,(R (R Z5712 u96 96) u112 112),Z969,Z969⟩,Z1974,Z2852,(R Z4449 u112 112)⟩,⟨⟨(R Z1198 u88 88),(R (R Z5851 u42 42) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2276,Z3038,Z4687⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5463 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1535 93),(R (R Z7341 u24 24) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2575,Z3578⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5606 u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,Z1834,Z2763,Z3876⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z5740 u96 96),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,(R u8 Z2043 8),(R u113 Z2928 113),(R (R (R Z4526 u42 42) u96 96) u106 106)⟩,⟨⟨(R Z1329 u28 28),(R (R Z6752 u24 24) u88 88),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R u92 Z3087 92),Z4726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19537 ok19537)
