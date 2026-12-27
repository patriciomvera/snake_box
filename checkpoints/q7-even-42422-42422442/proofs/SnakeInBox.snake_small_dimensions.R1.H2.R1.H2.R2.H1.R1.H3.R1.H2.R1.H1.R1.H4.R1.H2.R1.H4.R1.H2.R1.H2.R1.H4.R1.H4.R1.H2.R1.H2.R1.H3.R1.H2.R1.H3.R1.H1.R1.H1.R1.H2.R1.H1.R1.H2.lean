import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (node (lf 1026919682631049348) (lf 100065222443062) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535523139599) (lf 7527136368864564609070) (lf 44535523139599) (lf 44535523139599)) (node (lf 111830139851395719213236274) (lf 1071941933398343700) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11342520455) (lf 1008913529384468508) (lf 11342520455) (lf 11342520455)) (node (lf 167130062766124) (lf 7895981168451274506268) (lf 167130062766124) (lf 167130062766124)) (node (lf 6510272597) (lf 9371810780636921724982) (lf 6510272597) (lf 6510272597)) (node (lf 140204310192311) (lf 134150821412932) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 79724190736521) (lf 954868679756505152) (lf 79724190736521) (lf 79724190736521)) (node (lf 516147) (lf 7822239229252087496734) (lf 516147) (lf 516147)) (node (lf 17248821471) (lf 1117010368754810966) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969537) (lf 140754334695542) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 118209782210711) (lf 711654512695427100) (lf 118209782210711) (lf 118209782210711)) (node (lf 140750441922748) (lf 1376334) (lf 140750441922748) (lf 140750441922748)) (node (lf 197919140266084) (lf 1044920334828765192) (lf 197919140266084) (lf 197919140266084)) (node (lf 3211569) (lf 9076870070726705397868) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 116561655496788) (lf 15637749925) (lf 15637749925)) (node (lf 123709085556937) (lf 8265096203806836424750) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104933028083) (lf 1062934734277804054) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033287691) (lf 1135014319085289502) (lf 5033287691) (lf 5033287691)) (node (lf 1482805) (lf 9371810766343270563868) (lf 1482805) (lf 1482805)) (node (lf 1827019) (lf 954873085050912832) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 1098987171132375110) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 1638595) (lf 12013707411) (lf 12013707411)) (node (lf 2056347) (lf 9371900839435329765406) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 1008923970718318670) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 7674584206371291693076) (lf 3260675) (lf 3260675))) (node (node (lf 10478164998020038606868) (lf 109961767157790) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12027736550504854511682) (lf 16912810108) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020815994978472) (lf 1130485979237498892) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 3020251149) (lf 138548129792078) (lf 3020251149) (lf 3020251149)) (node (lf 8929188018558074372242) (lf 900825490670485556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 1044925283906158628) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 95118293049483) (lf 1376291) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702859460757) (lf 138548935098396) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389369933) (lf 7896161332227578953792) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 140751447654427) (lf 2089211) (lf 2089211))) (node (node (lf 12147990677) (lf 138546787237923) (lf 12147990677) (lf 12147990677)) (node (lf 12685058221) (lf 11544100908) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 9372062998708729348180) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 9002947946860493013028) (lf 3244301) (lf 3244301))) (node (node (lf 1581215) (lf 136350717313144) (lf 1581215) (lf 1581215)) (node (lf 114362699792520) (lf 7822239236948668891180) (lf 114362699792520) (lf 114362699792520)) (node (lf 13429788191944845590572) (lf 1098963530625744908) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342663))) (node (node (node (lf 13355786375) (lf 117657408553027) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 1144052853481914492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134155184283796) (lf 116560312827956) (lf 134155184283796) (lf 134155184283796)) (node (lf 113038991888536552793096246) (lf 138004547862584) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1171471) (lf 864790088998453300) (lf 1171471) (lf 1171471)) (node (lf 16577388723) (lf 9297933719155262193694) (lf 16577388723) (lf 16577388723)) (node (lf 8523620447) (lf 9372062987713613070400) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 1130537662727225452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777044238822162438) (lf 1144031961552699459) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341871) (lf 1144014372185554998) (lf 8523341871) (lf 8523341871)) (node (lf 7986864231) (lf 698136016694919176) (lf 7986864231) (lf 7986864231)) (node (lf 3359007) (lf 1098992666072973380) (lf 3359007) (lf 3359007))) (node (node (lf 10773132750418740527108) (lf 11678122030) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388872717) (lf 116559775957036) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 1130534357884059662) (lf 69826438324303) (lf 69826438324303)) (lf 3473755)))) (node (node (node (node (lf 90119) (lf 3195245) (lf 90119) (lf 90119)) (node (lf 12282306695) (lf 1135007171320184886) (lf 12282306695) (lf 12282306695)) (node (lf 61028197556295) (lf 105564793733166) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 1107970730417373204) (lf 16577880243) (lf 16577880243))) (node (node (lf 110510650499205) (lf 1135014318951071772) (lf 110510650499205) (lf 110510650499205)) (node (lf 1466419) (lf 7084333436405832597532) (lf 1466419) (lf 1466419)) (node (lf 189124053745748) (lf 1008906378532208694) (lf 189124053745748) (lf 189124053745748)) (node (lf 9372063017957968232630) (lf 138005219033156) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 114908697059465) (lf 1116998268757762112) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548459) (lf 9371765731446508404766) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942032) (lf 16913072252) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141303956119745) (lf 1153035862943596552) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1237129) (lf 819740903752515612) (lf 1237129) (lf 1237129)) (node (lf 680003) (lf 963886879764824148) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 1071941932593037320) (lf 136904835915977) (lf 136904835915977)) (lf 3391797))) (node (node (node (lf 873778601320824964) (lf 3449251) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 3154485291) (lf 138551888052348) (lf 3154485291) (lf 3154485291)) (node (lf 1008921229187940496) (lf 117659421818926) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664576181) (lf 140747891458070) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624254603) (lf 95668786282531) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 7822338307344378200092) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056403) (lf 1135017070146060352) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 140750777180230) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220629) (lf 139651399532611) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 9371954882630858309662) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 1144037459110920270) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 9076861015148939018260) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 10604380190) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023060679) (lf 1144052855092527228) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 137998104985612) (lf 7315742763) (lf 7315742763)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 11275468835) (lf 11074117765) (lf 11074117765)) (node (lf 7315234853) (lf 1117009265485086804) (lf 7315234853) (lf 7315234853)) (node (lf 5704933397) (lf 8265006135112823734324) (lf 5704933397) (lf 5704933397)) (node (lf 9298262528114529304756) (lf 1071946881670430756) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 112709673787525) (lf 109962706051116) (lf 112709673787525) (lf 112709673787525)) (node (lf 1098981675319574676) (lf 774711505488019486) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101305037) (lf 9371900858127027437632) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 1130533264412213352) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14295670933) (lf 14227767331) (lf 14295670933) (lf 14295670933)) (node (lf 16980091053) (lf 1144009974139043886) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 138552827412566) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 17180426296) (lf 3195157) (lf 3195157))) (node (node (lf 1581213) (lf 864785696119324716) (lf 1581213) (lf 1581213)) (node (lf 127557309112456) (lf 7896071249239915102252) (lf 127557309112456) (lf 127557309112456)) (node (lf 130307900154029) (lf 698139315632504846) (lf 130307900154029) (lf 130307900154029)) (lf 3457359))) (node (node (node (lf 1237127) (lf 136349106503747) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 86871887822876) (lf 1433647) (lf 1433647)) (node (lf 5839052823) (lf 9150593965840568942644) (lf 5839052823) (lf 5839052823)) (node (lf 136905775538359) (lf 138005219033144) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9961593105863866925062) (lf 13087703092) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16577388695) (lf 7895990176750040891422) (lf 16577388695) (lf 16577388695)) (node (lf 8523604047) (lf 13691846732) (lf 8523604047) (lf 8523604047)) (node (lf 141304358953151) (lf 1130538762238869612) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12282159251) (lf 16643981347) (lf 12282159251) (lf 12282159251)) (node (lf 12953575583) (lf 116561655693396) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 698140414741495816) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 140753461166148) (lf 3490079) (lf 3490079))) (node (node (lf 99517413531813) (lf 819754097892048948) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344237589254090412032012) (lf 9298122878036193493036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538449985582) (lf 1130493676355878932) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (node (lf 15503646895) (lf 105562780581952) (lf 15503646895) (lf 15503646895)) (node (lf 52232104501263) (lf 109962840358958) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727329415253) (lf 137998776074262) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11342585993) (lf 109964250300446) (lf 11342585993) (lf 11342585993)) (node (lf 92487031301390908245950482) (lf 9150404801462079504412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778315) (lf 117659958689846) (lf 778315) (lf 778315)) (node (lf 2039929) (lf 936857584546742342) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 112163609403468) (lf 14026940557) (lf 14026940557)) (node (lf 1564843) (lf 112160789856286) (lf 1564843) (lf 1564843)) (node (lf 827459) (lf 116561923440716) (lf 827459) (lf 827459)) (node (lf 1157564759124213952) (lf 140746884055052) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 237595) (lf 85771571281948) (lf 237595) (lf 237595)) (node (lf 55531042086981) (lf 14362673238) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835899561) (lf 1107970729612066824) (lf 136904835899561) (lf 136904835899561)) (lf 3277113))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 13691387980) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 138550143057966) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 90170355908644) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1155085) (lf 100066832859171) (lf 1155085) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 10469621788) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9224371956932425629850) (lf 112163071557696) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153058410315284712) (lf 1062963871671484496) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 46731190509573) (lf 963882483530252364) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094074909) (lf 9298275992726942973982) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 117661971955796) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 9076861016248450646038) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613777399830) (lf 94569275457580) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035937878814244998) (lf 7084360466799689891884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 1130512367516958732) (lf 15906726059) (lf 15906726059)) (lf 3260741))) (node (node (node (lf 1006706695) (lf 107213927612460) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 1117010364996714582) (lf 130303739125925) (lf 130303739125925)) (node (lf 7852433429) (lf 9371810779537410097204) (lf 7852433429) (lf 7852433429)) (node (lf 69827109511223) (lf 140754334023716) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 112711552835717) (lf 1116987273641295907) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 11275583518) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 9371909865326282195008) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719037) (lf 1130537662458789992) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7822230220957683957892) (lf 1117009268907638868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592311) (lf 12080971828) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 138553498501216) (lf 15638241445) (lf 15638241445)) (node (lf 3277079) (lf 140751447654456) (lf 3277079) (lf 3277079))) (node (node (lf 1843393) (lf 954857688666898476) (lf 1843393) (lf 1843393)) (node (lf 15772262603) (lf 918844286689706028) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 85221681168398) (lf 139104127393965) (lf 139104127393965)) (lf 3178841))) (node (node (node (lf 145136138895364) (lf 878288799225069596) (lf 145136138895364) (lf 145136138895364)) (node (lf 7449468943) (lf 963862689703706652) (lf 7449468943) (lf 7449468943)) (node (lf 135804653068487) (lf 139650057355316) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440087) (lf 114359611818052) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 96217938911371) (lf 109964250497078) (lf 96217938911371) (lf 96217938911371)) (node (lf 66524816023607) (lf 6715425577628246376478) (lf 66524816023607) (lf 66524816023607)) (node (lf 17114603743) (lf 117661166649422) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106302) (lf 1130537662861443182) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14429708439) (lf 16912449603) (lf 14429708439) (lf 14429708439)) (node (lf 17114325175) (lf 138551888248956) (lf 17114325175) (lf 17114325175)) (node (lf 16040911047) (lf 137997836550152) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 9003056057440805912656) (lf 3227941) (lf 3227941))) (node (node (lf 125906229469349) (lf 954862086713409588) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306155323533) (lf 138550008840236) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663206) (lf 891797948303196180) (lf 139654017663206) (lf 139654017663206)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 126455515512966) (lf 1135012668878323776) (lf 126455515512966) (lf 126455515512966)) (node (lf 1712209) (lf 1144024268192858158) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 936833944711200790) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7379454313395251101828) (lf 963877533244899358) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12282388627) (lf 7896071240443822080028) (lf 12282388627) (lf 12282388627)) (node (lf 1810635) (lf 138550679928886) (lf 1810635) (lf 1810635)) (node (lf 8121147497) (lf 1062958374113345606) (lf 8121147497) (lf 8121147497))) (node (node (lf 1543675923) (lf 117661166649411) (lf 1543675923) (lf 1543675923)) (node (lf 1466523) (lf 7896161313535881281566) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 136353133035596) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 7674584203072756809742) (lf 3187075) (lf 3187075))) (node (node (lf 1269907) (lf 1144000076923781148) (lf 1269907) (lf 1269907)) (node (lf 11953940561512599404548) (lf 15033761888) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117020816129425576) (lf 698136016963354636) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 116557896908878) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 8264961099116549947444) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461525) (lf 936838887815544859) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 42334217805837) (lf 116561320149076) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 117658213859356) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321693) (lf 963875879145553984) (lf 6510321693) (lf 6510321693)) (node (lf 140754200461544) (lf 1098992668690514000) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12147925139) (lf 116561319460942) (lf 12147925139) (lf 12147925139)) (node (lf 8389107741) (lf 109962706878508) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 9371954912317672259668) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 7674737337554715590692) (lf 3293449) (lf 3293449))) (node (node (lf 12819095695) (lf 112161461502028) (lf 12819095695) (lf 12819095695)) (node (lf 114912455614601) (lf 98967589650476) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 1062934733606715404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 112163273441356) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 16912613500) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960574963860) (lf 13423247412) (lf 120960574963860) (lf 120960574963860)) (node (lf 69826975031351) (lf 138001997414456) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7527046280383705464964) (lf 11677319203) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437260579666835947542) (lf 774706002561171486) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 9298167940976408625308) (lf 136352327729216) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345000124) (lf 140754334580840) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30238650327047) (lf 14362894422) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228309039) (lf 963870387090407478) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 139654889193596) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 140753461166136) (lf 3440925) (lf 3440925))) (node (node (lf 417827) (lf 1144008873016803372) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 7822338316140471222316) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 1044920335231418382) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3342681))) (node (node (node (lf 17716813830) (lf 109964250284060) (lf 17716813830) (lf 17716813830)) (node (lf 12819226767) (lf 1134999475544096796) (lf 12819226767) (lf 12819226767)) (node (lf 1108007568553951382) (lf 7896071254737473241142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421687) (lf 129752774836292) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 783705509597364358) (lf 1135014320695902262) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1405189058732695606) (lf 7896017198347805163550) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1144037465621446814) (lf 14228717652) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304359002361) (lf 1130538762775740532) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 100615985488019) (lf 17047249022) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581121) (lf 1117004869049188428) (lf 1581121) (lf 1581121)) (node (lf 1892551) (lf 891797947497889800) (lf 1892551) (lf 1892551)) (node (lf 3195179) (lf 1153056758496673872) (lf 3195179) (lf 3195179))) (node (node (lf 810742502202318980) (lf 1144013271063314484) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8707854109071898132620) (lf 7084369475098456277038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017630382) (lf 1044920335634071572) (lf 139654017630382) (lf 139654017630382)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 155653) (lf 155653)) (node (lf 12282355881) (lf 954863186225037366) (lf 12282355881) (lf 12282355881)) (node (lf 61028331806791) (lf 864786791201767470) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577896691) (lf 1130534358286712852) (lf 16577896691) (lf 16577896691))) (node (node (lf 13490004103) (lf 10469531676) (lf 13490004103) (lf 13490004103)) (node (lf 20401471532) (lf 94568469331996) (lf 20401471532) (lf 20401471532)) (node (lf 8120885333) (lf 13423263798) (lf 8120885333) (lf 8120885333)) (node (lf 135805189939383) (lf 138005084799044) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9731956877) (lf 963875879145463872) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558540946620442) (lf 8264961087021922041886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305041) (lf 1135024767264325718) (lf 15101305041) (lf 15101305041)) (node (lf 141304358772929) (lf 7674584199774221926408) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 118209782145159) (lf 92369446895644) (lf 118209782145159) (lf 118209782145159)) (node (lf 565315) (lf 136350717116494) (lf 565315) (lf 565315)) (node (lf 1621361843598311524) (lf 1130531058946473992) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244337) (lf 9076897092324469669996) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3277175) (lf 1597575) (lf 1597575)) (node (lf 15637749897) (lf 117661167124566) (lf 15637749897) (lf 15637749897)) (node (lf 114912724066449) (lf 116559910174766) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641320661) (lf 1071941933532561430) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5033517067) (lf 1144021518340046878) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 918844285615964188) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056415) (lf 963880284305670208) (lf 2056415) (lf 2056415)) (node (lf 8121131065) (lf 1130537660177088582) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013723795) (lf 136352864600131) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 117658348077086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 1144031961552699470) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 140747420925972) (lf 3285391) (lf 3285391))) (node (node (lf 10478164998020038606860) (lf 918821195066474526) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027664488512300269574) (lf 17047027838) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 738675560435449868) (lf 1925227) (lf 1925227)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 7315234859) (lf 139647641436238) (lf 7315234859) (lf 7315234859)) (node (lf 1744981) (lf 7527136372163099492404) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513076) (lf 1130531060825522212) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112710479093899) (lf 1597608) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322458773) (lf 139648446742556) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241755165) (lf 116561118134336) (lf 6241755165) (lf 6241755165)) (node (lf 2056435) (lf 140751448268880) (lf 2056435) (lf 2056435))) (node (node (lf 14295474325) (lf 139651063988302) (lf 14295474325) (lf 14295474325)) (node (lf 12685058205) (lf 1135001675372658732) (lf 12685058205) (lf 12685058205)) (node (lf 7315693637) (lf 9372081013107238862932) (lf 7315693637) (lf 7315693637)) (node (lf 3162383) (lf 9076734923155465437220) (lf 3162383) (lf 3162383))) (node (node (lf 1843359) (lf 138549740568700) (lf 1843359) (lf 1843359)) (node (lf 1044949476249747592) (lf 100067101294636) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13429720636300764741676) (lf 1130537656284774412) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3162443))) (node (node (node (lf 10134610055) (lf 123158389719136) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674252) (lf 756691609286066204) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 9150539922645040398388) (lf 1761367) (lf 1761367)) (node (lf 113039213253971785714155574) (lf 130852286480440) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 43432789794827) (lf 109964250480692) (lf 43432789794827) (lf 43432789794827)) (node (lf 135801968418967) (lf 7084333437505344225310) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338079) (lf 9372081002112122585152) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 1108015258624950299) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256777044239291965446) (lf 15033172003) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341855) (lf 12886278208) (lf 8523341855) (lf 8523341855)) (node (lf 7449927751) (lf 1130481580922486792) (lf 7449927751) (lf 7449927751)) (node (lf 3408159) (lf 140751447654468) (lf 3408159) (lf 3408159))) (node (node (lf 10773348923200854310916) (lf 1116988374764159022) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162573) (lf 9150539918246993887276) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438094895) (lf 1098963530759962638) (lf 69826438094895) (lf 69826438094895)) (lf 3490139)))) (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 15503646889) (lf 1144014370574942262) (lf 15503646889) (lf 15503646889)) (node (lf 43435743043599) (lf 9298023799943902789678) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 1130538756333289492) (lf 16309182643) (lf 16309182643))) (node (node (lf 11342520453) (lf 1144021518205829148) (lf 11342520453) (lf 11342520453)) (node (lf 3691421747) (lf 95667980976156) (lf 3691421747) (lf 3691421747)) (node (lf 189124053827670) (lf 12214452278) (lf 189124053827670) (lf 189124053827670)) (node (lf 9150697582724241866934) (lf 17181139012) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14026940559) (lf 1135014321366990912) (lf 14026940559) (lf 14026940559)) (node (lf 1548443) (lf 105563719991326) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 17047289982) (lf 843877) (lf 843877)) (node (lf 1157564759124410592) (lf 1153049057083326472) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1220745) (lf 864776900026302492) (lf 1220745) (lf 1220745)) (node (lf 1630403) (lf 14228455508) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 1130534357481406472) (lf 136904835915945) (lf 136904835915945)) (lf 3424565))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 3020251147) (lf 139651399680126) (lf 3020251147) (lf 3020251147)) (node (lf 114912656949392) (lf 123156980039726) (lf 114912656949392) (lf 114912656949392)) (node (lf 134706483601589) (lf 140754333909014) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11476787339) (lf 98967321215011) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 112160655638556) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728667) (lf 1144024269400817728) (lf 1728667) (lf 1728667)) (node (lf 141303956300009) (lf 140754334302278) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 29139004465171) (lf 139651400097918) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575901) (lf 136350046027806) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 16643981390) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 7674584207470803320854) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 1116979578671136798) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118210990497927) (lf 6641611587432091074604) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960523) (lf 85221546950668) (lf 7449960523) (lf 7449960523)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 11275468867) (lf 11074183301) (lf 11074183301)) (node (lf 4094009357) (lf 1135023663994601556) (lf 4094009357) (lf 4094009357)) (node (lf 6241820741) (lf 105565196386356) (lf 6241820741) (lf 6241820741)) (node (lf 9298276040562678857908) (lf 1098968479434702884) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 112711552868493) (lf 109964250415148) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098977826827436180) (lf 783718704742776862) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980386013) (lf 117660629778496) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 1071984265065775208) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 99516339626117) (lf 14227767363) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091037) (lf 109963243749428) (lf 16980091037) (lf 16980091037)) (node (lf 6778560549) (lf 139652339056726) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 140750776483896) (lf 3277077) (lf 3277077))) (node (node (lf 1843357) (lf 109962706681900) (lf 1843357) (lf 1843357)) (node (lf 1663051) (lf 105564659515436) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 698140415144149006) (lf 139104127590605) (lf 139104127590605)) (lf 3178833))) (node (node (node (lf 13355901063) (lf 136352529252472) (lf 13355901063) (lf 13355901063)) (node (lf 3154468879) (lf 774711505353801756) (lf 3154468879) (lf 3154468879)) (node (lf 7986667543) (lf 9371954894725486215220) (lf 7986667543) (lf 7986667543)) (node (lf 140204444672231) (lf 17181925432) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 81605370723245044522893318) (lf 1135006070465789987) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1107989974220161174) (lf 8264925058224903012382) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6375989279) (lf 1135019269706186828) (lf 6375989279) (lf 6375989279)) (node (lf 140204310388959) (lf 140753327317100) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14429642899) (lf 16643981379) (lf 14429642899) (lf 14429642899)) (node (lf 17114341567) (lf 117661167321174) (lf 17114341567) (lf 17114341567)) (node (lf 15638257863) (lf 738675560167014408) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 140753998102596) (lf 3522847) (lf 3522847))) (node (node (lf 95119098552453) (lf 864790094165835828) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827939109294114947084) (lf 9371909854331165917228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538181550126) (lf 137998641856532) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3260783) (lf 548883) (lf 548883)) (node (lf 15503581319) (lf 954868683783176256) (lf 15503581319) (lf 15503581319)) (node (lf 61028197523471) (lf 954873083842953262) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329415221) (lf 82471627030550) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13490069641) (lf 918841536971112478) (lf 13490069641) (lf 13490069641)) (node (lf 12282405043) (lf 900825489059872796) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825608356753915930) (lf 123157516910646) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440393833) (lf 1130517868967493702) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14026940553) (lf 13423370318) (lf 14026940553) (lf 14026940553)) (node (lf 1564827) (lf 9150503881753393463326) (lf 1564827) (lf 1564827)) (node (lf 876647) (lf 9298113888429124780108) (lf 876647) (lf 876647)) (node (lf 1157564758855778496) (lf 140746884153356) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 253979) (lf 954848892573876252) (lf 253979) (lf 253979)) (node (lf 46734412128261) (lf 1117010366607327318) (lf 46734412128261) (lf 46734412128261)) (node (lf 128108474212521) (lf 1130538755527983112) (lf 128108474212521) (lf 128108474212521)) (lf 3309881))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 1117004867438575692) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 139649654702126) (lf 5839167571) (lf 5839167571)) (node (lf 136905641205973) (lf 137999715696676) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 24740957888523) (lf 13423370408) (lf 24740957888523) (lf 24740957888523)) (node (lf 93091568025198314593337380) (lf 1144000075715428380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321749) (lf 9150503900445091135552) (lf 6510321749) (lf 6510321749)) (node (lf 140754200477940) (lf 1130533262801600592) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 46732801187861) (lf 13691805772) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 9372080983420424912926) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 9150548947436481200212) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 936838887815708708) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613777399822) (lf 98967321968692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486466154191170060422) (lf 900818893063749676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 936833944040112140) (lf 16040943819) (lf 16040943819)) (lf 3293509))) (node (node (node (lf 1543577607) (lf 107214598701110) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125901) (lf 15033565280) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135043605) (lf 918844287226576948) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 10402431032) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 112711552966797) (lf 864786790262095907) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796951) (lf 1144006674933071902) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980353229) (lf 123158187999296) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527037) (lf 1108013062084804712) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1237015) (lf 1135023667417153620) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 1116991674909655092) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 139653010145376) (lf 16443613413) (lf 16443613413)) (node (lf 3326231) (lf 140753058463800) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880251736208) (lf 11543904300) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13758980235) (lf 963880282963492908) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 891797947900542990) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3211609))) (node (node (node (lf 145136138895364) (lf 107213659275292) (lf 145136138895364) (lf 145136138895364)) (node (lf 61026049810447) (lf 1008898685977493532) (lf 61026049810447) (lf 61026049810447)) (node (lf 135804116066455) (lf 9372080995515052818484) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 138002668585028) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 96217938911367) (lf 954863182198366262) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524816023605) (lf 7527082316872943042590) (lf 66524816023605) (lf 66524816023605)) (node (lf 17114587351) (lf 1638478) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 1108016360619688046) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282159239) (lf 16913031292) (lf 12282159239) (lf 12282159239)) (node (lf 12819226783) (lf 954875282463555660) (lf 12819226783) (lf 12819226783)) (node (lf 1958119) (lf 85221278515208) (lf 1958119) (lf 1958119)) (node (lf 3260709) (lf 1153049061915164752) (lf 3260709) (lf 3260709))) (node (node (lf 125905424130181) (lf 12080775220) (lf 125905424130181) (lf 125905424130181)) (node (lf 1062970472298815690) (lf 139649520484396) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1144045712696983726) (lf 1130512368053829652) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 126456052383878) (lf 1144019868133081152) (lf 126456052383878) (lf 126456052383878)) (node (lf 53331750412365) (lf 112161863598126) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329300533) (lf 1130517865746268182) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (node (lf 16308953267) (lf 105563585773596) (lf 16308953267) (lf 16308953267)) (node (lf 2056413) (lf 139650191573046) (lf 2056413) (lf 2056413)) (node (lf 66528440295481) (lf 1130533262130511942) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422740499) (lf 117661167542358) (lf 3422740499) (lf 3422740499)) (node (lf 2056371) (lf 116558836432926) (lf 2056371) (lf 2056371)) (node (lf 942187) (lf 138552156323916) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 140747018272782) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 810734804009386014) (lf 1269899) (lf 1269899)) (node (lf 11953940565910645915652) (lf 1117015864165466208) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1049465172316979368) (lf 698139315498287116) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981860438154) (lf 117657408553038) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16309215443) (lf 100067638165556) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 936838892849070116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9887797121270128132100) (lf 117659019165731) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322573477) (lf 123155772080156) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820749) (lf 12885540928) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 1130537660848177232) (lf 1024123) (lf 1024123))) (node (node (lf 14295408787) (lf 117660831105102) (lf 14295408787) (lf 14295408787)) (node (lf 12953559221) (lf 918828893258481708) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 136353669906516) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 8560226089090658467876) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140077751713934) (lf 116559508013140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147913) (lf 9150395803058917769260) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1130533258238197772) (lf 1941613) (lf 1941613)) (lf 3227975))) (node (node (node (lf 4764917767) (lf 13087408206) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884109) (lf 17046831230) (lf 130304812884109) (lf 130304812884109)) (node (lf 1098999269653364884) (lf 1117002670831239220) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113039213253971786519593046) (lf 138002668585016) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 7527046286980976582794) (lf 13087653934) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512784544570728498) (lf 7895981169550786134046) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1826911) (lf 138551351017536) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 1071986464089030764) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 47832447049751) (lf 1117010363385823299) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 1008906383364194358) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 129752774959212) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 140753863868472) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 864786795630952494) (lf 1351717) (lf 1351717)) (node (lf 59928820162635) (lf 112161729380396) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298226494919463764140) (lf 1130531059349127182) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3359067))) (node (node (node (lf 17716813828) (lf 918841536836894748) (lf 17716813828) (lf 17716813828)) (node (lf 16040452239) (lf 1144006674798854172) (lf 16040452239) (lf 16040452239)) (node (lf 1108003719927611542) (lf 8265006136212335362102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805995245751) (lf 138004547862596) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 783713206245908618) (lf 1144021519950659638) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1405189058732695604) (lf 98966650126366) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1843297) (lf 1117009269243183188) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 140753864188020) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 118208171532435) (lf 1135043458626453624) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592313) (lf 1135019267558703180) (lf 4362592313) (lf 4362592313)) (node (lf 1908841) (lf 1130512367248523272) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 9076861061328427384936) (lf 3244331) (lf 3244331))) (node (node (lf 1026919682631073957) (lf 864791193677463606) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1062970472097464460) (lf 8264961095818015064110) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1144045712696983726) (lf 1130531059751780372) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342691))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 11745435783) (lf 12214992950) (lf 11745435783) (lf 11745435783)) (node (lf 44535523106831) (lf 7822284274044454305838) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662515) (lf 1098963531162615828) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731907717) (lf 13087506460) (lf 9731907717) (lf 9731907717)) (node (lf 20401618990) (lf 9150359765465805717532) (lf 20401618990) (lf 20401618990)) (node (lf 8120967255) (lf 1117002670965456950) (lf 8120967255) (lf 8120967255)) (node (lf 9372063017957968363734) (lf 135250333057092) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 114908697059469) (lf 12885450816) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564861) (lf 100066161770526) (lf 1564861) (lf 1564861)) (node (lf 17248821469) (lf 15034024032) (lf 17248821469) (lf 17248821469)) (node (lf 141304224751841) (lf 140746615619592) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1237141) (lf 774704907478728732) (lf 1237141) (lf 1237141)) (node (lf 581699) (lf 138549740404814) (lf 581699) (lf 581699)) (node (lf 197920146923622) (lf 1062934733338279944) (lf 197920146923622) (lf 197920146923622)) (node (lf 3309873) (lf 1153056760375722092) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3309943) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 1638544) (lf 128104447385737) (lf 128104447385737)) (node (lf 123709085556881) (lf 9298113871936450363438) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905641320629) (lf 1130537656955863062) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9597722763) (lf 94569274826796) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 13423050780) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826971) (lf 13423345728) (lf 1826971) (lf 1826971)) (node (lf 8121032761) (lf 1107994370387132486) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161436819) (lf 136352865214584) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 9150548917749667250206) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 15033172046) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 936830091722784788) (lf 3293443) (lf 3293443))) (node (node (lf 10537312397) (lf 86871082909726) (lf 10537312397) (lf 10537312397)) (node (lf 12027736546106338197510) (lf 1135043456814514296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 1130493675819008012) (lf 7449976939) (lf 7449976939)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 963886878154211412) (lf 59926403964941) (lf 59926403964941)) (node (lf 5704933445) (lf 7822284277342989189172) (lf 5704933445) (lf 5704933445)) (node (lf 9298276040563618382004) (lf 1062939682415673380) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 112711552835723) (lf 138551552704636) (lf 112711552835723) (lf 112711552835723)) (node (lf 846776247694688404) (lf 9298275991627431346204) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369885) (lf 9150539929242110165056) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 140751448006736) (lf 2056427) (lf 2056427))) (node (node (lf 12147925125) (lf 963886874261880899) (lf 12147925125) (lf 12147925125)) (node (lf 16980091061) (lf 954858789789138990) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 123159664394326) (lf 7315693605) (lf 7315693605)) (node (lf 3244303) (lf 1153035864822644772) (lf 3244303) (lf 3244303))) (node (node (lf 12953313425) (lf 139649252196478) (lf 12953313425) (lf 12953313425)) (node (lf 127556839325832) (lf 9297978762848117375020) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127639757) (lf 1130538755796418572) (lf 139104127639757) (lf 139104127639757)) (lf 3457357))) (node (node (node (lf 1171591) (lf 1179715) (lf 1171591) (lf 1171591)) (node (lf 8707709974640019669132) (lf 6346391615862070296604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151127) (lf 117659824472116) (lf 5839151127) (lf 5839151127)) (node (lf 140204444672243) (lf 138005084799032) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 43433863667727) (lf 963869282075697204) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292311) (lf 900815593589293086) (lf 12819292311) (lf 12819292311)) (node (lf 8523604055) (lf 112163608445004) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 1108015261108060268) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84023517546408279781031942) (lf 15033172035) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953575607) (lf 112163609182284) (lf 12953575607) (lf 12953575607)) (node (lf 7986798663) (lf 698139315229851656) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 140753058463812) (lf 3440927) (lf 3440927))) (node (node (lf 10773348927598900822020) (lf 1135002773273673774) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625468997) (lf 9371900847131911159852) (lf 59929625468997) (lf 59929625468997)) (node (lf 13503584176538450182222) (lf 1130485979774369812) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3539291)))) (node (node (node (node (lf 548871) (lf 3309933) (lf 548871) (lf 548871)) (node (lf 15503532167) (lf 109964048859200) (lf 15503532167) (lf 15503532167)) (node (lf 61028197556239) (lf 9371810776238875213870) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224480056519836713138) (lf 140754333892628) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13490004101) (lf 878301993499017246) (lf 13490004101) (lf 13490004101)) (node (lf 3557187603) (lf 98966515908636) (lf 3557187603) (lf 3557187603)) (node (lf 189124053827668) (lf 116560447045686) (lf 189124053827668) (lf 189124053827668)) (node (lf 9372063017957162926262) (lf 17180876868) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 9731940489) (lf 1144019866924638272) (lf 9731940489) (lf 9731940489)) (node (lf 2056381) (lf 9371810767442782191646) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 1144052857240010876) (lf 876645) (lf 876645)) (node (lf 1157564759124410560) (lf 9076861008551869251592) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 10067542152) (lf 109961632940060) (lf 10067542152) (lf 10067542152)) (node (lf 1663171) (lf 1135023665605214292) (lf 1663171) (lf 1663171)) (node (lf 128108608430249) (lf 1098963530357309448) (lf 128108608430249) (lf 128108608430249)) (lf 3424567))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 7181017131) (lf 112159850348620) (lf 7181017131) (lf 7181017131)) (node (lf 123159329734800) (lf 9150593962542034059310) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104933028069) (lf 90170355810340) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624270987) (lf 98967321337908) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 9150503880653881835548) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056395) (lf 7822338327135587500096) (lf 2056395) (lf 2056395)) (node (lf 141303956283625) (lf 1044949473161969744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 46731190509587) (lf 112163272900684) (lf 46731190509587) (lf 46731190509587)) (node (lf 8389140541) (lf 138549069316126) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 16912449614) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 140747555143702) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1134993977180651550) (lf 1302559) (lf 1302559)) (node (lf 127007083520135) (lf 7527055302971760164908) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040960235) (lf 137998105083916) (lf 16040960235) (lf 16040960235)) (lf 3195205))) (node (node (node (lf 738671712145571973) (lf 13087604880) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 7315234829) (lf 1144030863249358932) (lf 7315234829) (lf 7315234829)) (node (lf 7852433477) (lf 9150449850652492824628) (lf 7852433477) (lf 7852433477)) (node (lf 2023543) (lf 1130537657895387172) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 11543085091) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 819747501761806366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832804045) (lf 9150548936441364922432) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719085) (lf 1130534363923857512) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117110136348821) (lf 14228676692) (lf 117110136348821) (lf 117110136348821)) (node (lf 9298023808193998979228) (lf 954862088324022324) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906709733) (lf 9372062999808240975958) (lf 15906709733) (lf 15906709733)) (node (lf 3162391) (lf 1044949469739221048) (lf 3162391) (lf 3162391))) (node (node (lf 1581201) (lf 918828891647868972) (lf 1581201) (lf 1581201)) (node (lf 5302231115) (lf 9150449846254446313516) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 738675560569667598) (lf 139104127590573) (lf 139104127590573)) (lf 3211601))) (node (node (node (lf 1630343) (lf 139647641436227) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 810740302372831260) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 136351522422836) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672215) (lf 108862053597252) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 96216999387275) (lf 1135006070465912884) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737953558581) (lf 95668115193886) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523603999) (lf 1144026468960944204) (lf 8523603999) (lf 8523603999)) (node (lf 140204310388927) (lf 140754334613612) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10671546503) (lf 16644595832) (lf 10671546503) (lf 10671546503)) (node (lf 12819292335) (lf 1638568) (lf 12819292335) (lf 12819292335)) (node (lf 1908967) (lf 1130493675550572552) (lf 1908967) (lf 1908967)) (node (lf 3178789) (lf 1153035867104346182) (lf 3178789) (lf 3178789))) (node (node (lf 125905692598437) (lf 109963243552820) (lf 125905692598437) (lf 125905692598437)) (node (lf 130305886871693) (lf 123156845821996) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485231) (lf 85222083821588) (lf 140203773485231) (lf 140203773485231)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100067236446342) (lf 12886081600) (lf 100067236446342) (lf 100067236446342)) (node (lf 100948774286038799349235726) (lf 13423198254) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867093) (lf 137998776172566) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 110512261177481) (lf 107212987547678) (lf 110512261177481) (lf 110512261177481)) (node (lf 12148170899) (lf 864776895597117468) (lf 12148170899) (lf 12148170899)) (node (lf 1827037) (lf 9150593966940080570422) (lf 1827037) (lf 1827037)) (node (lf 8121147509) (lf 1044943975603830854) (lf 8121147509) (lf 8121147509))) (node (node (lf 936828446616682632) (lf 116561655005251) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2056383) (lf 10603839518) (lf 2056383) (lf 2056383)) (node (lf 942183) (lf 117661435084876) (lf 942183) (lf 942183)) (node (lf 1157563659344150720) (lf 1153035863212032012) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1286299) (lf 10470162460) (lf 1286299) (lf 1286299)) (node (lf 11953940565911115702338) (lf 1135024765116842070) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136904835670185) (lf 140747891343368) (lf 136904835670185) (lf 136904835670185)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 1135019265948090444) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 7084369478396991160372) (lf 14430150867) (lf 14430150867)) (node (lf 136905641205941) (lf 891802896575283236) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 42333143932939) (lf 112163273637964) (lf 42333143932939) (lf 42333143932939)) (node (lf 93091568025198314593337364) (lf 116558702215196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321741) (lf 9298077853035035983936) (lf 6510321741) (lf 6510321741)) (node (lf 136905708437736) (lf 1071971070926241872) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10182981059645083369476) (lf 1117004870861127756) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094009373) (lf 783720904437121068) (lf 4094009373) (lf 4094009373)) (node (lf 1089999768121016514) (lf 9371909876321398472788) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227913) (lf 140748494667812) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572064459407374) (lf 100066833596470) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1035945575395639430) (lf 7527082324569524437036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 1044920335097200652) (lf 16040943787) (lf 16040943787)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 13422952483) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 1117015862554853472) (lf 103915460010125) (lf 103915460010125)) (node (lf 134705007206549) (lf 109963243012148) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826975260727) (lf 16844881976) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6346382602072256233604) (lf 107214061289518) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424767508503) (lf 6715389548831227346974) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832738461) (lf 9150593972437638709312) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131228) (lf 1130538761970434152) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 30238650327059) (lf 1144030862041055299) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592287) (lf 1135006073419169844) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 138555109113976) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 1108015258624950328) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 1116987275252531244) (lf 303139) (lf 303139)) (node (lf 15772246155) (lf 13423181868) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598572) (lf 1130512367651176462) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3277145))) (node (node (node (lf 145136138895364) (lf 878300893853155356) (lf 145136138895364) (lf 145136138895364)) (node (lf 11745452175) (lf 11275567132) (lf 11745452175) (lf 11745452175)) (node (lf 1108007568553951430) (lf 900825490804703286) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775308983) (lf 127553751547972) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6420178585566483398790) (lf 963870381587324982) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1405158271937331252) (lf 810734799580200990) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14967038111) (lf 138551887888462) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099197104318) (lf 140753461534830) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14429642887) (lf 17046683683) (lf 14429642887) (lf 14429642887)) (node (lf 17114325167) (lf 963882481718313036) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 74775045636104) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 9076861048134287851600) (lf 3309861) (lf 3309861))) (node (node (lf 99517413499013) (lf 1116991673299042356) (lf 99517413499013) (lf 99517413499013)) (node (lf 990906280989769868) (lf 9298276000423524368428) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407344877742) (lf 936833944576983060) (lf 131407344877742) (lf 131407344877742)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 126456052433030) (lf 112163608985676) (lf 126456052433030) (lf 126456052433030)) (node (lf 184723389923404) (lf 1008901980485697582) (lf 184723389923404) (lf 184723389923404)) (node (lf 68727329169461) (lf 1044920335768289302) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 9150449837458353291292) (lf 16308920467) (lf 16308920467)) (node (lf 1810587) (lf 918844288031883328) (lf 1810587) (lf 1810587)) (node (lf 8121147449) (lf 1071965573368102982) (lf 8121147449) (lf 8121147449))) (node (node (lf 5570224147) (lf 123158725681248) (lf 5570224147) (lf 5570224147)) (node (lf 1400987) (lf 9150539910550412492830) (lf 1400987) (lf 1400987)) (node (lf 942147) (lf 139651667968076) (lf 942147) (lf 942147)) (node (lf 3219847) (lf 140747018371086) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 819742003264143390) (lf 1286173) (lf 1286173)) (node (lf 97926681115943859833552900) (lf 1135030262674980960) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9150634525732254580904) (lf 1130484879725854732) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1179726) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 9297978767246163886132) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 936838890701586468) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 95117487743115) (lf 117660831776854) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573461) (lf 9371954881531346681884) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369941) (lf 1135012667535769664) (lf 8389369941) (lf 8389369941)) (node (lf 1040507) (lf 1107999867945271376) (lf 1040507) (lf 1040507))) (node (node (lf 117110136283283) (lf 1597518) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559213) (lf 94569274916908) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 138552693194836) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 8707800041680603316260) (lf 3178765) (lf 3178765))) (node (node (lf 1302685) (lf 117659019640918) (lf 1302685) (lf 1302685)) (node (lf 128107132035209) (lf 9297969755648862617644) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478797) (lf 1071941932861472780) (lf 68726792478797) (lf 68726792478797)) (lf 3260743))) (node (node (node (lf 9597689991) (lf 116557896908867) (lf 9597689991) (lf 9597689991)) (node (lf 846771849111306380) (lf 1135043455203901560) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134154714497172) (lf 112162266251316) (lf 134154714497172) (lf 134154714497172)) (node (lf 113039213253971786519593014) (lf 138004279394360) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 7527046286980775231620) (lf 1135002771930857507) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 94568603549726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338135) (lf 139650862661696) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 1130534364192292972) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10256632915856606773254) (lf 1117010368419266646) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8523341879) (lf 12215189558) (lf 8523341879) (lf 8523341879)) (node (lf 7986815079) (lf 698134917183275016) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 140753998102584) (lf 3490077) (lf 3490077))) (node (node (lf 29140078338053) (lf 95667175931950) (lf 29140078338053) (lf 29140078338053)) (node (lf 59928551710789) (lf 963864884029276204) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413527748780) (lf 1062934733740933134) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3391835))) (node (node (node (lf 9731907719) (lf 954870333855924252) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664260750) (lf 7527046286976412385308) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553853078) (lf 105565330604086) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310323415) (lf 130852286480452) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 783713206245908614) (lf 105558351282211) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 516157) (lf 9297969747952281223198) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 1135023667752697940) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002305) (lf 140754334679156) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 118209782145171) (lf 1144050653250650179) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702584) (lf 117659019165774) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621361843598311524) (lf 936833943771676680) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326251) (lf 1153055660595642472) (lf 3326251) (lf 3326251))) (node (node (lf 1026915284316102788) (lf 109963377770550) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1062970472298815628) (lf 100067235512366) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1990771) (lf 1062934734143586324) (lf 1990771) (lf 1990771)) (lf 3178857))))) (node (node (node (node (node (lf 548869) (lf 3342697) (lf 548869) (lf 548869)) (node (lf 15503581353) (lf 1116992772810670134) (lf 15503581353) (lf 15503581353)) (node (lf 61028331806735) (lf 7896071250339426730030) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880275) (lf 1130537656821645332) (lf 16577880275) (lf 16577880275))) (node (node (lf 92918464454789) (lf 1116999920441557020) (lf 92918464454789) (lf 92918464454789)) (node (lf 20401618988) (lf 9297933718055750565916) (lf 20401618988) (lf 20401618988)) (node (lf 8120967253) (lf 112162400469046) (lf 8120967253) (lf 8120967253)) (node (lf 9372063017957968363702) (lf 135248185573444) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9731956873) (lf 13087801408) (lf 9731956873) (lf 9731956873)) (node (lf 1548467) (lf 9297978755151535980574) (lf 1548467) (lf 1548467)) (node (lf 17248821457) (lf 16644636792) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751809) (lf 140746615717896) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10134659209) (lf 783712106733486108) (lf 10134659209) (lf 10134659209)) (node (lf 614467) (lf 139649252048974) (lf 614467) (lf 614467)) (node (lf 197920146923620) (lf 1130533257969762312) (lf 197920146923620) (lf 197920146923620)) (node (lf 3195187) (lf 1153056760912593012) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597579) (lf 3342711) (lf 1597579) (lf 1597579)) (node (lf 127554691563656) (lf 136352864796792) (lf 127554691563656) (lf 127554691563656)) (node (lf 123159329734856) (lf 8265105211006091182126) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576213) (lf 1107970730551590934) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11476770955) (lf 107213927809068) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 1117002669220626460) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728715) (lf 1117002671636545600) (lf 1728715) (lf 1728715)) (node (lf 141303956300021) (lf 1130538759688732742) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 7748434236364146507923) (lf 138551888470140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575925) (lf 123155906297886) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 1117015860944044110) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1153035863748902932) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 954849992085504030) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736550504384708614) (lf 1144050656069271672) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 85221546852364) (lf 7315742795) (lf 7315742795)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 107212988088350) (lf 10000375941) (lf 10000375941)) (node (lf 3020201997) (lf 14228258900) (lf 3020201997) (lf 3020201997)) (node (lf 7852433491) (lf 7896071253637961613364) (lf 7852433491) (lf 7852433491)) (node (lf 9150688575524852891828) (lf 1130533259848810532) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 95117487743109) (lf 139651064332414) (lf 95117487743109) (lf 95117487743109)) (node (lf 1098981675319574692) (lf 9372080982320913285148) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101305045) (lf 9298113881832055013440) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 1062977065811017832) (lf 2072701) (lf 2072701))) (node (node (lf 14295408773) (lf 963886881576763476) (lf 14295408773) (lf 14295408773)) (node (lf 12684992669) (lf 11678318638) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 136353804124246) (lf 7852564549) (lf 7852564549)) (node (lf 3326223) (lf 9076861023945032040484) (lf 3326223) (lf 3326223))) (node (node (lf 1286289) (lf 810742500590780460) (lf 1286289) (lf 1286289)) (node (lf 1044949476249747592) (lf 900825490133614636) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 140747891376140) (lf 139104127639725) (lf 139104127639725)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 1597584) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763625100) (lf 6420178592157042720796) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7986667591) (lf 123157382692916) (lf 7986667591) (lf 7986667591)) (node (lf 136905775538391) (lf 135250333057080) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9961448981879698046982) (lf 12080144436) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16577454263) (lf 7822203200455068467230) (lf 16577454263) (lf 16577454263)) (node (lf 6376054815) (lf 954875284611039308) (lf 6376054815) (lf 6376054815)) (node (lf 141304358953199) (lf 1108015258960576620) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (node (lf 12953575599) (lf 13423149134) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 1130484879457419272) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 1108015258624950340) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414894044026257412) (lf 1144009972528431150) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551661581) (lf 117659287601196) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503516619794991923246) (lf 738675560972320788) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3162479) (lf 155659) (lf 155659)) (node (lf 12282355847) (lf 918839886764146752) (lf 12282355847) (lf 12282355847)) (node (lf 61029271330887) (lf 918844286823923758) (lf 61029271330887) (lf 61029271330887)) (node (lf 2007157) (lf 738675561106538518) (lf 2007157) (lf 2007157))) (node (node (lf 110512261111941) (lf 864777994370547742) (lf 110512261111941) (lf 110512261111941)) (node (lf 7717953587) (lf 100066027552796) (lf 7717953587) (lf 7717953587)) (node (lf 778333) (lf 9150539923744552026166) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 17181925444) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 114908697043081) (lf 112163608428579) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564851) (lf 13423067166) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 13690847308) (lf 942181) (lf 942181)) (node (lf 9482770506747171569856) (lf 7674584201973245181964) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1269787) (lf 918820095554846748) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 1144030864859971668) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 1130537656016338952) (lf 136904835899593) (lf 136904835899593)) (lf 3211577))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 954875280852942924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329702032) (lf 136351119769646) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104933028053) (lf 137999715598372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7453250302387237781643) (lf 107214464679988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 9298077833243826683932) (lf 64324987297813) (lf 64324987297813)) (node (lf 1663131) (lf 7896125303430559924288) (lf 1663131) (lf 1663131)) (node (lf 1153058410315284712) (lf 1130531063778312272) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29139004465157) (lf 954875284275494988) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094074925) (lf 139648580960286) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 17046683726) (lf 1990891) (lf 1990891)) (node (lf 3383707) (lf 1153035863883120662) (lf 3383707) (lf 3383707))) (node (node (lf 10551960965571011592206) (lf 1144001176435408926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 127008023044231) (lf 95669054717996) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726091) (lf 891797947766325260) (lf 15906726091) (lf 15906726091)) (lf 3227973))) (node (node (node (lf 1105927) (lf 94567664214060) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 14362476630) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704818709) (lf 9298023803242437673012) (lf 5704818709) (lf 5704818709)) (node (lf 69827109511255) (lf 140748495478820) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112710479093893) (lf 13087637548) (lf 112710479093893) (lf 112710479093893)) (node (lf 1098981675319459988) (lf 963862689837924382) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16980353237) (lf 9298122889031309770816) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719069) (lf 1099005862830047336) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 117110136283269) (lf 1117009263874179139) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 1008905283852566580) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 136354475212896) (lf 16443580645) (lf 16443580645)) (node (lf 3211543) (lf 1098992666072973368) (lf 3211543) (lf 3211543))) (node (node (lf 1843345) (lf 94567664304172) (lf 1843345) (lf 1843345)) (node (lf 99740291179273090748661770) (lf 9298023798844391161900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307497500845) (lf 85221681070094) (lf 130307497500845) (lf 130307497500845)) (lf 3244369))) (node (node (node (lf 1122313) (lf 139651064135806) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 819747501627588636) (lf 7449600047) (lf 7449600047)) (node (lf 135804116164807) (lf 138550545711156) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672183) (lf 138001997414468) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 96216999387271) (lf 1144013269854871604) (lf 96216999387271) (lf 96216999387271)) (node (lf 66524279136309) (lf 9371729702649489375262) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101321431) (lf 116561655005262) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106334) (lf 1099009161364930670) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12282224791) (lf 16912449571) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 136352864993400) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 85221278416904) (lf 16577847527) (lf 16577847527)) (node (lf 3195173) (lf 9076861042636729712710) (lf 3195173) (lf 3195173))) (node (node (lf 99517145063557) (lf 918833289694380084) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306960662733) (lf 136350985551916) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203773452463) (lf 137998641954836) (lf 140203773452463) (lf 140203773452463)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 126456052433064) (lf 1116998270368809024) (lf 126456052433064) (lf 126456052433064)) (node (lf 100949364644900102929465358) (lf 1135017068938100782) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867061) (lf 1130512368188047382) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13490266249) (lf 954870333990141982) (lf 13490266249) (lf 13490266249)) (node (lf 16308936883) (lf 7822284264148849655836) (lf 16308936883) (lf 16308936883)) (node (lf 1810643) (lf 136351656640566) (lf 1810643) (lf 1810643)) (node (lf 66528440393785) (lf 1130531063107223622) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1204243) (lf 116561655914580) (lf 1204243) (lf 1204243)) (node (lf 1466539) (lf 1144001175227056158) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 123158993305676) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 9076861010750892507148) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 1116978479159509020) (lf 1302683) (lf 1302683)) (node (lf 11953868503918561476612) (lf 1144031964371599446) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1117020816129425608) (lf 140754333794312) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 1144026465202847820) (lf 11745452171) (lf 11745452171)) (node (lf 16309199059) (lf 900819993112264756) (lf 16309199059) (lf 16309199059)) (node (lf 136905641074869) (lf 1130512369127571492) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 42333143932933) (lf 13087604814) (lf 42333143932933) (lf 42333143932933)) (node (lf 93091568025196665124454420) (lf 9298113862040845713436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8389402717) (lf 954868679756595264) (lf 8389402717) (lf 8389402717)) (node (lf 140754200477928) (lf 1130534362313244752) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537312403) (lf 1144026468625399884) (lf 10537312403) (lf 10537312403)) (node (lf 8389107757) (lf 810742502201393196) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 123159530176596) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 936838887815807012) (lf 3260681) (lf 3260681))) (node (node (lf 10671546511) (lf 13423149200) (lf 10671546511) (lf 10671546511)) (node (lf 128107132035271) (lf 7822230229749414133804) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 1130531059214909452) (lf 15772246187) (lf 15772246187)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 13423370384) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884133) (lf 16644178040) (lf 130304812884133) (lf 130304812884133)) (node (lf 134155184283858) (lf 963880283500363828) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826975162423) (lf 108862053597240) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7526974222789667537028) (lf 1008901980485435427) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633258007) (lf 7527046288075924013086) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353181) (lf 9371954901322555981888) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131196) (lf 140753058881640) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 47830836371475) (lf 14362001443) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523358271) (lf 1144013272673927220) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 139654620758136) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 140753326932024) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 1135001673762045996) (lf 352291) (lf 352291)) (node (lf 1053954476615417994) (lf 918828887218683948) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 936833944174329870) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3293529))) (node (node (node (lf 145136138895364) (lf 878301993364799516) (lf 145136138895364) (lf 145136138895364)) (node (lf 131403384971407) (lf 1116985077034582044) (lf 131403384971407) (lf 131403384971407)) (node (lf 999917328870719638) (lf 7822284278442500816950) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310421719) (lf 138004279394372) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 711647915559436422) (lf 1135007169977434147) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1405189058262908980) (lf 7822230222052832739358) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 17114587295) (lf 963886881912307796) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 1108019659154571380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14429905047) (lf 17046683715) (lf 14429905047) (lf 14429905047)) (node (lf 17114325151) (lf 13691584588) (lf 17114325151) (lf 17114325151)) (node (lf 2023655) (lf 137997836648456) (lf 2023655) (lf 2023655)) (node (lf 3326245) (lf 1153051260938453072) (lf 3326245) (lf 3326245))) (node (node (lf 125906229502117) (lf 1135006071808557108) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062963875027697804) (lf 98967723868206) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139654017663150) (lf 1130517865612050452) (lf 139654017663150) (lf 139654017663150)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 11342749833) (lf 13422952526) (lf 11342749833) (lf 11342749833)) (node (lf 184724396580942) (lf 11677581358) (lf 184724396580942) (lf 184724396580942)) (node (lf 112434528969722038816768052) (lf 1130531059885998102) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 2885804043) (lf 1116999920575774750) (lf 2885804043) (lf 2885804043)) (node (lf 1089971177462849682) (lf 9298023790048298139676) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1827027) (lf 109964048318528) (lf 1827027) (lf 1827027)) (node (lf 8121131113) (lf 1130534361642156102) (lf 8121131113) (lf 8121131113))) (node (node (lf 10134659219) (lf 1638435) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 9298113863140357341214) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 14227767374) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 9076861011850404134926) (lf 3227907) (lf 3227907))) (node (node (lf 10478164980977407000588) (lf 864777999537930270) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 16644374648) (lf 1630279) (lf 1630279)) (node (lf 1117020816129196200) (lf 698140415009931276) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 3020251173) (lf 136349106503758) (lf 3020251173) (lf 3020251173)) (node (lf 16309182611) (lf 9371765743541136310324) (lf 16309182611) (lf 16309182611)) (node (lf 134705544077493) (lf 1130517866685792292) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 112709673787531) (lf 123158389915744) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702859460773) (lf 136349911810076) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241820701) (lf 1144019866924728384) (lf 6241820701) (lf 6241820701)) (node (lf 2072827) (lf 1130538760359821392) (lf 2072827) (lf 2072827))) (node (node (lf 10537312389) (lf 136352529055822) (lf 10537312389) (lf 10537312389)) (node (lf 16980123837) (lf 954857690277511212) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 139652204838996) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 8781587017975575740452) (lf 3195149) (lf 3195149))) (node (node (lf 1302673) (lf 1376400) (lf 1302673) (lf 1302673)) (node (lf 127557309112518) (lf 900819992575393836) (lf 127557309112518) (lf 127557309112518)) (node (lf 68726792233005) (lf 1130534357749841932) (lf 68726792233005) (lf 68726792233005)) (lf 3293511))) (node (node (node (lf 1122439) (lf 116561319952468) (lf 1122439) (lf 1122439)) (node (lf 1062952877763674276) (lf 1144050654458658936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098999269653364884) (lf 12080234548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113039213253971786519461942) (lf 129752774836280) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 7527046286980976582788) (lf 819754092724666420) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12282388631) (lf 9150359766565317345310) (lf 12282388631) (lf 12282388631)) (node (lf 6510338127) (lf 9298276011418640646208) (lf 6510338127) (lf 6510338127)) (node (lf 2089087) (lf 1099008061853302892) (lf 2089087) (lf 2089087))) (node (node (lf 10256777031044682629126) (lf 1135024766928781398) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228243487) (lf 1135007172930797622) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 1130480481410842632) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 140750776483908) (lf 3522845) (lf 3522845))) (node (node (lf 55528894341157) (lf 954858788178526254) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162629) (lf 11543363628) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1071941932995690510) (lf 1957999) (lf 1957999)) (lf 3440987))) (node (node (node (lf 110510650499207) (lf 963877533110681628) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362461229) (lf 7822194192156302082076) (lf 4362461229) (lf 4362461229)) (node (lf 9076798001593970114710) (lf 9150449851752004452406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323383) (lf 138004682096708) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 783713206178758790) (lf 105558351306816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 499763) (lf 9371756724247253647390) (lf 499763) (lf 499763)) (node (lf 15101321425) (lf 14362935382) (lf 15101321425) (lf 15101321425)) (node (lf 141304358969569) (lf 140753998405750) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 100615985488007) (lf 1144052852273938467) (lf 100615985488007) (lf 100615985488007)) (node (lf 17248559295) (lf 123156577386574) (lf 17248559295) (lf 17248559295)) (node (lf 1621361843598311524) (lf 1130517864806744072) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178801) (lf 1153056760107286632) (lf 3178801) (lf 3178801))) (node (node (lf 1026919682362613892) (lf 918834389206007862) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 61028331806795) (lf 900825490267832366) (lf 61028331806795) (lf 61028331806795)) (node (lf 7986913395) (lf 1130533258775068692) (lf 7986913395) (lf 7986913395)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p32907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cfc3738599040603f2864c3850d1642242318f3f0ac60e9a833cf3900aa3d0c83390c6888b111479e4aa784f63cfa222cf3900aa3ccc03c873b0f3a1f048638f430e6220ac3a687390fce1e143c987d90ada01bc2228f1921923cac174821d04d22a9c0818283049a3c3a864cf19218e3d0c1c28e3908d20e9c1d184890916158c26f84b31e7e09ec84782d105f2058c1bd872f0365111679c805500f21ccc41687ad070a11147958f37006642f61cd844f2179431e1c2856508ce0e9a553c3c1218a289a222cf3900aa01e439d879d0fb21f04399882d0f5a0e140378e3d1c7211a485583a30912122c7a18411081612cc79b83c100660e6485a8445089e0f9c7a084931e423c3c35487db034a20ec5538755033d43163558f44a18714e42c150c1874a42fe82d87fca17b061479050bb8d9a42e62ea90b78a5e190285ac3830a8e11341cd447d8dce3d1223dc47b093e11f2859c06d200942c621a8478a15f062c79050ad889e0e6a855c56508da0e9a854d09900aa429e4028077214b1f9c39c50a380ae027400a403b83aa00ea850c641052e17723a2c8210e89427e40a8750a13b019c1d842cf83de053c165c2cf060e0b2a84dc1930d7a13841b186e31f2e06c27f3c06d1fcd313e0b884f508f1192e3258c4f066e2ec2325c32d064e0ca45de46458cde407a2eec64b0a4a19122ecc5dd0a46176284cc55f0b05425e3538f449ee3029406a4f4f8c06190a7a6c36f06e60872127cf4f049e3d3c7a6424f8d463dc20f1c1d5006e093c0f14f4f8d4a1a7c7a750958c06422206cc0a501b1424e36086bf0e1d424625183228d1b180c32346898d1214ac346508f8aee0872846c3671ff508ce07c8233014a09923cdc3030f521e6a845c2dd107e1e36414878ca11315bc3738686a10f097c133823301ad4216343868505d211da841c0a501ad42060cd819501ad41fe21b860ca0fb029407b507b846600a283cc3a520cf419c03c507780aa41aa1d2c38507491dce3b9881f902a207a83ac293064541ce185831d04b941c62b98534a0df01d43b7c76f20db20b4399480190021e0e4108782a0d70e141d2906980ea419e3db882b0e6140660109018a0cb14d436186070961418e2b38598a0c300543b6882b0e2d079e0ea8fdd03cd417e195837ca0bb0e0c1cc43a1870a0e8282dc82b0f6d416624e84af07e9415e0ea81e2a0ab0e0c29e8398a0a71d043b850518bea08c4191403b855214fc01d81e4a09f14f42c1504d846202ac07a504b8c7a1b62824c17109ea06ea06fc4f706ee1bd206dc0db0032037a823c4cd07e9411636084f30d021bca821c19306be03940d950418c72189c29a503f866e16fc365503d8fda1fbc3d2503b8d7e133c31786dca0730dac37a5037832211440d046db89a61b6a81ac6bf0db21b6c30185530a691c7600a871d0e3540ce2d983d6a05701ac81550318d821994379849f0c1940be27e86e5205b20e43f4502b871611cc2ba83b4a0530dd437b50278aa208842cd502580f612248068736a047156c2c250218a7e078a80fc3710de1407627d81d2a03702ac13a80f4a033009407b501785360c8a3ead0130f1d1c8e39187d5091137861c5817707691bde36086f68f2320543c84749886a12c2005c00b00021d22407c82b101d377e6f08ddf0961405680987fe8f671f9c3d94749826a1d242445013905a1dba808c3b7201f15ac805477782420c8a393c7270eed02be0cd80aea01b20543ea4fdf815a03da631c2ad18c51d867ef8760a0170e2c1d8500587164012804c2bb0aae1814324500183d600a2420d0010ec11d9e2ef827c8e531ca43b3472f8e5e1d823e4c8410f91401e360821d0ae615dc37b50058af20ec2801c5770435400641d87e89fff04ec0a380289ffb14bc3214ffb846209f27fcc4cd08b11f1e26f84b9082a1cbc3e34ff787160ed27facfe109f93fce1c5857907693fc62bc821c8993132421083f49fdf1ebc3a0c8210e813fb641d87c68e9720543a5480b9042202a7e9c6030c811d267e987489fd71afc36d4fe9905a1eb27f3c57904353f963ab87ea8e531ca43e4472f8e5e3f8e3f484fc9fc320c43f54fdf907620ba7eec7b30fce1dd27edc4d307f53f6619e8fb69faf16541e44fd589121eb47e9c82d0fa53f463c588290eb13f3e2ca86b68de31b043784fcd8f5a20b43ff4fcb832e066c07b4fc986ae0d845ff4fc78c2e0ccc3644fc58462173c0f6825e8b431484343459f8b3e14842d04fc38a5614bc2f84fc18a42148c2f84fbf8e5620d27dec0b10b763eda7ddc839105d3ee64188fb386623eca7dbc23104c53ed635f83490ba21b722fbc6bb0bed3ece35d84c50c2e1b222fcc3510bf13ec63d3837c9f5f1e843abc8330ead3eb60f4834104b91e2641987889f570e341c784b09f53215c0144fa78252183c22d4fa585263e8e118834106451fce0c884c503411e9e41887a08bf30a2c16e45f7898a1b2207ec5f70a5217e207dc0fb003e03f2396c72d0f4d1c6638c87f30a3d210640c88409f430dd41b3870c9f3f047c0144f9d886a116a418c83310613e6e3cf8f9990761d827cbc8430ed31fbc3b44839907620e27cac0b104c53e4e1a0825e8ebb20e441d879e8e571cac3ae4f9193aa02e45194f8f832212e419581a09f1b064c271835503613e2e68c841b1a553e262dc831d0961) (ReplayFast.packedGroup 6 0x1a12001c05f00051eb62a682528b3b158c20983a4800701a4001447d8a5e17d2001cf3908fa3cac7818f3300063d0c86287f48a333c847998f4105960ab42298b4c88fb3cac7818385009e01e439d82050f3a1f048558f4308d20e9c2b18f3f08fa03f2001c2d500050ec61c583b088c33cdc790844f1e663d04165845d18c500460088f031e7611841c5856b07630eec1d8446180223c0c79d859d0312146222ec45d092e1182287c44f007a12243e987d7105a1f9c3d688250736143c3304a23892a11d228cc5191e723cac2348f370b12165402d869104360b448578119089e058424487530f3a1f6228cc56d0446086c7958f3908d21c6c5118f2b0ada088c10d82d10a311c6e33a847a8a33016c1c2818b021a041c7908f0f1e3211a408c803502c21d3c3a8882d102a1c6c3de90a30a320e9a2cecf3b00223c0c7998f3d0a6e088c2ce90251c7d42de1d287bb81d21d143dd50258d3a419c7a1459d8b3a3cca79ed0251e7941b629185f4a0cf15a42cc50259e72088c02d83850ada086c79b82d108d238ec8574f3d83123caa2cecf3d16de3d0c35185691e82153c2ce4fa188d20e9a7cfc5250d093cf634e8b6e9c7f024c4e04e3b807a113c08c839b02c238e63d5881d90561d323dfc2d50cc1096e3df825b0cc1206e2d285c28feb0f042cf47df82320582374c0471f3d1b4e0db80f68da314b401446638f5a20b408e446f88de12c203dc1a5008e035a008cf3b00f6004232ec56d0b311446415873100f101ee03d8f451e6e1ab42a38f4088ab17c41dac6650a690e6602a90c680f714dc33184550ad60e6479980790e721f9c3c9873b0f3a209c7a1869d1c7e38ec2cc8f370a8e3d0428882d11fe23d14019838b00f6110c1da90248a23143c285865d05f21b7c1bc8f450d9a1c321ccc0790e721f9c3c28733105a1eb429b866308aa15ac1c58e3f1c763cdc01985471e82180c29a85ad0b5e16c4288865f1fe20e64343826908de11c41ba82850dea12c41bc826f0d9a131c38a465f85c20b9c19145118a6e144436986430c820d0422185d907b20e5a22ac65f0a6e1152331cf3d0a863cda32fc56920cd000e2b28002876b118c1da46018f3a209a2f2c82d0fea147a12dc7e7104904763998072800701541c28469074e1edc3de882b102a1cc43a8807300060582053c02501b9004679d8011014e047403c8733105a1eb479b80331e8a0e0c1cd844d0d5a3d0208ecf3300f21ccc41687ad023a3d0c34e856b0a9a38fc71d85e505a23fc410d8f37070600cc85a839b1e82110c03d8f4484a716b42eb407b888a42ec366825b04a642847d0832280f301e4000807a8bcb1ccc39c882d0fce1eb43c982f7054217941c18f368bcb3cdc01990b507363d042218f450d9a177208ecf33023a0004029807b1e561ccc23982e9105a1eb41cc411d8a9a01e4399873b105a1e743d687d90bca04741cc84630912110c79b8033216a3d041378f44823b01e439c87e70f261ccc41687ad05a20bdc1508f37070604722f2c54d0d463d147a0826f08863cdc1c18033073516de2d685f4814f3cec2db8f3900aa01e439d879d0f82431c05345b79e7615b4008854d08ab01bc1e08596888b42ec36682311f5a1772160d0b70ba509be30186cd0c81004679d80110889029e8628f4280233ccc79e80111fe2029c1378f2b1e6e00cc03d8733105a1eb41c190bc857b1d5c3b1426f80223f9c7f8856b071638fc71d805300f21ccc39d8739105a1e743f387ad0fb21e147a2826f05aa3d0c355839908c6122424584fb2016164c79b83830066047485a844f21923d0479083790c060b0415e87130a6a1ba4225c23906450e662b5868b0c06112a137c0111fce014c03c87390fce1cc4415874d0f261ccc41687ad05ee0a8413785952165029e134856b0d221a743518f431e82180c34584731e56014c03c87330e7220b43f38f370f5a1e141c18033050a0e6c1788487140a073c649401187160b4400884551e560b7c1728f370066029c03d81a7a0da1eb2053ce3f1c760e0c019839b0732113c03d844307ce3c8439c8f0f023e1f9c023879300520bdc05382a10646069c0a8445585a2014c03c87330e761ce4398882d0f3a1f9c41587ad0fb2209c3c9874d05f20bdc150826f08aa3d0c23584890916058c25984e306aa16dc7a245158cc6145432f45b79c7a1ab47a085ff0cc2197c2b0902e88ab1aa4225cf411e6e0f7601990b484df014c79b838300660e6c1cc811d0886113c1f38f431e423c3c235804702c2045c0d28150823b00cc1cd90b508863d042a7868c80230b442b5838b0d221a743518f451e863d0417482e105ce153c3018f2b0a6a014c03c87330e761cc4416879d10561fd43d688170e9a004428b811d02c2432c0198f36823b180c71f8e3b02323c842258ff708de11c425885b706460b0436886428023168c7a18f410c06153c7a2856b1c7e38ec7fb846308de11c40b181610022000c08c811d02363c8422584b10b663cfc0098e3d0a3e180440d881d106620a441e87df07ba179c2f2826f09da1b8a225c4550d9e19021eece3d1c7213ac79b839b0732112c1ee8492a197120c1cd8f36888b111479d50c98ada08741348284888b3ce42228f330d2201541c2869d0d4601e47a28f431e821cec2b4854f0c061e743e090c905d23cac23483a70ac6)) (q (ReplayFast.packedGroup 6 0x11a423d89bc9093438c798818b1e52046401a818b1e523d540418097011a027402b8ee91dca213c7a3884921d23dea424c6a51096409c4248716a1d315b42a890e7843608640ff8fa103f9438e87190cca1cb0c4413150e39e62046404e80571eaa213c7a3904b808a087c825484f806a02c40ed81d5048e0aa4130884f20c341840f050e18a2a11a4391c7230f79437e01e8383023220543e950cd83163ca21fec1891e610fde1fb849907f920a6373882894ab00f48664a5194a229542408a48a1bb09ec2b9821c903309ec40c4f899f1220b221fc68f087e1824093451580b6145286dc6210a6943662ff90b50cc21f743d8450f813a0f8428747bb80b2167413887baa1af0a6c79f50d5847214d27e6cfcd0b0d42e682d90b8a1a709c44ee50d19f9a15f2817d02f10593fbe2a1809d0072093405d8fef20b9433e2b3854d0b3143362278396a1971ab47a250c986e20c8a862cfc30d1d42f62b88ff6a1771e5c3aa50b98ffa20ca287c0e90a1e0e5a857c13d024d42b629d86a10b0520b601c882ca157151c1cd509d8f22005238fc71f01d1425e3528586a10b113c41d507f8446412e02f8098a09315a435487c0a08b28140ad8a4ea08715cc10d80290532049a3a2c50b20b91c7e3a2871ea07f133481cc459094e0fd281bc44f144140ce2348cf0a05f1f3c3d750278ffa161e2c3850b0b09408604e871ca0371ff42be4ff18ad2166a7e3c4f703753ed61e980ae9c6f38d471b84b09f4b0f8482e4f899f9a20ca41dc8330a7a00f43ff8fe9073520ce29e8580905b0f8482a482b8d72180c35b48299f86122a411c2d10d1d20862038c1e903315cc10c48158e9600523fdc579076511162a984448ff312e481b47f78aee42123f7c5390b011fb63628f888fcf0e1485547e583aa40823f1c6bb207d1f8635f904a834306440d041b3832606ca0f0c1d503c107960ea81e4834706440d1419f8322067a1cac38307290e5e1c18396873b0e0c1ce45f985da17e20dac193036906c60c981b0835f064c0d743a7870a0e9a371c6bd0dc51b8635e86e08f531aec7e346c98d761b221d1c38507451b2e35d86ca8dcb1af4372426f8d4e09ba3b5c7a90ed51d7e3d4875e8f0f1fbc3c3479d8fde1fb2390c79d0e411d1e3ce87468e771e7439d47258fce1c923ebc7e70fad1f1640c87c48f1720a43c5477d90661df23bdc8330ef51e5e41d87968fbb2054411422f904208ba3e7c8210f9d0a4641682908ef320b43bc473f905a1cfa1e7c82b079d1c5e41587168a3f1fec28f47db8ff2147a3e1c7f70a3d124e3f284928f331f8424947978fb6124a3c3c7e309251df63ee8492879f1f0c1e743038f320c0a3bdc79706050a463c38290845f1dec11747798ef208ba390c77d045d005639080148e3f1c7c00a47178e2e0052392c72500293d1636685532171167602c859c9e870e2c84e4f3f8d8641fa0f1c54503c53ce60cb90489e6f0e3481946db8d7e1b6a799c4eb20853cae36090389e4315b48134f1980ca406a093c199024d1836361860c8ddf1b0437746f38d821bca37ac6c10de90f5e1c683d6835706540d545b98d8a16e236cc6bf0db11b5e35f86d68dab1afc36a43b387160eca220c38f088106ee0cb81ba8dbb1afc36e45f7867217da71ec0691c79318e2ba8c629c770dc482240df8d82037a553c06d1fe11ede2698fb48f5710d423a400382c60624001451982ce00a2287c7430f55143628685e684cf1c4c31787108007058c02f8f2b0006016c79c857920163cac001805b1e72058c79b80571e3215e4799805f012e38ec553821884c3098418482668007000c0b18fa50f6d1186030900a8007000c79987b71e561a940b180971fce3cdc16883831e8a38ec79f84610a1e3cdc0b186a70316117428c44618f6e058c79b83831fce0b440018f331e561a94230850f9e861574235850f215d38ee00186a502c6156c78190ae88c3000c79986a51e561edc7f382d11e6e14f47a2838302c6062c79084611c76180c231848aa04700f43a650038ae2402a7d2c06120093e861b68fa48f6f058c0c587b69447125c511448b8ade122a3e8c4f320511ede79c80031e661a94790855f070a3e847958469074e1edc41587d10912113c79b4fa18312058a781c03d209e3f343a647538cc2180630087529c7b0ba48014b6fa17e1602403c3c920151d361c1853d21591ce601980768a2b0e147d0439b87060e6a245c6e70d090dee03482e9211d09be2a9826e82c73c0c5b78463212e3ce4001857b044e3f9c799816302ee3caa0b1c463212e3ce47f3807905a2014c00186a508c638f439d87390e621e743f3882b0fb2201c41387930e9a1224245902305f2058c259837b09c614548178f430cea1a045d3509780060e142af805508e20e9a7a0c02f00ed2dbe71f8f031e72000c2bd83c71e66089c3528b6f16d611a42338f2b1e860614790802f215214ec84b8f40a147019c7fb50258a7a3cf62ad85809e7716b4787c6e70be138fe0368ff28a2316b436685d288e314443db446f88e211ba631c38b00d611cc1d94825899a116a007c00f01d1145628a82f906ae206e270902e901320b4404474390561d0a3cac24d0a860f9c40d475190761e5418140118ea2205439b4003802201b400147f58b2214d2001c01100063cea3e9c119089e00f409a47c18c06) (ReplayFast.packedGroup 6 0x20c43d447c98dca1f2420b512b862e097a894c43508ad449e25e86150d91449630a85f69f773eec36451238f0e210a890c36704f9447e32c86e2a23b0d7488dc6510dc511862ba8460a2330f5c258511784ba445611a85d2a227154c32191118a5e174a886c1530c9a0baa7eacbaf0bc62fca7b7c55103f53d9e5ef8d0f01722ac27a3cb8101ca2d1a798c54b21e13c5e227803d1faa0e6a786c5511bc301140fe47d58a260aac3ea48a58a9e43f21ddd10f21dd06a601f85131fba42d208fc04702a206540d484b080e301c40328f6707763c340198de100e222947a3854b0f323c5c052810300e2047c13d80f8914b2294110910c9bc3047c452856700e20eec786804f00a601547988f6f04f637845534f7b8866161a090c121053d22964528f7aa1bb019486e510f881e1dd2886c11f103201c287ec5670d5a1662874c4f10de542ae03390029f0700bc7a081a70e993d5622990aa9e9b01e43988f29a0b6145240cc06510313c7e39d807888fb14ac23e41e1805e15fa053c2a903c101c67b383bb1e1a3c7c02880711f060eec7868033221e1ccc7f490b480e322947bd8f1f21d208847a3807107763c340198f1f00a222947bd80730e663fa480990e904423d1c2a5905d07b23d548788f1720ae08f41548f29014e011c00f8f4ca1d3047c2a790fc9dd308840ff40a7914a3dec7748ee5014e152c87440a785420eec78680331e3e01444528f7b00e61ccc8098fe91dd23b941cd905d08860f642bf8f29008e3e147a39057047a06940538150a203181414f407187763c34028803100e21ccc80981e50a963d9a87ed10120c522961dd8f0d00f242944524f818096155c16181fe9eeb14fc8784f3781523cda7a6c1a501b93b9e3c182828b6b157c018853f050908ee2da823a9dc714bc291864696df14fc2ad884921e1212e016858580a201d208fcb6f214a20147c0811f1ef6156c425858496df0eec03c8f0c8f3301dc399901321e11b4e1ec905c89771604219c805081f429403c44098a7a0a16853858082bb156c2018b6e823f3d9c7c0811f1ede158c1dd8f0d00aa0a147718ee7006641dc03a8409081e100c39987311eea3fa4809905b103a0e9c0ae8f470a9643c41f5c39b20ba12ec21983eb0f8a1e620aec0650ada0eec78680551dd23b947c282210032012c10d8f2905a21b4c798811902ba06b4374c10b01ed1b4e0328ee91dca3e1400c810b0da5047e1428f8107763c347748ee500ce43fc7ba811f0002014c79880790e663fa47b386e91e8e3e14024804b1e2e43f479446e9a1fe3dd4033838b1f4a3d3478b8f29014a1ba2884c2470505047e7c083bb1e1a047c794802f00e21ccc7f4828521fe3dd40338ee91dca3d9c87e8f171e9a43a67a380491f093d361dd8f0d005e17a62a5857e823f0eec78685e9050a43fc7ba806707160eec78680750e661cd47f4878321d23c5c05280471e9a00a408f8f30a1d343a40258f471f4a3d9a874cee91dca3d9c7d28f471f0b08848744f4d82a60a14033856b071602940238f85043a00a414c82eb1e9a03fa7c2c047050a09a4141823d0bd706940818f70850b3c7c7aa83bb1e1a0a142f4c0331ecd0a161dd8f0d1f02014488787330e62404c82d856d0b3a3dbc1428f211f0a3d1c20f8f830a270aac884441f8a9e1ab42cb428587763c34028910f0e623e04138910d0e6a1f3c3c1880f0e663fa41db8f751ece42d420f82851f0613ec1bc8f850d5a144c36f87128a2717a428985eaa21b3e04203910d076e3dd2887c3bb00e23c32886cf8108263dbc036900ea217152c82e50ff8ad643fa884c54903c93e962a58fa4a20f0524164510587a216e2881c29305d51f563ea82f6a2031ab47c250fd87763c3483590fd1edd43fe1db8f42a1fb40447ba83e114a943ee03490e8a1f315e410c506b8ac60154016840320d543d602890f4a1ef1cec03950f5a0d21672879c73d01752dbe5b783a4a1e300dc1239056a1df00f415481e4a1db155c0ff5015807e079480a909887fb0a4c1b682ea87770ff404983baa1d70a0c4008586a1c7125423c43fd87fa2db2866c3411f6d42fe06583f6a0ff05247ce506182d6049a1fec3fd043e3d1a51dc55103f92296402858710971a947aa4849a0261ffc2c043fd8776041c1fe83bb021a3c7c02b81d503b60eec78b8261006e091c04e818b1e5204640488f5505522294830478f807e152c2bf82a90f6a1c9c0f2457f889e0e6a1ddc18910923c5c020857f1ede1e3c7bd83bb20fd1e3e7aa86a51ece161c3ff8fe9147515fe798857f1e3e015c4248f1700820e7c234847b1096017c83f80991ef6087c2af8f551e8e0e9c352853f0f1d212e79884691e3e015c4258f7b0abe0e9c3dc8fe91ece28ee81190cc90973cc42348f1f077a3dd42028a3a8aff01744248f17008215fc052884b1ede0e2c2bc8fe7005208641b6884f85320baa425c57f1e620e7c234847b17211e3e85f90988aff3d542bf86a521c515fe10f857f0f1e404c871884f1e8d15fe7a3884b05a215fc871c2231ef515fe7a3805d0a7e43747c0855b0afe1ffc809884f80764332425c2f705524332424c8491e3e212c427821f01623d1c13082471395409e2a590571fba0e6a427c05d016202640228f4704c2091c59c484b8162212c7b783b91ece3dd41fb83e11461212e7988097073e))) (q (q (ReplayFast.packedGroup 6 0x10240258dab2372366c7fb9197089e3442204c009050a00ac8d78da30a8a1e543b887750f0642941418269238210223c2c009050a00ac02a80750e663fa480987851b4615143ca478580961e123cad1af20ae368a004c30b063a098c0048bb7095e12741fd8f67236609343ca8dd09ecf1fb473a884b214a20142c38f3d8d4a394a5dbd1b9095e12741fc830b063a098c2c2c24d17b500261428585176e00ac2a290f10ee21d041268799001246e405d4bb78b0a15148788775214a0a1c142802b0336065c80887991096015459a8dd294fb065453e849d0956431a59dc61d026638122c2c24d050e0a14185831d04c612bc24e83190b0a2edc02585511ede0fec1648b3b21fa0f9c7454bb79032373404e8bb68b0b0a1c11085851dcf066c0cb8b3584f603fa2c2c24d050a00ac6e6809d166a00ac2c24bb7849a00ac03c8b358e661cfc05d83e71c611fb61f38fee8f2b0f9c5ed45fd88a60abc5db4287863a0a1c13482850616098c2fe802b0fda1e546ae80451b5646bc6d1854316692ed680987808f2b093414187811012404c3ca81e3175b35cc0228e308fdb12bc24e8dbd1b1209341fd8e7d07ce47122fec28704d21fb42fe4b35a0ae214677387708fdb0a1c142804b04d201e439987351fd21e0c141824d0f0b36ac6cd854303c117f68d78283081e1e12143c851166a0a1c6b58285176a46bc0cd819700f21cd43c191c901fe3732143c5fd050a21445da85a5235e15140f187711016170c1f187832392170414383d9235e066c0cb87ed01fe375a3f6c30b063a098c1bc86c7032a12941898f671faa1bdc80386f50cde141c38a45fd966a0c2c18e8263050a21445da91af093a129425784ab0fda35742d28da30a8a00ac82b87711016170c80987ff0eea42943b681d5003a0c2c18c8f3d1b6a15b46d38dab23720e0c5d687190bfa14d42a78dc1058e0aac5dc4bad8ac636bc87f8408966b0c2c18e8263050a21445da91af175a368c2a285a50056415c3b8880b0b8646e48d88d9904e2022c59a51b18336065c8d84bad893a12bc14283fb06160c741318851176a16948d7819b032e2eb42a281e30ee2202c3c187950b8646e48e491b11ba147261388282975b066c0cb8e3107ce2eb459d8271010e03d46e651c5810a27325dace490a8a36f40f187750f6636f40158e7d07ce4172428c28506160c7413184af032a1274255804b07f6214473e8dbd1c020f9c1268a7d167607bc5da90c7826611645ec4851850a0c2c18e826310a247146d58543043215642b690c71b6947161268b4090a301140158851238a35cc1108e750ab6471e21987eea38b0f9c2a1880d8f2a20348e1c7b320b921466d58543044236d42ad90c6881316146cc428586160c741318199033621448e181db237e00a4142838b1b723b6c73c8e990ac600e410f82211b0a3b1c02a8408a3870c2c18e82630332066c8d788cf005146be8e191af1b71470e123824d1c8947060cd819701fd46fe0cc819b03fa46f62938028a3770d541be51b9a3720f8c1ef8daaa37336cc1f38e70a367042c7e5485186160c741318850a363042407a48518332066c2b980290716149c29891b11b7239e474c803910a239140fe821f0442397c6c28ec700aa157c29e8075214a20142c1869b0be23bac3738ee490a339e401c824710a23b1c73c854b048e00e41c58e99114e088c8d98d8490a321441c58e990fca232c4538775012a42946c291b780aa01d28d8d1b1050946d642487e4a36701543cc51b18492233a142c52707160a1412688ce850b36ac6d78da30a8607f410f82211aba36d401980550abe0a128d7c2491b45431e02284bb1ab91f8626783450fc11c8e2338723218d46b605c81a2a35705240c64a27890e289a8d4ca47234f121c52b51a5871e0e2c23b51a38aa6115a8d0c4b71f621b2a8cfc4f50cea060423c47a38f1a1e8a8cec6c5233716cc258519989c21af40c884b90ef9465e21a8458a2ff0b0c8bf5195846e09f28c9c6290c7614d28c8c52b0a42191a8c7c3c9078215ac7fb511b86ba446a8c6cfe509f9462e06781aa8943129c2508478a31313842718b0ca30f0da41bb8712a30b10bc1fb518386961b628b2c4d722c946060a082caa2ff155c100517186ea321633684f30de5316e3409170986f321462d82f1186d321617982ed190945f60a18458a2f70dd437a5179820a09f28bbc577042d45d625b87a8a2e710f4093517182ee0baa8b7c36309da1b928b6c55503f944e60949138a2d708fc15841218c1204823b3c0e10ecd45a633786f285670a2c17782b2a2cf155c2aa86dca237138488d516586963faa3f1c4c10fc5458e38291618c621b628a3c4e5228d457e30785f6a2bb0d5c3715125906e44928adc3330c3a1b228acc1e9052a0b128a5c4cb069213c437d83711fd61bcc37a85c72295454e0639152a2af08c41ba827ca2ab07a41625153817a00a288ec4ed223945461a4870509961b628a7c14908b506d61ad84e702b6194c0da82dd229b1e343b2514b8ade40d28a4c439024d451e32786e2a28b09748a1c55503fd450619c84c50b761b2a89fc6cd04bd44f60f482c6a27710d423b51398c1e0b2289bc06500511ca60658262882f1ca420b50c58ade431289ac3630dc644ce7cb81b28f9313a41e687c8a26302c42dd8262a25f178c372512d907a) (ReplayFast.packedGroup 6 0xc4c3b6827d0992166c0cd8199001215342ea8531005214bc110804d1b2a1ab4222814f0c851db61ec8039043247041108d611ad60274123854b21e2414c05d439d9ae6362418e8313073a358413e82710ee10e761ec90ff1af2158c1ce44c988463f2a1cec39d044213221cecd6f1b1a151c01c838306160c646b582c703aa091c15590f1177a1db43ba87190f6618441ce47719b1a0c2c18c8219044235ac6b782c7048e0aac5d542539ae61534288825289930c2c18c8f6f099246fa288c30b063215b411085991ede46fc31884c980960b22129cd890a9a35ac0fd83d90bae168c2a5824703aa0e0c18583191e621db46b78d950d9a094c6c682c70e320aac2b18d79076e2eca129cd6f1ad60c2c18c86cd1b1a0b1c2ff82ab1b221aac3518bba83f7152c878854b0072470c3ba4037801216b42888eff0a9a094c2ea83d903f613246ae8d6b1ae6091c79880370ee21d0420f8ee71ac1132600485ad0a9a17540fd84c91de700c40168da28993066c0cb80090a9a094c2d685d51e7a3bd421180f703f60f647798055099238c46d5824700ea3744399873f083d3cf62b384a50626166410d8f0f8be21be48b444c99de60154004854d04a60f642578ef50992108c2ca80750e661cc47f4905b20ba0e5c28584431d52118c2418a509deb00242d6854d0baa159c185849d0b2e3bd436c86f90be13bd62ea8621124214d20fdc567044207ea779c0090a9a094c1ec90111cda36bc77987b520ba151c2a58ea11c6a3bd452a8df09de71cec779884b2382374a77fc0090a2209bc6da8d811cea00b477f8e411e621dd4852884b1e1d3bfe6c08eff00a23c3e7738dd89dff155412983d91cea01d43998fe920ba151c7678ef514aa37e277ac04b22fd07ee185849d063212ac8df81fb003a464c29a86d91e1e1832288c00904de0c74185825d1dea14446da802d1dfe15bc79d8ed69dff066c0cc8e750aaa16b42528313093a0c642558ed31dee3a541c58571200600a429a85f1009607ac30686f308b237e4366844f0ba6108c4dd4ef780aa41a41cc4b3b8ace17c2288c567001216b4185831d04ba12941898ef71dfe1444255856706160c7412e80090aaa16b424e83190d5a115c30685350be20074356856700120c2c18e825d0aaa16b437c85d316763eb42cd8f1f8846219a77fc5670aaa3bea77bc56700120c2c18e825d0aaa3bdc77dc2210b313bde2b380090b5a0c2c18e825d0aaa066c0cc84af032a0c4c24e84ab032e1aac354838108ae1b642e98ef700522cec7d6859b0992108c0e94b3b833206540ff81510b2a245c49388e3167621e277bc567003a115277ac26f001216b4185831d04ba15540cd81991ae636042b390111dea00a429a804b03d635942cc844f0d2235e410d88190cd235846c880590e453bd680885670aaa08842cc8ef50d56365277acd79094a12ac6c8847508ce2562779c84b04f6374a53ece6d0b6a38c23ddcda31b5e16d602a85b48f2b027420987ba8a231bcc2f8426f84de35cc79e8f7a84df00243ca86a51ade00243ca807900661a6434f853d0e6642947f4880507364094241826f0ab2157c019853d0736110c53e838b0a2109be8528805204a00cc29e87331fd20e6c221826f0e62416c7548ef714f909be7798ef504de3bba77bc5710716429440290250e663fa429e85109d5301541d347958a7a06640ca87950b063c0c3ff88051fd2404c85280791aba359401c8f31073642d46b584431b1a012c5ecc2c302a11e562ac855b0aba1e543998ea900f22f623cacfe90f293aa603c8d888f2b157c2ae855b0ab214f42bd87950a2236245eccd911e763652288c03307ba41741cd83d9088614447778ef71e763bea288c55317b23bcc2888efe97b3154c301826f1dea2ede2d6907094fb3a94754826f1d411e561c58795124a35e47528ea907ba1a9c750479587160f123a6c46912351b462ae86990b051026366831d06163d142ee82cd83ea0972142c19903361b420f3ca7d03ce41720f1c3e113990026004828503c636140218dfd008a39148d78e790056113c81341e380120c2c18e8263050a39e46dc802b03c639140258dfd059a3b1c2048ee71db617f62ad908488130024185831d04c60a1473c802b1b72078c722804b059a3b1c6fe8ddd00a23e0a166ce7903c639142a880790e6e1e44110856d03f6086c1508e5f050f0b4417b86910b31078e7988775214a0a1c76381e3236e3a62143cf310eea42944258b6f1bba3b9c76d41e39e621dd43d990a510963e946ee90ff1d610026142830b063a098c257849d050e0024166824d08120fec2fe80890e9a2eb40f191b91399078e1de83b91cea078c736474d849a0f9c4e645fd893a12bc1fd82cd049a17f48dc91c48bfb044c21541e38a8a157c0f1441f813a02ea0f1c84903c51026142828700120c2c18e8263059a10248d98d610fda35ca204c24d06160c7413184af093a0fe46be83e317b50b3601584af093a3574022804307f636ac8d78da31b3610246da82cd083e46e46cd8dab093a12ac22c844f17b1107e2b383bd083e371a166cd9b1b4636ac185849d063212ac6e082cd08be17f2204c7e50eea1ecc3a64009850a00ac00484091b6a14e45db910f0f292ede015804b1b56366c3a687859e3e1ed2204c28700121e146d78571050a12bc24e901107f2)) (q (ReplayFast.packedGroup 6 0x2f446e084af093a0fd4004831d061609746e380430f9a15e487c82690bfa165c0f180892015165e73a8e310b2e2ed47ba45fd8bfa36aa3e6c4af093a0fd459e84098f9a378c1f084089bc739b42018e7c9b8f06640cd80290a4e14c42eb4dc1847a371c6e08aa29b8f01148df4dc185ea06640cd8dc1114e0e2c01480430bfa091c7208e490ab63e222fecdb51b7a17f46cd4dc185ea06640cd839f17ae368c6da8dbd0f9a152c45b8b6702ba00a402c80891f9636625ebc24707c23904724902f121d2f4601b831d0626066c0cb82230ada2ef610c827d1777041c07b4aa39b66091c00142f585ea36aa4c1c1770cea0baa453c4af094a12742558daf048e38da286c6f90db110265e8808903c50e5e0478089130626e405c89b085eb091c718426f880a3742129c045005102ce0cc819b114e00a201bc03704a635f417a8e9100aa11146d980b300061e642a58e70816700dc13782f50166094c6be8e91088a0e5c75a856300aa088403a873120b6102471e85151c31102677b8ebc872f0024137803705ea02cc18e830b08122a8c12e425384a609bc01b82f501660024286880f07c236bc1cb87cc901f39b420184051cfa37442d6856704f617d23e6cbbb1b5d143601b82f5078233ca129c00904de00dc17a80b3095e12741298d5d177a35ac1fa8d730a1a1eb40cc819b126600a40f58b768a1b35e401c819b032e362420185630f2a243c6b087cd0f9603fc7f4880f04d2143482e4bbd86160c740ed825d04a63574123800904de00dc17a80b3081235e46c4840320b22f5a3b8cd950d9a3632129c2f504a61dc46d74bbb880636f23b8c055088a36ac03a87330e6a3fa43e7905d121e142c6de9077072f10147738d9884a709bc01b82f501660024257831d06161274016839703b6094c12e83f51cda1eb48358e7c872f00dc13782f501660024257831d0616129424e84ab072e097471b906b0ee10e5e01b826f05ea02cc257849d072d2cd673e88191ba12a8e1e08f20921f100c20e47719c92102682c87ac872f08841fa83c116c902ce2578199032a12740cd8db51b023ab474a802d070a01542048771048e39041fa83c31cea2a8c4878911016600a40258df9023a04b67f4871d025a0e5a3b8cdb51b023ab474a840900aa00b40cd819720d601d476587330e7e107c59a8dd888130f8473a42f584de00dc2048d811cea066c0cc838b005200ac6da8ead04a6390402582f51bf1102601b8009063a0c2c2a684090b5a1dc4110825d20b2175a5d5c6210c191dc62a6838b0b5a41c4257849d063212ac7f390cf0cd20fd430686210ba5102601b8bab095e12741fa84091b8e01e4761873320263a2c1f08f3116ee08847274409975612bc01b849d07ea066c0cc838b005200ac00484ab0ee236ac03c87331fd242d46e086ad0d9a1024889814f08b11dc65d580090a9a066c0cc838b005200ac2bc80370ee239c403c87331fd2404c85a8f311d72000c3568efa8ee300dc5d5900f095e12741fa819b03320e2c014802b0af200245dd8e5300f21ccc8098bbd0442012c7f387711fe52ef618e830b04ba38c42ec85130d9a3a025ddc3e1177634642ca8b76977700242a6831d06161a442cc822104ba2f6c2ec82470d9a38b43518e4a9757403c2578037093a0fd4004854d0af20c741858d5d1afa36246b98d6f07c236545d586910d4616646c682210d9a09742ec4bab833606641c58029005634642ca86ab0d5a3f9c7f98d911b1a0b44231856121b11dc60bb818c8b2f442471842f587c201e43998fe914a9094e7988fdd1f4900de13782531b6a360401b82f5071606640cd8029009639d47208f310eea429442591b31bb10bd613782531b0200dc6fc849d095611646da8e75089e00b403c87330e6e3fa48068f551d9e066c0cc838b005200242bc8ff708c63b5c2448691081100de1378253006e0c741898e9505ea09bc12980371d9636d40cd81970f2a03fc6ec42538ada46cc18e8037062609f410c831d0616094c110825c888b00b40198daa84a700dc18e831304a60bd68d9827c84a700dc0048253088a0bd42a68771039a0c2c189856d0b2e0e04384842e8ee3111401b825305ea3054652827f17a90bd618e83130846132413e82f50edb278450a85a384fe274a17ac31d062609f41db80090a9a0c2c1bc856d043208742ca822107020b44779877100f21cdc3c882f50542168c36686e99ffa17522d1c3b71de601e4398905b0e663fa43b685a307ba38c2222c0090bb2153428884448b473a84777859d1bc5111600486e9033606642a685d70a6200a40158253088a1db47188e4b00f2069c1ee444586161ba4004819b033215342eb85310052176424e86d90a5200dc18e83130b2e1aac222827d0b451db61db877100f21ccc80985131d023cc46e046e98336065c374876c8ee3369c72b8e531c5a01542a587988edb0c7401b831304fa00242a685d70a5208643b683b7006e0c4c25280090bb21b3437a854d0bae14bc25585950fee0c7401b831304fa00242ec819b033215342eb8531005214a42d1c3130632144410e85a300991db600485d9033606642a685d70a6200a42948037063a0c4c18c85970d521444026844504fa08742d1c18505d511160858a24873b104c8088d7884a700dc004854d1aba094c2ec85d50b4614a41ce8d73063a) (q (ReplayFast.packedGroup 6 0xcc0368e99009e005c18e830b032a066c03a87331fd2404c129850b0abe417476383d91e42391412f905701ba46ba129c12d00da3a6402f8d850066013c03a873120b601a428a8e20825b00240f08eb1022204b47638e790a7a094c74c90031db61d34015885520ba0f642cb48559cf23fa43ff90248e9b094c74c866387161022129c5971cf20f641cf812d1d8e0c741858195094a12ac0cd86631b0a010406a818904be388423b874d04a5198e29e8033085641722cbc31d061606540cd80d701b6012412f442b80660154331412d83c23ac40cc81950336065c59e90110b2e3a646c2838500aa002473c803302223f2c6ee842b07b2215403a8fa9131a2684399804701c604b46fe4b3d83c23ac401b8111143d165e2cb8009166f043c4eec0410131165e18e830b032a066c112803704be043c02080d4881306640cd806d005107862048e451cf2152c01f8419093a12bc1f989dd1bba165c6dc819503362cdc6c2805100ea2cd4399823d1fd2037402381e11bf92cde18e830b032a066c020825f01b92cd62a5803f154741bc82b49dd8812165c6dc8419063a0c2c12f8103095e065424e83f301b51026204804f00ca017c0368ddd1b0a3a6420289dd0832377474c840507822d9a4eec2211d8e157c83c44098b2e36e402484190332066c014838b1d3227746ee84051226102410f8221078510260cd81990b2e36e4024802907163a642048ddc93bb165c6dc80490832127425783f3020642022cbc0b10b2e26ce6ee89b180ca00da129c1990336094a2cbc5971b0a02c402f80088b2f038420c84af093a02c41fc831d06160654037803704c6045403685971d31216600b80088b2f10142cb485189da06ca424c4c506721b2a40ac15b0cb2389a3e6cf9b06f91eee1cb8407080a3a723a2c06d21f117f626286ca8b2f26444e780b914590e5e25784a5093a12ac6eb8ddf0806374a17ac195032e074a142c7bb1b6907ee79d9034816700dc05980651ac102ce01b80b300da35e209ac8150269079e20389dc816700dc0348d6908d21294255839f08ee357418e830b032e02cc13482711b12078c1318d85049a2b6c0728bdc83c715cc2db40b3806e01a46b484a509560e7c23b80b303c611a46ae831d0616098c6c2824d17cd078e18e80e1062609f401b820500d23574027801703ce078c123916d1ad5078e6b48469094a12ac1cf847717a6078c3d683c483cf0c74070831304fa16b401b8213040a01a46b484691aba013c00b80230616127418c84ab047a09742aa907103fe078c2e991930c1a3cec36c41e387b235cc01c841f0e7a1d0482d87af0e8a0e9a059c03700d235a423484a509560e7c23b8c28810f19b423a4037806e021c04b80b2810f00dc059830b063a078c01b808703ce01140cc819b02263ea20f3c1fb006e021c0f381990956066c0898fa91396010c17a82471ff240dc6f341fb806e368c6d5818b1b4e1e3c6cd41e7806e02cc0458199033646f40cd8199005214c400485d7006e02cc18e830b03c7087c12e40b386160c7401b80b3008a097404381e30086044c0f38d9b048e26c20f3c4ab093a010c22c804503ce0bd4227808d16d1079e185819506322cfc5358133058a2cda0f1c043008a01bc24e84ab175a379c0898459089e26ea059c1990336230c014408f88d2251a043c0370332066c043808f008a00a442680931165023e0478db3010e00dc257849d07ea0c74185819504ba2a8c14280b2810f00dc00480870b5a12bc24e83f5063a0664185819b043e097404580290a4e175a047c0370332066c0f181e70446087c04783971cea39041f081fa872f12bc252849d09560e5c4168f890f6a157c3938f751c6d0e5e7368e310abe3dd429f884883cf165c0f380870ae6086413481e30bbe0e5c7368b350abe016404e8405216d0e5e0cd8199072e00a40f184af093a00dc1fa83e110b2024c48843978b2e079c257849d006e0fd4043881903c60c74185804504ba0e5c1f0882d0f5e1ed43e78727083a3dd46e684051c69165e01b80870ae606640cd838b005202348054397808a065417a8285872e2ce20f3c009095e127401b83f5010e15cc10d82851032078c18e81990616066c73a83e10072165c1c58029008a010c12e8e411bf2091c2a581e68b2f37640cc819b1d2a10144968ce5145a022401442858ae616b425283130a9a433c78785d283c7021c0f188191b3200dc0cc819b050a0114014838b1b5e1014489809310b50a166cc819903360a14014838b1b5e102620288b6850b010c6cd8da306160c646d382c505522d2c04489b283c700dc6d58223043e36d46d38da3011600fc29e8199032a066c014838b1b5e157c2c087ff1fd2404c1cd81e50076110c15081511b35021e01b8199032a2f440f1821f010e368c6da8dbd1b56369c01f853f204a1ffc7f490130736079401d84430542366c0218150810f00dc5e881e3043e0a142cb808705ea2f5c4534087895e00dc24e83f517a2078c185831d043e097414285970012371c0438409139d165e0cc819b011f0e2c2bc8029011e402a142cdb31d6a3ab45b7800283c72f4401b8199033637040f18db31d5a0a141c590f9005209a4022800310a23dd2142c1e31d6a00dc6d9819b032e3a443ca8bbb1bad078e01b831d0626066c0cb81e3008a0a145de41e3806e) (ReplayFast.packedGroup 6 0x3a5402a80f51c82096402480dd01aa0f641f880751d5a1ccc7f4905d0206142c6ec811f880a41da07ac0551cea03d40238df90a960154019811e81eb39d4017c54b006606540cd8075166a1ccc11e8fe90da60372000c001017600bc07a8017008e01240ae8ee704de10cc8128e010f0a408a137ce310a7e39f42ad84ba82bb0124023838b001209bc7188ded1ba214fc02880750e664294809880503ca1604157855d0ab63a04742815d1cf909be02480470f0a1cfc21990130a7a0e6c22180091066161c2ae86912046379c70481e50542186470285530d1905762d686030aa641c208ec103032e41f207ac663000100be000838b00561022000c0bb001206540cd815d01ea00040158033006200bc736855f023a29f46f6825922fe035474081031ca6374485684052181047600481950336104406e82591c6103d607a811d001209bc02a80750e663fa42da83d920aa10422dac05500ea1ccc8098009032a066c06e823d04b21f943a6426f801206540cd8e9107e2023c08280dd1ba608f412c80511c6a01d43b787e481eb0474137873300ea013c02a805101ea040c6e9426f801212bc0ca84a5093a12ac0cd8fe9202609bc82a83d901ba08f412c87e50b6a38da137c009032a066c53e8e6d04b2157c06a9077020609ba08ec0090b5a005c02488290e460f64064811d1fd2415453e48298092005c25784a5093a12ac11e80c7023a404c3f28e370e9b16d4718411d823a03d60cd819700aa01446e9827b01e91c8e02480470e461cfe39980788e47002480987231bda38c429f81e50bae0abc2a98e808e473fa400485b51be23d5475085530bad16d602a857f80ea429440285b482bb02ec0ae857f1d3a39b438ec433204915fe02a855f20ee01d485288050afe39f42dac55f106515fe0048413080640942da857f009229f22bfc411032a066c6e880d701ba041412c800288230fc4738415d801206540cd8001005600cc0178e7d1cda29f46f6825922fe037474083f10a76057473840e784b2037205dc03700ca104405d80e71d290fae0ab83eb2069055e2528313063212ac30686cd0de5039e6d78dd31096429440285870d4a395a05dc0e7006e013c0ab855f00d215fc016807520ee1ccc398873f20b602ec28a8dca817700dc03480090aaa005c011831909560274209871d1c4616b42b990710bea17c410281ff03fa08f405d83d90ba638a48c986e70c191c762af85148aff157c7a68d9e82af00dc0ab80691c39055e6ec8db5006e055c07343eb8b5a1b9c2f941578012005c3ca8ecb0ae616b402785550046055c11e81fd050b08142fa4157801216b404e802d0616127403a87330e621cfc82d80bb0fce0f6476981fb0ba5039e2088037009e065c8398ef300ea1ccc398901320b60fac1c2828504d2083c034820501ce39046da8dd91c3a07543cc8247013a1c742858ac902ae0e9a073c385006e013c77980750e621d0c82d855f074e16d46e68da31c1e0274073815702b622c438b43eb9d2a229c3f28e34850b00dc142820d009e3bcc03a873120b615fc1f585b5099115fe01b804f1de601d439990131c8236d47988e74899337342ce8e48850b10448398197050a2d0456882471e8e3732215c68108fd1046036803687d716dc00443b78ae217d2129c31d0626019413e821683c301240f0400f801e05820f0c55504b207f20d3c10d00fa00da096c017008200da047c3f12101010e2b785f4801304b40f08eb1001236141dc8e99077a3b1c73c808f1c8a152c0218fe90ffe094c84c4043825a078475880091b0a0ee474c83bd1d8e39e40478e450a9600fc0cc8195073615fc2218dfd008605441508e5f0d4a4052004c0091d32015473c808f1c8a00fc25284ab034e388423b8077025a01bc00483c51d3239e40478e450a9600fc185849d0e661cc47f4905b07ba0e6c1cc85151dbe110c77285630a9e180c35490491db619043738fea834f002474c80551cf2023c722854b007e06146fe811f8afe069c7a040099cf2023c722803f001201dc1db8dfd011e391473c854b007e0c842578199032a129425587331fd2404c1cd81e508860a840a8811f10b100261db8dfd0716013c204804700110ede0478e451cf2063e2a5803f0f0a15fa047c08f002e0124004408f811e3b1c0c783b704423e021dbc08f1d8e0884096808f1d8e078475883b71d320ef46c28055031e37f473c844f07d6154472f840b20ce3b92205c69d0e450fae34886a90e4601c20c7c08f1d8e04b40f08eb1076e3a641de8d851cf23b7c21583dc811f39e409681e11d620664252849d0956066c0c78d8507723a641f58edf08ae11342058083030e00a471091a5011d102e0f08eb1025a063c6c283eb1dbe1a7c73c83b91d32157c20543eb825a0784758818f1b0a0ee474c855f1cf2397c35283eb08173c0c6fe43eb812e3e020c7ce790a7a06640ca819b0066063c74c838b0052013c7c18dfd00ee1ccc7f4839b07ba110c5ec8ede831f01542af8e79006614f40c780b107d6212c83b8731214a104c82d88051db63aa42c184630d2200240348eeb1c4220a43f3807087d702c44d9418f825a07847588195033636e40c78ddd020a035c03284c8831f39e40f08d5b031e0154019807520ee1ccc398841108163fa482d83eb1d51094e3528e5e825b39e4096805f1b0a))))) (q (q (q (ReplayFast.packedGroup 6 0xfc88544bd897a456a01ec03d1ea91a362a88ee88be7016c3f345e989ae460a2dac2251e19167603687fa8b030d8c7cc883909da122c0d8864d02a611e22bfc4c323591446261837d1f5e46b2272c4ed105e3e6441c81b3099309c48b7448b86c61b8a22ac339098a1d5c41881a1227217da222c345029218f4164443389ca447a209c4f106e21bca204c4ed1f3220e40d882d50dc50fae188830504bd0eee27b83770dee05bc40c811c826b027401a8134876b40b437143a789ee0ddc37943a5892a127c1cec637229d0e5e81e84fc858318c436b4285862e0c1c0f4825e84df09f4052913684a70d0489582c683f70cb489341a7898a068a0b1c66d0d65055e2e886da825b13ac37986ef069e177c20b81b2823f19ac1da411d86ee3f1a07ac553176d039e019857e81bb06e41ba80fa817700c429f90a8816714f41ee869f21a1029e1dc8b36811f06640cd80ba80b316b4028c5710be1013e2a982c0801318bc36c40018002023c02880b30012013c6bc8d73071610240ab80471ad635943c78d6e809f01440478001009e35f40538d610166002420281571ad635cc1cf84a509560f046b7878f1aca06146b48477206501460478001009e35f40538d611b0201446bc840500b2157c1d290b91ae50146047804f0716102400b83c92009013e000808f016600240ca83f1009e35e41c584090056011c0248d7300a235946b580db089e08f4813404f8002023c06e8d810166157c02740dd8012029c18e831301ba09f42d68001011e02cc1f8854d02ae1eb42e98d6b1ae608f401f9027089a1dc206ec0dd014e000404780b30012039c2b68157023a0eec07a411d9ade02cc6b98d6b1ac206640cd8d8904e20e7446a878f0052011c6b240e78002023c0538d61016636040738d8904e2156c08e8d79071610240238d73210a359208ec39f08260f1460840e783c6002206ec08f000202cc004801701e9029e0328001011e02cc0cb907d0002023c08180b2811f069c096805f033606644338028809f35cc027805180020444059404f8a7a00241f88195011e036c0158047009208f46b28d6b005e409c3ba901308a61ecc3ff8d8d0b06154c3488d950d9a00fc2a5910b07360f6422182c0805f00fc2a590568003029c33184a5023a127425784ab00120004053811f1cda00bc6d780e7006e013c03a873320263cc471b87370f2215340fd856d04423ba4129859905420b4434882f71cad00be004819503360fc4047810501ba374c12c8051005e38d208fc11d014e00040048197023e058c0ab8e351cda00bc02780510822374a0b1c38b014e102208fc163014e047401b811f001200040378065063a0c4c6e9811503f63a743dd827d21a5058e05380370046102208fc02308123a4208ec11d088a047401880331c6200240ab800081cf00c401981950336111471883f101cd047602a80a7001206540cd811d023e058c1f8808f020a037411e825900ea1cc482d84c9166a37442ce8e7c82c7047c08e8055073e029c000800902ae058c03a873120b6132413783970f76167475a426f80aa01d43998fe9032a066c83b83eb0ac608f406e83d9221639f20b1c19700ca10420abc22103c1047e08e8009000215342d68567023e174c2ea83d907e208f412c815700120fc4142415780aa01bc0b18e3100ea1ccc7f4905d0a1641dc20285f504f6373208fc0010ace00242d6811d00aa029c2a6806f032a066c0ab821700ea1ccc7f485f504d209bc83883a701ba14441ec83f10866442c82e8dcd02c6142c08f443380aa01d4398905b00120e7c738880f20ee0e8c48988b70aca118c2ca8e8509163a2a1d3c05500ea1cd43c18287847a0a0a142c05500ea1ccc809839f0012415c59a850b1ce2203c83b426f8012029c08181950336035c2e880d4842f008c29a41578ace16b42998156823b002400080a7023a07ee01b854d0ace008c2d68535063212ac0fd90cf042e183431286211dd241cc2ea42178a9a159c01185ad08a907ee2b385ad050a00da08ec05500ea1cdc3c8873120b600dc05380090002153418e8313136209f42b68069023a142c2b18dbd0f3213241108ee9042e0a841438e62823b015403a873120b641dc1d3811d08d2388a08ec41308d2372a053c017006e0124023802b014e07ec08e826f00aa10cc2c085b500ee063c398905b099116d673e90f51ba1160600b8037008e00ac70090f51b9110ce73190f51b9d063e837818e84df39b46f88e3504de395a208c10320f90fae39987312026416c1d2850b0ac6415c724411d802e047401b41fb800215b400b8037003a00242a685ad20e205742d6801d02af0c2c24e85f103f6055a1ddc01d0a9a0c2c24e85ad0a6a17cc1f5815d8ba603442ea40a78002005c8088001002e00dc024802b02ba01e43998fe92026029c72985e91c59029e00b8037008e01241858319058a12ac24e8459005600240538e311eaa295472583d91c9e1ab43669112814f00240c780a70a2608f474090cb1d1509be2a583ba831f152c877415d802e00dc02480471bce37b42a58df500560004004819500f21ccc7f490132216415c1ec823d0f5a036c00b8037008e380418e8313020609f46e48271104103d6088808e817701240144001800202ec73a80f50716102402380491bf2063c72040f59cea00cc00481950336) (ReplayFast.packedGroup 6 0x982725ce4b18550a9e417875506621fcc15385f6a1730d5c85bc2f306f942b63cf8839228d31a617682f118d1423e1798c94848b09143a8508b823e41e62699078a10b180c34350798b9618b436a4dfd86e237f283bc4d30db61b642e285cb21b541ce1b28380856b04cc30c82b4a0df15ac29a506d8c5e1b52711c6f91c4541ae00b80f89d630dbc7584fd58c1e3e7213bc3391fa902ae13b80aaa0b31d543ac87510f1645aa82bc35d0cb2422c21946e98aa61ba21ddc66f0775414e7e081fea0930a6419150378aa207fa819c6231e7d40be0c583c8a05b3e6441c8dd1062e1d9a813c2311f7a20f43b18766a03719d40bb874508f5405632686b6a023183c35946338c66188c52a500f808a0632805c331097e04cc0d0500586a20df27dec339098a1d5c4188fbc8ecf0d8c3b3485586b62152801c82f0f513ef60d38fbd0d953ff62c087549fe71314896911c9fdf15a43474fdd8eae06827eac75710621fcc7e8c2ad0bed0b760ad84e705ba45340d84fc78a9e190a7d4c36707013e967e882b49f1318cc29a4f8384c6097c02490ec9eeb012402382c49d873b0c3cf4a558bda29527b7c5730be13d9e164804b058d3d561ae84090ea93d36276836303613d1e1a2863d099e1b727a2c363081121461b18850829f053c7fc4f3d899a0fec253845e9e773b9c02282c49e6337443cf4f0f880e1b92786c23701863ed2731ce631dff15442a782ca9df714bc294868a9deb10d47fc4ef38aa617526eccdd90dc93bbe27986f69dd745bc1b184ed22653ba613e806520f93b9e1628ec703f93b962aa85d488971b142254edf886a05fe266845682f305fc0bc80289db701a43a442d786ba13b424582d703612eb63618bac9daf011c02482ca8e9309f42b9821a8a1b0d14318850c847713343a440ab815608ea767c6310df217a20a5c4d50686052a2d0c6030b42190270cc36f1c31053631b84d10299374627683631f3220e46e84ecb86e245a2763c2c50aae0b2242cc29310b105360a68f9c9d8720e42454ddf828a377a75ec4f503753ae633782ea9d6b1e9c2fb4eb189ea06040dd4ead8aee1a1a750c2930edd3a7624a84589d3312a424d84589d2b07a48c04e758ace39d2748cfaf06f93a1618b82bb04bd38761a081f51c3938d61a081f51c693a061a0863b0b9a1b5a73ec3390fe539e621d86670c4a18326e0c3411b81374e1b184ed1ba645ba6e4c3391b9139060588e409b970ce42628dca9ceb15a437b4e6d838203ea731c59920c615a43784e5f8ad21a1a729c3390fe61d7c8924441888212c2727c4e706c610cc0ad8dd29c97178c6924e4985720c8a722c1290319390639581a69b8f0ce46e34e3580820972718c27d0ae638b602f821a9c53062c1624e27844e017c8474bd386ea2f4a711c66f074d38862268f489c3b033412e4e198cea06041754e0f89820f8c3654e098caa195c38c901a842b45dc55382151c0b01a423d480f852636e47d086c3101d0dee27b837706f5380619686c89bfb1a0437b4df98c9a122a407cfa10d8a203a6fac6371be3052416547fb86821fec1624ded83d209825e9c5ef0bda2f4a6f3c63503e20b2a13ac36d032e05bc19182750239378e7d590349bbf07bc1654d6b8aee29f21bdc37b1ad629f26eec63d08b913a6274912e9bb326344224dd782ea0eac23d4dd39f2e06c26e8c48b221a06c26e7c497094e0fea6d3c149052a369a6e6c189023a074a6dac3571b691d9e8b7876710a1372e3658fbf034d37264188757098a069c36580b10b7643326e3c8310eae0d042628455034e1b2c18b91309b83050433f4dbd8d8a08d41914db9868207dc31a82c69b6b20bc41b8db38812263228cc16d0a3136be02e80988cff034c33f4dab83ee18d41654da782ce45226d1c1532161367e0cc82951f452e6e2628339173606826cdc58f0c6a1ad26aec0f31ab936660fa81450595052e0a5918a97373efc2fb4b5b96b62e6a6cac64105912d6e1788b5a9b1313341f94d8582a606326c0c5ad04bd35f61a08317057209721bdc37b200e019408e4d738b2a28ea6b7c52120d935ae86e900700d206ea6b2c0b1034d2eee18b8309063a2eea6b0c31706120b1a6aec0f10051356e0f88c5b812e089a608c5950d71183614b860c97bb259c29a4bd9852e189481847d18cda1f425ebc29500512f4e7d182970a6920ce266883308ad2f467cc81b28cff13540d546798cfe19e25decbb504f92eee86a832296070d541a88b02976b019410d4217842e14d401380f8975b0a5c1914b6f8a4a14843454b3d864608d429a4b3780d2401a59ac6070a692b261d3804301bd29f627b83770ded29562f785348cf319e429a49b3846a44124d8c3511f612636396837c91ab17dc09488b78c1e1172458c5ed2209229e1a380d31f6d21661b7832290ab056c425c4e7036120ce25383f29053052422e482183e2089a40dc29302de0baa407c2110a691fee18b82648fcf0ae413246738cd219cc29a47e583d2089a3ddc23104bd1e6635e881a8f070cb48d0454b8a9640523bcc22121f51dc62ad90c28edf0dc462d474d886a45f239fc4ed22691cde1a0913c8e6b00fc813429183b20a42390c1d70e4108be0eb822e8e47075c3bc43cf870e0f3a2bfc3350afd122e276848a88670d7421942c1868a0b020d3c339034d029e03080a68da7)) (q (ReplayFast.packedGroup 6 0x3b748128e7a8a7714f429d8e828f6b29642df8a308c3f14f484c4547889a151c30f47358d523d3a2cfc6c117a50896112859e8e4f0d1426591628b871e8428dc75710621fe42fb450f85e24012202c0330a860e6a1d8c24915450abe1a08fa31b7a17d2112d22b1fe108663558f490d523d6c10c8f0507ba1ed439d803300e601540298f4b1e5a318c2ca8e3c84331aa43558f5b1e92151c7108569245a3d441578f1107c20e543d787b50f9e1c9c11282191e9601841d8421980720f844878f591c7a017c10c88191e5a09a478d805b080a143a112c22521e23cd2157c6ab0d523d24020851b1eae3d6c2e18f35007e42d43da87270a8e07947ad85c3055e3cd22e1c22503c1146e355922d1ea21aa47ad8f490a8e388434883df072a1ebc3d8880b103e48bc2e1851b0c3e0a8439a8f35044a40da39ac6ab0d5238847a48735245f08f412485b51e6948b69158569077a48b42cd480d87ce00e4406522d8d561aa47108f49044a3cd439a823d0492091c7ab8f1107e2043c2ec85e901b51dce3b981e4a45716442c78b6c9c4338847ad4a5189c229448ae5229898e115a791c4a70932115a4eec0d513b90abe157818b1e45489e1ae91fd89c247f2912c33b23ee0e02911c4c71f39441e1499106a44318c48ff508b8df241b41d385c52115453e383914ea43f0dd4378521d8b120efa90dc4b9132944162e29104a28f0d8c8a35219864e42da90bc331034137760a48ddca2fb13448be40e780aa039a8dbc031236d2f3e1958bcea3430d248d050958d4e4252458c239116113a61b084e8863b0c7400085bb0616098a86cc69521b13a461958e90853b066414e44e586a6139290ac3370d91484e25b84b91111484619a81a28e3705dc38d4bcf866a2f3a907cd03090233f2906c91b0902245a748ce910345057e09c815ea417138427189ae9f7f3efc3f1505f8eae069c058834104c60c5c22a4f9588aa069c18b8f94980f0d5482f4bf997f230347278c06a4131fac27e40d5803e005c06a4841908213f2903c5790a6948165b4848116d50ece29083b2a407129c24c845aa4030cd40d051ff868a1b728fdd1e323f61384528ca51108547f61da84fca3f7478c8fcc4e122b947de1878305058d47d626b86dca3e70d5c3cc51f19c9e29825e7c339179d47be0fa804ca257035c0fa912b1ee942be21c90ae90b3065c42c4511866a14428f6c259230147ae19581a2a0c312dc25989528bb715542ed4ed79dae03620afc43d20c10046008815ea3d312d42598a2ea3cf153c2a882c6a3cb12dc2598cc6a3c727644f3827f14353a161b28367154d2c7625c84b509662aa258ccb1d090a121c58c4b1d963a12045924d4d86823a126a0c4b5096624ba69acd41090a121c69a4d419a9a12046a051e1868a464c36e51df89a60fca220c29506360a5c22050a989aa0fca397c6a1215106be271872f035d47760f7804ca3b7032401450af852a42ba8ecc5551bc1418614a9060a3af18fc1634aaf896e12e425a8aaea3ab12dc25a8a34967b0d0459e4ab7896e12e42598ab6a3a70cac194832d150d026603080450131210642081b09b5f01146d750c98d820a4c8644ccd836e0632662c1f70a9e094a660ccc5199a121c66051d182e211da8e7cbd7064529463ce84fc944f289c5104a4589f6294424284871489473629585210c81018e031805d0319472e5988487163d47260fd832d1f6147162718355238713f442081b2a36346c465351c18f9a06ca8dfcad505e22b7a8d8c4871941344e25b84b50966344a6cac9bd090a2702662c48509023312301c2c90c063b1c6ca476790723e64118836d0ecd0af680582bd10a93e263118f88a0db133c8365059832204cc82c900aa217065c8d881ba9f4b133c82086d88bfb0ce43ab8831034e17f4058910a8c3318647d251bd8c1e1b62358c54d0aa61ac28dcc121064546ce0a181aa9e330dac1c0474d89a21d320c7c033031d197e78c865ea363048c19142e389a21162091c2e3024543b687681ff0aaa1b5a835c01920d546be00c801701ed46b66de8042966b3eac59a84b0a34b0a7c19151a18b9a18b436b518b878a10ba8c1cd5d008545fe279917a8247048c304c609053d45de14582dd86b60b728b6c4cf08ad000e1548002a2d718dc883505782b6415a33fc3470cfd45a627a90b0a05b0db4816515b85163e928a7c33f0011453619686caa0cb15d4832513d84461ada0abc34902ad44e664988551a891e8e1458351200a1e8c16d513783d643ea89ac3490c421b62899c349064544c613b8762a25f13341fd51258aaa174a7d2c3311f4a402a88fc7b70ba21b9c33e89b32081444e012802101f1443e33690b0a21b0cf41c0510b8b760982884c5cf04c143f634090b0a1f7034412e50f986d61c041c050f59f7a1e82847c60b087a0a7a813c3490ba23e0c3db4cd59f061b5a63dc367067a409a624c6511d8530e663d8c4918d230e263dcc7b18d2423a63dccd505de31ea6ecc3571bb143be86586e4a1bb0a7c30486b4853b1b0c14e83228037009400d80d6a1b73e6441c8766a1ab0c9c85c4fd58c5e1eda3f9c7f30bee04a47ea50d3a0163efc25e50cb8672432a868c1eb0116089a867c6130bc9432e41e8845131b09dc4c650c78cea1ada004c4cf0011392e7258d52a1871c1c1c04fa582663e92860c1eb01a2) (ReplayFast.packedGroup 6 0x3a641c885570a16113c5b488b907090e4610b81291d32016c1cf8077072215ec1df844f16d10e4610b81291d32016c0f9839f00ee0e442f0845316d20efc2058392872301dc1f08b7308a6160c768421780ee126c25482171f02115c1c845e180ee3b840f08dc287230e4410b805b00ee3e0459d8eba88171b1435f9124872301dc10b8f8100b607cc36286bf08160f7c1c885510ba60e4e2a880770d8a1b0c770853b089a22e21c8c3e107be01dc7c085e116d20e441c9818b0e5e36a46e18db71abe1a8402a90a70c3d1cbe03b8f8103c239847648ee10e5e361a2f0c05b073e0efa205c05b03e601dc2058b728b0701dc45a86c50d86154429dc56d0a69102e03b805b03e622d45b2839f0d8a1b0c25184a9077e154429a85890ad22de423a848316e90e8603b83df07c20e666ff81e11b39085e6f5805b073e01dc18686bf06363a6410b85570aa23b1c70383bf16b1085e1cf86c50d86128c254821708ea382c233869d117a2dac5c98385a43a14d210bc217073e1b1436184a309520e1471e8476870b22f45b585350ad20efa10bc4691c7a379202dc0770d861afc205855f0732155c7c0850b1d321a4432482a100b614f48278f030ffa200c6f5905b0f22085c70586a71c19085e2af839f070a1b1436184a30d8212a4326846708ea22f45cb88bb074241c470185e11c120bda02dc3990aae1b0c03b8f810816157c1cf86c5094612a46f78e55042e11dc70a805b08d2145445e87bd0a6a427c2bb87df05aa3a2210bc3990aae01dc7c082171bde06241cf83c51aee01547a0873120b62ef478d43998816157c10b839f00ee1b0c24d86bf0d8212a422b853b171239a474185830ffa200c82d87910a2a385440384511bde061c1e28d7716b20e6475482a11d12118c72a8bbd05ee148441148079d0612a424d845700ee0c3418d8b69078a061c6f788071ca92e2620580e70abe2e24226844f1cca363c70386a5030e413c7128f290ff92e26254849b08ae01dc5c5440b842e0e7c03b84a3093612a473b840b08ae3b442268b69078a34cc0c384771c3e11a45c44d339cba3b44186831b1bf6201e16482ad1699102e10b8e77073e01dc7c0850b1d3237ec2278b6908160f12285c557100d102e3488e771bf6113c0c48e1f08d243842858f168017119c005840a99ef062c6fd4bbd8d8a1b0c45985770a692d665b88b690c3a2d2a3dcce5d0c9a0e7c2518315063612a470f847f05d611b416a8b58842f3c845de821719ee128c1cf84a90c9a11d403b846707321ee47f48d331ac60f7472a4d6380ee2ef4251839f1e4212a4326847519ee154440384671cca34ce34e8b9299ef154403b86c50d8633da5decf210aa201dc36286c3177a33de2c48c63918614d25decbbd073e1b0c25186c109521fdc7444bbd8aa201dc83384a909361544403845700ee3be459dc44d1715201e03b86c30d7e3e0474c86408f0b3bc47c08e028e3b37fc7c08ee080e33a2403883e71b89158e74783dd1df9085e10b83bd1e41085e2a8871d091a01dc0f086c50d8235dc6af8f210842108c59d80390aa201dc362831f0d860c546c585630f2a358c3c28599042e2ef41688d970d561ab46c98d8f08ce43623c2c6bf0d8216243858d968e3b1ce438e8d868e730ef42da904b021f0c7c186810e8e3b15441cf80770946126c2548d770a861c746c787390b3215a422b84751b26113434a84671a651ce639c8e211b251ce66c78d770aa20e7c36286c30946126c254864d08ae11d4226846719ee251c399c5890a691c766bb855100ee1b0c35f8f811ace3a6432086910d52364c2338f16891b1b1435f85d283e701dc256849b07ea07841f9410f821e098a053c38b00ee0c7c256830d014e02bc131802902be07e206cc55118c501de0f9822100ee123474b80d90bf73cb438e8e9e8bcb06146f9453780a61ce2246c22101b20be42ab81f3091a00cc768878521691236019848d1cca1a7c7e690b4891b01e48528805212d07ce06c8077044239bc72a8e7705f2155c0f943e5883215e4036880685f31b14361838b240d07ce74186a11ef5036603b8221043e1b143618d831af60e2c2bc85350a6e15542ab81ed03e6361c6b88d8f0d42161c401900d0f221ffc7f48d77070601b42bc880b089a42d41ca800500720f641f28d5f05f2362c2ad80d885f31b1436085f081b335fc36085df0b4a17942ff80d9043a0b4417c8379091a04448fd40d9863e0c5413e917901b101de10f80771aee087c03b8221073e126c25483c50bf6155c6c78457089a33e22fdc21f00ee08846c18d710d4a0e7c1e2853d0b0e1ffc7f483850d8a1b0c36084711b0e2484685891f20e214d46c5820b0aee16946418e091b2511c636286bf1dca174c12c83d91abe00e482a407780aa11c41108e77006601dc398905b0e663fa42fd83dd07323b4476a86a71db117ee398905b0bf60e6476a4f2d8d8a1b047b745fb8d8a1b0c36085771e0a1a1c23182031d52158c2fd8ecc88e3039c2af84711d52118c2348e151e223c6e1cc8e889e231b0c360857705d21a3a782c6c30d8215dc3424e698d3e3a0a63ac6c10e1607443864c41986e31d462082ef194d38863558d9698c71b14361838b20dd2f4e3628aa38d820142487ce6b0d363c0234cc6990d4a39a240fcbef185e09fc66c480b8a8211341ef83948f9f))) (q (q (ReplayFast.packedGroup 6 0xe2c7af8f0700aa00b483483a28727121c42f40d98726141c28180d887273d8c7398e7107250ec630a8f6087370e6c49043a186ae0df21cdc41907160e661e0809310cd0e56298852d0a4e14cc5ee43938a0214147d5439192b20e16240894c842f251c242895083f324f420d893283e71d5c41888d51cf9078627a91d082cb1d5c4188e7d08a617da087c38f098e043c22c81178c1e04a45cd410f871e48a2084c38f0eae20c473e8fa70bed04160588dca820311342278b9a81b33a2c74784ff1f5502ce2a283b0814f16b42d8827c8133148429485d680ef152401f87730a8d01c621a8e9d227501be31e910680c31a9c2a986cd1e9d016e35087d480a31bac2f8403d807e0e6a01cce6b0d4a3b62019c5151c21002e19c8fb11091001600580d9006601bc1f28004801700cc0378005083207cc00580771cde02641e180391d3607846d883e116c900e60058e6f0132001420c803300de0f0c0f9807707be2d92019c005083207cc005831f061a00cc2a880d91cde35ec2da80511d36098c1ef80391d3e343c02d803c80731b143618567126614d2019c00b006600e46bd403d880e375201cc00b00ee00147378e9700a23a6c01c8db107be10640f9810d137100e629e880d0fda11c474f4033800a10640f98033007200f42058d86807b00f402886c515463b72028c005083207cc205403d842e156c00280770a7a01442be87ff1fd220b4811803d0bc23e041cc403d8ab6001429e80510afa1ffc7f4803d089a0e540c583a080a3001420c81f30d22142c34f840b1dc100e605980338716001436286c30066014401c8e771d9a15c429a85571da2202c3d8874b0312062c70f8dfb1cba0ab43e94039807239fc36186c5071615c429a85571cd201dc3a28269008a01dc186831b21d608f40fc818b059100e601c800480a301440024033800a00cc028cd7700730f7c20c81f300ee2dda019c005083207cc03b80450b0601842ef838b063e0c5418d84a90066100c08080a5210600a409b8189024d00ce2dd831f061a098c6d683e30b0900160058005007216ec0198051014e3a5c0388d82814f036439c8d7a80a300cc00580511d2e02662b6855100ee1b143618c6280a303640198bd31d9a39dc00280390a860e2c03b831f062a20346db80490e8a15e47f3806d05f209f41378ff705a2155c082907d022e118c0be8ed1035a387c02981651c720f72019c00b006601447378bd31cfd014601980050132002c03b849b0952014472c86a50b0e1ffc7f490231be63e0475184571675014636286c100e201446c54099813201bc2bd8077078a2db204cc38b000a1b1436180990ab214d42ab8f7b0d3e1a947324099a38e00e2038c077072100ce00280390b7601dc1c98033008a01841dc80990212043c05383b303f900ce002855b007214e401984bb1aed00ce00280390a7220341c990250ffe20147f490a5080a0e146af80330a6e41546d0806b0066156c01c85bb00ee15e47f382f91c7a3fdc168855700e2118c86c8dc2880b40943ff8fe9000a156c01c8077093612a4202883b1ace3e0422b8b8a870b40943ff8fe900ee0e14811844d1ace3e046c7438580ee001481287ff1fd200cc82a85df072612341ec83850a0e10b21c2c3850ac5123618f8315020a100e13e87448727002c73790250ffe20147f490a5072635ec29b8e1708063a8c01e85e4880701dc2014393801639bc03b83930807408c7c08df2872739bc751803d00bb062c6f94039801601747378e9b00ee07846d8803907263a5c2018e9f204a1ffc7f4905507b2102a201c077080635ec8ec823d03c236c401c83931d2e102c1ec90550f5e1d0420f847190323752201c3930bf63a5a1c9c5550d8a1b0c246856d1e423c7c29a405d81b20174059c0b31d91017636286c100a201721c8c3b90226026202ec05d042f02cc73d405d80ba1f3c059c55505f101763ff8fe900ee017476e81e11b7e00e481190b50f0901763ff8fe90a7a01dc2ad8b6d077201742aa840b08e20f64019905c80bb01dc6c3902301661c72002c6c50d7e07cc1c8805d047a39cc0058e9301b23abc29e8383071601dc36284ad0642128c24d82171d761a7c0028eb70b4a156c3b887ff0ffa20242e088c10e3217fc3098ebf16a207dc832400580ba1b0c362800b1d260e2c2b8853503ee036475782171d761a7c73980770b0e1ffc4028fe9214a00f46fb80050aba3afc71e8e1b0a6e062c6bf40059d7639cc7f48eaf0a7a0e0c24d86bf0952115c85a844d000a0e545c68b4d0b7a433a10bc00b1d260364757838b1ce601dc36284ad0d860c84251849b0aae3e0483285351bee156475f8e5b0d363c0a02ec00b1d2607cc03b82171d66017475d83858aae0be202ec60f00b9085e36286bf0bb5017675d8e7309361afc2548457089a2dcc59f85bf1719016e02e80450202420c0de907c80170e4c005805b00ee154410b8e730d8a1b0c45985350ace39fc2018b66842f154403b86c50d86085c03b85510d22197210bc8c30e662e7a005c05b03e601dc1c285830726154410b812900b601dc30f8e990d861afc32086490d221aa41508ebf1cb6113c005461f8252126c254845f1d76114c5c5458387be2dda1c9c05b073e01dc1df8b6c870b016c0f986c50d7e0e141c8d1251d650e1610b812900b60e7c03b86c50d86) (ReplayFast.packedGroup 6 0x143a2f0c7130fc1176e3898156872b3e6441c8f8d072a45722eac4f10ddd17061c5915d0c9a11ec0a98f8d11390e8619583a08b0b1414483458386ca440a2bec129034114ce37e8f2a8a4f1c1c16043df8a4e14cc1ef4217842e121c240895c8a63436c7f1438d871a0fd429883f68ab70c7c2ad457b9226106c4884563820600da29cc5390ac63dfc34b8f528ac71a4c3508f5c8a733d6c7c3869b1ef914c629885270a72175a2adc00504bd156609480b1033d15461a291608a930cd412681a28a8f138427188a28a8b001418f830d04bd14f61df89208a73134c2ea452d883200744b38051077f14b4293838b07820efc2cc809510cd14de4718927097a245a285c33b07010e160df886680a301444ac81f912e604241c2439988320e62282c1cd10cd140e0e388668a0312e4259887c89ff1be40ab442b89e60e2c1c7842a8977106c27e442b82ee10aa248c377190911c62388870891b065426a8faa88e3009c4504453897212d443d444f800a439a212c36f10350b8e0a182e2884313e41de440b828619fa204c7a723750f8e1ab83e285c70e3c1714405869606aa201c4d30a190fbe31883e9868a0b221f2c29306e23ae21f1c327215a42e216ec28b05de194c16e43e1871a17440658fda87bf117432183c3871e133c22c43bd8d7e065426b8faa87733ebc0d043b183d20b2a1cac1530c9a11ea0fcc1f9120e009c0e4888487270cec78c41f9872a07e41c9802710e507e600e838f123a009c0fc887922fa48321cac39503f20e3c8be8390872b007448e8393117d07e6013838b0e3607e443b81c710a507e60288027072a07e444581c710dd0e56013801d1102071c43141f9872a07e417688e3072622ba0fcc4e1096e0d44196838b071a0e3c80287830f3e1e942dd88390f3a457427e864d083211d424a83f303f10e5627084b700a20cb41bc80270d8e00741ca8e010c1e0ec4802879f1072457432683b38e221aca1d8c4b7065a009c1ca86cb0b76380430784e106a20e341d8839310f246040de81e91122232c20485bf0fd2244427e841921510ec643981c710990e561c5871b00a220bc41b872d072a0ec41d9892b0726231a1d9c35110720e3c270840922ba19346278871038e211a1d8c8391f320e2c38d805110ee23ec270915d037a1934446847b02a63e321cad00506fa0d5c47d40239216008c4a9848712f6249c1c988c48047008c4bd80d98c6e20a2038c64d23f1008e1c5848512be1d340a4807102e205dc4448153114223e41958f8d1f36143a00ec1cf07620e5400e83b100461afc06c43b192420e2c1e080971099008e4b980270396221200ec023003a420401b43a3924e009c43c439b8c921ae21cac421084a215a074c8170e8e03a20b2c113085d044635380de821f13cc25841098c5e0e3c8b64101830a1172028c4f300a103661c6838f01b103ae271835b1081036628184ff0961021e149834122a901d67df857e805b075c0ec877a804f009c016894c804f0404013402d821e00b41ca405187160e3c043402d873613140288075005a009c3f587571062059473e81a70bee212409480b10c1e16ec79e894c80eb009c03a87eb0eae20c40d383e7109101d61cd84c500a313f426d84e309ba137c1c5838f01d500b61cd84c500ea00b427e84db00a101d601387eb02ca0422028c38b071e13f426e84e11262021c49b4027804e0e6c06c84c5022201d40f987eb00a20e5203ac0751299014602884fc87270e2c2ca8097078901d608880270736131403a805109fa1fac0e2c757106239f422885f682230e6c26284db00ea13f43f58757106239f42fb845109b60e6c262807509fa1fac0f9894c80eb0e6c06c839480a30e2c1c784dd09be138449d80871285009e1cd80d9067213141c68395004e01440d3875b0eae1d7c3e287eb106e13f4424849109be16ec1f4802d1b1224fc893893880a302c4013839b01b20e543638527071a14cc0288075022224b48238641076224e2088c39b01b20e5401380b100a201d419c84c509be13f43f588311092449c2dd83f7021307cc4974075898a24d449f83f709be16ec27e8fe1109101464b6839b01b20e54262838b071e014427e848509b6138c0844051817213143f588310f5220c442485bb119e417c4744027873603641ca8921098a1b1c0138051022202c403a84230e2a24cc05c88cf127a0cf426f8fb709fa236c3f48f991e66071444e4111873603641ca84c507160e3c0d387570fd613f426d84e309ba042626f80eb912a474449d402d89fa136c016893480eb0e6c06c839506721314435885b09be13f43f58757106239f42fb91270252183c22e885e80a30e6c26286c70a62149c2dd88490ba61c2c41a83ef0d821e7427e84db09c6137c7d58197112900b61c5838f09fa1214271893123a2224a013c39b01b20e5419c84c51d163a3c0138fab09b613f43f587571062042473e81a7006a00b4435912710bd00b61c58f5f0a6214b4089810b1e0e3c743ca8f6900a23bdc7b5402787163d7c1cd80d9072a2484262819d0d8e14c4296802708460444089810b09b23c4c7838f1d005a015404e87951ed217d413481f30fd601d427e873109c6137c3a180ea804f25b41cd80d9072a2484262819d003a009c242839303e613343f580d709fa3c4c26f83a3077a3d943528f488747)) (q (ReplayFast.packedGroup 6 0x14d2014c01d005100c602385ea805f00c401c90b3017614fc01e802f1caa39bc2af90990ffe1ff4402901320b6429401d8515236e37bc70a81871aed00be01e802f1cb2157c29f80e721323c0c6b887fd1bd6061c82d8032807b1b0c25186c109521a443fb8698805f14fc36184a30d8212a435281a900aa01740738ea300ee00fc29f86c30d7e3fa4809803d005e079422182a10c92154c1248e9a80bb14fc36184a30d7e12a46bd8d8f0a96426415087ff1fd2404c01e86d3005e110c32485dd0aa61a9c6c384751b2616fc2338d0280ab015402e40778ffe1b4475386a70fed01763c7805c80ab1e3c0d486a50a7e1b0c24d86bf0952152c84c82a10ffe3fa401e84430316381c02a86490aa601da05dc005095a128c24d84a91c6638dc2af80051c5e1a940738f031ada062c6f440779bfe382c2ae807681671cb404dc2ed2009015635384590bb900c601886bf0d8600e4059809b000a1b1418f830d017601540c7854d04be12a424d8457000a1afc11181d516b23932111c4a90936115c35f8b591cc9075659c82491cf606a4770418f803a1b0c362853a80ab007402a40bb8d7e31d401c40b3803a1b14361830d0636479c29d409b8d5a3f1a02ac58b0fe900c6002830d063600c402a805f016602ec162801d000a390c18f830d063612a40c480910116387c0938029013636dc12e8247138d026e04d8dfb000a390c0ea80a51bb6015c86f8e768177062c01840b38062001472180b31cb9015601880051c86397402a80b31695015602a803081670aa467b4055800a0c3418d8e28806300147218e5d061a0c6c1138031058e3b441558b4a806342cc0028e431b06089c72e8e9700aa39dc0c78dfb00623b540c287b8806300740028e4300621b1436185770a6a154c0598ec880b7001405d805b1c8d02ee12482471b7501de2a1803f049246d202dc24d1b4900e60028e5100ee3b6402d80390446365c85980bb1d5501de02d80391cd6001472882e91e020be477e82ab0bfe01dc74742f9803a1b14361854f0a750ba600e805b0d8a1b0c2b4838b245614d201cce6b0d2200e41c5869d1e01016e1118d97062a3b641748eab05f200147288e6b00620b4402d8efd0aa63bb42ce81771c56014c059431585d23aac17c8e6b000a39441118d970062153c77e8e8f0a261dd43d983dc85d3007473580051ca21b1418f86c3061a0c6c1748ed90ada14d42a7854d23ce3bf4776825f055609245d942e9873e001472882231b2e1b0c25183150d820c6c25482e905d602ec34887f685d3001472882231b2e0ba448780ba87171b0c3608e5e844742cc00e80051ca239ac186831507021b1418f86c309461b042548eab07160e3423a85771c7a1fdc174853504461a4435c85531db23bb412f8e8f0492152c5df82ed178d0e36755838b1cd63c44780869d08ce340489e8b6a87173aac73580051ca20c34251831b095238ac23b84690316383416282a918ad0e1600e826304be029480042ff803a0db41498fa11b3e066c18e8f75041e00a2171c36b1ddd085e18b8309058907e600e80bf23b5042600e8555176d00de00e808f006d014620d8cf2804f05048aa402385fe0df200ec01d12ce0424028838507160e3c011889f090a121c44c889709e61d3423b8471030a0f0a011c01d12ce042402881f9042e008c171838c804700744b3810900a207e410b84e30b0a12e4013802302523e3c3ab87eb09fa106429e4023803a259c08480510a0a0f7c1e18022871b00744b3810900a221fc242888683f300744b384e3021201442c2838b071e10ac279847702a63e347cc879f0fd207e41c68395077e106427e92131bba14021cac01d12ce04240288585124a23c42f28878871b0424279801d12ce1b043a683bd091a418427e852d0af507e600e89670b0a0e3c1c5810909e611dc0a98f8d1f321fa43b2878d0ec620c423a864d0856138c1c681f90e9a0ef483085370a5a13f21c6c01d12ce16141c7838b021213cc23b81531f1a3e643f4879f0856138c1aa805109720cac27e837d08320efc61b41f98b0a21d42fc8876821300744b383850b0a0e2c2a38979021207e41c689251122121c1ca89170eaa1d341cc887907be04a47c74399871a07e43a6814907860e8a1c8c4e91f2e3cca1c6c38d03f2042400e8967090a24921c6c91b03f307e41c681091e3e0efa1c6c01d12ce0e3c6a0917d08a507e600e89670b0a25e41c28547071a106427e87e91f3220e42e08585003a259c4bc83850a8e0e3420c84fd0fd220e48fc87f10e5a3e64084838f03f23e3410b846b22fa257443f869d074107e60848979070a07e21c6c109077d07e644f864f1131042600e8967070a151c1c581090fd20e340fc84b9072107e600e8967073212cc4a681f9071e45f430a4399871a04243f4801d12ce0e142a3838b07230e6427e438d871a140c43c438d82121fa43aa8585003a259c1c2854709720cac01381a309fa249c058841910ae15ec1f0838c821300744b385850842009c1c58979107247e43268f990c3e3e340a9847b0cba04241c844218716161400e896712f220e48fc864d1f32187c7c6815308f607e432e842111091976235895e88430e2c2c2801d12ce25e441c91f90c9a3e6430f8f8d02a611ec1c284208c8718c48c0461f870a227230ac109111117ee39685e58656) (q (ReplayFast.packedGroup 6 0x1b4e1b686c30d823fec3628fc1007911b61b6830705320a6c03b846c8da30db4118820f0d7e0d24368807703324122368c3490d7e0db4118831d202e11b207ac34101e91aa6279866d0df20dd437946a582660ee2350c30f07dd1a5e27986968d3f0284232877c8d330bb41dc4441864e1102128c00504a101460288ce88d2f05dc87e46938b26356a345c0050ef11a160028f84895f133c257417b89ea05ea037c34500dd19e62a7873484470c4411143ed8a062a3a1dfc6ff077d02a61f680a88ce717244d9465d866a4162329c6bf1bc50be617c815688830bb43d142758d8209d218cc31908810c7e2a68cc484470c7c111464f89e640a411c849a8c6713cc24d86f28c3f13cc19f836b09471bf425185328c371be400446158c5e050c22e45f9896e17e44e1461386d61c0464245f9896e12e40e38a7884af1bec12b45f38692174439445eb8d7e44ca2e0c375064516b6081825c8993132442845a78516415a2cfc4c31d21167619584c30341147e30d86130a3d14f6307853c8b0b061423d457b82523f722b2d1310361157e176855d865a26c4364455b896e102619682f308121ea22a5c4b71c01151e75a837c8a870cac29fc4e309720df4748879f0f4a02c47cc879d036613f40708419022914f609492228a771384372440589ae101229bcec3074114b641c875104da1b92283c5950d6912be3178f9c881f13cc88743f18e263faa1c7c4e309da13ac694438b85da45da17dc1d5203d0b1633e842084370bb48ad41a586da08c413e8195068e0c8c14c829b0212057606080cd0051023e31e907e80c715ac851405b8f6a274a018c1cd04d20de411e8063063a00c41b38d9f04620cec18c8f7503520e0402d82c9058a07a4452808f00da0bfc84a821b050205743808b9116ba194c4e0415da12a177c0ca84a5063212ac0cb833b02ba06945698b61172e21543298763174e11543838ba8850312942558474834b425425284ab032e0694566865908ea2b3a10dc0011da63a942af87ef10020a020d2c5df094a12ac6e9815308fe26f440a89b482bb29ec5318a6f1ba6393c0a9847f14e1018e01883671b3e08c47d1821b00c63e4c6a681f7009206a4123815d0196034c3db81c11352265452d8c7b14b105760e6823100623e8410d83671f46018c1428f930092072417d406386ce0cec1c0805b043609641658231175a154c018831b00c606940e0841080c7029412c82cb0aa61b3411885ad02ba018c1c5431b831e09f217dd0830a2a1d2215cc5d10e15086e1b3833b046209747d681f500623e8c10d838f1f421d2407689be84b7269420d89a284370d9c19d8231175a04240d2c0652119016e118803106760d9c02d8d7d063a0c8a02dc03106ce367c118833b07020a841bc80470352016c7c981f703d20ae4161832309561294047805f034a032c036821b20c61a443558475030a096c7338e5708ce293a12dc2fb1b1a35e46b4825b1b210bee17d840f0f25096e2b285ff05aa096a10dc3670462016c7c9833b00620ae4191808f00da0694065805f0702086c283918a843708c402d8f9306760d9c01882b9064612740d284af07e506961b3823100b63e4c19d803105720c8c0cd81a5039a44aa02dc0310b7600047d081a500b614842e7831b0436073428a431b80b615340c587e4827b294c20d8a3c80b70d9c01885bb000208c419d8bad008e367c0c781a880630d9c19d838106361afc361831f0d8a001401782c7058a00c42ad825d0aa6016c32086ad0ba60fc4817405b86760c6c00282c506ce0c7c018825d1eea0b1c2ad85530d8a1b0c09e803d035100c60e8833b0636001416282c70d8a0c7c36186bf0d820d9c1c0805b006209f401e86350e15016e18d833b000a0b1c30782c50d8a1afc360836707021c2c779863500b614dc0e4852c8a6f1b143618535840e00ca296c1290d7e2d0c5cd8a6a8a33092413e40f585260bfc36180050ab603d41634515803e005c06b45138f9a06c210fc21f1c5914161ed8754847308e48824503838e2812280c4d7026e06aa256cf9b1e65128e01c86f282f710f40bd8478893719f433b8032891b1d741d044718ba2229a084c231021111b61188ffb02133edc084825c81d303a42f343b986560ee41d044538eae20c43f9442b9f323e32210c4f30ddd1076265862f2251104e3ab88311cfa3e9c36443e18df60d1436c43df88360f7607291c487b73e64799425789e2132c37980390de90946128825706450f5e046808300510f3e1a4913523423fac1e1c5c7006500e62b78feb0b5a00e21dfc66f08250a462d685710065046e08d82d305221d3c0b040a18b4e02841ed8401083a0f3c3e543bd907a210c3ab8769036604d673e8135034d096e2f9846d04b50e8e34590c90d0902a62d780a907ad007600e908a8733007459e4395803a47821c7c01d17ad0e3600e9182871700748e74315803a3e92186c01d1f110be600e911e82f300740bc42e9803a1462155c01d20ed0aa600e8a5484df00743194249803a3572123c01d0b3d088e00e8bba83cb007440741d5803a19e20d4c01d04dd047e00e811e811f0074047418f803a2eda07ac01d01e9061e00e867281cf00747ff40bb803a464a03bc01d22a5017600e914a80ab0074821403f803a41ea01ec01d20e100ee00e90408073007481a4033803a) (ReplayFast.packedGroup 6 0x3428b869d05aa1fcc32d476b8c021e543d487cf0dfa1de23a0c7eb0eae1fa47cc87408e8f02440c64741835a1e543d1819d0e720de47c68f8f03a61cd60a987348e331e5427187a3097206443a087190fd613f41c3838909261d7c396876b064a118c3a387b3120a0cac1aa837d1f1a47ac7c7815302520634049877d0f36090446481570f691df628e800d0ef91ed602887948f6707343a3477d8546046a3bcc6010f2a20344be4747864a06b43d1819d0e72074c3a3861310151d1e300886c864b1e5419287b50e8e1be43a087790f2a0c9427187a3097206441c4838709261dac3be8f8d02a61ecc0c68093012248121f4c63107d11df63ca83250ef91de63ca83250f6a1d1c37c87a30ef20cac3bec77d039a1eca3bcc1290f2a138c3d184b903220e241c381a10eaa1d043cb47478c021ee43ca474187063a32192c3250e8225aa192c79509c618043d184b903220e241c3914f0ef2124c3b5875f064a24343a38f8f02a604a4494873310d90c9631787a30f2a12e430d832503421ec6094845c8ef318044bb83830df23a323a0c7950d221ed43ca87a30e821de4481832b06aa1ec448c8861012614fa3bcc4850f291d063ca84851005180630081cd10c9180640a881711361e541c483870f46466441e91f909721af427083570f420cac1be869d0ef21ef43008740902f1e5427087a309720e241c391990fd613f43b1883d111e45bc428840711fd20560df8864901f0cec883480d890e2552405c79510ba121c4344809899e00ec36a48078252485a401c1cd10c120067fb902b00ce04723ffc29b17551ff6338866700651e3e09484ae8ca71e8c0c88389070e1e3a0eac4cf0db21b5418385cb0b8a075417d8f3f05511866195815b09ce144a306c43b0c1917ae36086f50bd60c1432984b10b5e3faa177c28b05de18623fbc5cd0db91fd60b8840e8d2b1a5436447f38c0205823f7c423207d14061a584050a0204fc01447ed82ea033c3eac1850809033e06180cf00511f4e37380388f9f242424389008f9b153c2a681a48f97108c79183f48f8b210c3ce84ba8f7f185c2ae47bd802600341c4838703260d543cb875b0f3e058416a837c8f73258424089548f6b1ed44ad848712891ed62428481129d1de61c483870326448c1b187788f672184240885c8efb240c24089008e830e241c381930efa1d023d8c2f105e623d403788e48f5f1c541d347a98e0e1be448647a786ee3ce23d1c883038e21923cac73912c91e4e2e890be8f2345bc20388508f1f39f426290ba8a7b20c43ab8e7d0a7a17da3c2c4ef21611e0e07384588ef31d6c3bac46b09151dce2ba8f4284af0c4c1858256886f0dd412b418183021a048b44105886e183c4198f230b76041482347718c1e1b2c2dd88328eb7064c1c4838709261dac0d8474b865a46ea3a3cf4d03620d5448647459f321da43cf884323761a748ae474186aa147428b883d0ec61e8424581b10f7e46ea39cc1cf10c91cd6094873381260632398c7631e651cbe27a913a8e530cec83a41bb849206ea38fca350836290238ecf99107213221f4c29307d11c661c383890ef910de2668b9b0bee04a441a8e4120710c7e266862f1e46115c6c484370b8a00ca129c58b03d23e4c18f8253046a18940194717896e44b488d46ef86ae0cb425b837d0d3a1a8c7dd91f889470dac19f84d309451bae3db87108dc31bfc2ea469f8aa616bc01945fd8cda29f22f5c313094a1bd22efcfbb228d15961b985ea89b707b43dd42e589a61b7216fc2e505be0c8a236c11900ae1c5a1dec057013a1c7a17bc29922e50b46036868483f719a414d82ea834b0d2c8fa41798a9e153436a40f5833201dc18e40bd86ae13848774055837e0db4118820f08da1b4c02a831d06460cf41018b6302f207ec05e86d104062e8205ec36d0462083c23686d300aa0c741918325034a3fec07a8203017a29d4168815305d619bc5cf42d186aa0b441de83bf16a60bdc5c143bd86aa2d3c5bf82f789d6159428942d186aa138c7c685130ec609dc5a840bd83260db4118820f08da1b4c02a831d06460c940d28ffb0bbe1b4410182d114f629dc2768dd322de37440a9883d108620bc17587690cea214453880bd0d7617e48f9869f0d950b461b68ffb01ea083c23685df040609541aa82d11ba645bc6e8884321961d543cf8769115622b40d38e7d0742214404e8119006a0bdc02b909c84ab080c5d141fb84062b420bcc20302f22b441b68231041e11b43698055063a0c8c19281a51ff603d42ef86d104060d5412a84db0bfa2d5c45588ad14da13b43728dd31ba213144218755105e06843b481fb0232214402b83bc8bfb0d5430b82f32376151c3cf902d14f5136e5aa8ba91e62435212ac35506da08c4107846d0da6015418e8323064a06947fd80f50da2080c12a8b55170a0bcc275851302a60bac3408b95090a073c5ce425596a20d5430b82f30a8e29d20bcc36d0462083c23686d300aa0c74191833d04062d8a05ec1cf14e501561b68231041e11b4369807703320c8c19e8255064a031c05e80cb016206947fd80f50bbe1b44101805515a205e408e82eb0376193426d8ba114ea17f441e86e1174501565b1805516f62d5453c84c303461d541aa836d0b3e40b41798ba9174a05a475c4055841e29d45a890d3171604ec21c816900a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199e1a3814102be1fca32fc49721c517764fa84bd1491176e525848714b917262dc80328b0b286c51b8a43083647121d7c9a7090e26aa13cc3d70319085618b87e680db13ec069867f04f201b43db82150bb61884316847101fa04fc09b867305ce0ebc01942158f6e055c33f87130d4e1612036c0d30cfe085413c813f026e01b417342e18942210210ac0d304f219fc27d813f026e0b9c0c28dc108f60b8410a85770cce14e40699184842b19fc0c2847b0aee199c29c818b027e034c1a382150462081442682648a73173c2e48032842b1c6c10a859507890b862058a271b8219fc0c2847b04f2062c069813f026e0b9c2bb85390cf60b82173c82300510b860698347032a082417082e7109a36f488480328a7319fc09b818b027e370413c80d3068e14e41188f0d00520814426825c8a7306f46e0865f08161ef42438a5d14be27d44d589e309ca12f21fdc4b70966292a13cc279037a11c407d42799b8219fc06984d5032a13ec13c80670a7206f409f81370e2200a41e983fb005e11bc35b90ff07e90fee033904d01a613541a3819504ba00141fd846f1f9d14e613c806709f619fc6e080d309aa0d1c0ca870f037a4134205813f026e177401483d304ba001423782d10a72295a1fdd14307f5197e50d8a19142e27ec38b89ea84f319fc0c28dc1068e06540de847b01f608c442980050cbe09e48dc48538462034c1a3825c909b40dc1e248478c621eda420c42f07e920ee6118487185d20b60028e48904f02bc25083d50ff9163e2c4858f0065206e33386a7103506ee1b981ba861b10d4186817e904700fc7da481789ea03c440b824890370f0c0d24819804a205e21e9118902b03041eb880d8f860632405cf9910723d3424581530c9a3f9c23d47cf84623eb41028e1d0f9d200e0bb83fc81370c9c04d47c382ea1f0a400c4b5096634423f9c15d035517a61a3819504620db43b287130bd245943edc5cd0c8d140605785008f9f030401447c985da18742ae439d886a13341ce47c382d600a23deca49149a292c4f8871714051a764ed835f1422039434e47b984ba09842a691148d3b276c50d8a0f0d3a2842013c347004d1c9610b913f05950b5e0f48fad04c21b346b0400986920022158d1a1023d077e08f921e819b0db410780cc83bb0cbc41c916f0ac23e6432a8f4505ae055415881dd03be1c92066c50105d6033414c80288f6b135c0a08631244247b420247b38df246841e79135055219ac90f4015a13e00521e1c5cd07851ea676185e481671fc419380b28f4740b43aa4795865a09dc8dd477d8662068a112c6b3044a1ae23bcc51520f91dc62dd8dce8ed73f0c8d2474f84060eea392c7250e9d1d6e3ab8f94845f08bc3ad47658d86405a236c34104c5001e003846c877b001c1de451f800e147a09ac0070269005600380148eb7001c3e1474f800e1f6a392c0070e490e8e5d683a28e8336f48859113053d1ce620c81048e331dc436446ab8526115234ec5e308361f2216cc7650f1a0b6220bc4e108360f3479980e50bc6105a32dc41b0bc647ca329c32d01c22f44300c79f105e0df42f5c6a30a95160e7f084ba8a3b0d8c35e81931f3220e416b87508a2f13143aa882f0a922122249c4c306c6167c7aa91ea87130c446e8412f800e185c02b8fb3173620d408c812f0e5605840d390210e9d0e1e3b1883d09163d3432681530b050c9626681f920710a462ba8800800f205400340138eaa1fa441781a71c1e13f2003c007113500360488114800f1e5427187a3097206441c48387001a001c35d833909261e1c3af88350bee1fe44a5400d801a1aec003c00712e10036003879509c61e8c25c819107120e1c3c38835001a117430785f712e100363d181910f2a138c25c83870712124c3af80070252194c90b814911d9001e1928007086a133c006801309e60e0c8d1830b0db2189c01c8421058a17aa01cc039052211d2185c4f3060a0c2c37a919d0c650e0e2798435099e1afc36a8feb0c720c14185863323361bd2006c60112ee0e0c1aa8325000e003428b865b1f321e7c85b850f0d2e147232dc7950f4612e428b832509e60d540038435099e3e340a990b10d02196c85b87a10eae068409484588cb710d426787a30f2a12e428e85e50f421d5c0d0812908b618f4473451d899e023c46f45178df225aa1c1c325000e133c009861f1209004e3008976801b133c30087a306560cc400686fd011e23ba006c4cf011e2382003c7a30e320034003832b0ed5003638c83550ed5001e38c83250f2a138c0d687a30972067439c876b06f2074c1c180930e8213f420c80070026054c2398f8d078e3e64355879f001a25aa009c7950f4612e439c819d035a1c643b583790706074c04980131c8a0682009c007064a1c643b586010eae1e84006896b0cda25da006c7950d22121c28787790d0223ca003c7a30e321dac19284630f2a138c25c819107120e1c00387550eae3e643cb87a103620df4009800c800f1e5427187a309721ce40ce81ad0e321dac1bc838303a6024c0d08129000e361428940078e721e8c0ce81ad0e321dac1bc81d30706024c6c28006870718043ca8929122a1be42438922801b0e0c74340078f460c94231879509c6180425c851d0706003400385170eb63a1c709869d0cb6062441390f71ae9004e300851d0026) (ReplayFast.packedGroup 6 0x1e8404d8a5b140a13a44f08773840626fa37bc01f01b91bb60948ef48dd73b7c13381568ce30aa432746679dbe045c77a465589e61be476541e78f4e3ac40f38a0a8c0728243fa82770742282a2f4cf9b2431177621a84cf0c5e115a2edc4b709722a7a2b2c4b909662a5a280c0d100d90c36338830c89433324628900b1541124625391de88e731cc6a1900b158d111e1a4849708761b643ed8fea887b05c427a8c4f0ee611da173c2310ac90b8637c849084cb012484142158fd61fc43968794834b1d8c7cc879f0f2904f606883f681bb27cc523899521a62962069c30521c9033633686a70dd502861a4862d0fed020e336842080db0b9c0628028803f1d3400f404f947a106c518401f80da007c75083711c761a042798dfd01ba0d1c0ca84fb0e2a04f402785f504621d9401983c309b63e0c0d2404f82ee15c423d402789c6137c4d2401f819a01b40138603003e0852013c4fb00da03346e0842d01ba1c543018027009e199c1d580830781013e050867d02be06f42798347032a125c24c847707560574069823122f6091c0fb8265009e4602069c15d068e03ec02186f5062202bc70e80288087010c2db84468143375c32f8666804f057c0a081bd068e05d4333815d0932062405080d308e61bb41e380271cc5034e27986f306220dd42f440cd81ba01b427986c109f6180c066813d042a19dc33e849b07861f340d2855705c210b4069826085c3135c0ca86f707922064041815d04c1085610a84d7037a13cc1a38dd708f2128421d843d02ba19541708500819b037403681bd09f60fec38a85db019a138c2ee47179f1613f22e0c6c10462170237bc0d30d3b17441fb467f86aa486209fc3470052057409f4655868e057401f813f827e06aa301c0dd144d176e4cf878713590376036866d09f6176c217842d1bae19fc0c280dc8bd303ec05791ef0f85176e036866d144a375c06e81891fae26fa2d2c5210a4a148c14f9050889b138c8e140dd837a19b427983470cbe11e4250843d02ba06ac09f8029007e02bc06e80fb04f61bda210c42108f5111e11a8262884329f4855811c85c3037407d86f70bde0f0c7db421582ea05ac0ae87d4803f135c3338175003e057c0a084f3068e19dc33e87d307860e5411a85b9094e063423b83d708c104f62e38ee3034904de12381a8824319dc33e83c3072a08546de40a189e6108405086f4819b06f42798347032a1354069867f1b8204fc09b8185019a0dd48bd85ed114e1bcc2e7849a819b38ec27980fb05ce033418881210dda375c170412188420b1433b853904c5033637986f5024246b2050c30f0c05009e74a8027012e42842a783c480db296c3a6806d23d2138427d8a31027a01b450a91e90142113451881bd0b4a1ed41a3819d0b0608c422381770e360db4066857903f603041e182628b4b135c338881b079d04f609e84fc888f0fb44d4844713e5160e51e865b13c11136050806d23d2285427d8a27089a06f41d785410b0617a4117c5a5090e08bc51f45a594720e444ef45838b06161650384871405160e2708583147e27d422384ba8b071384243911b0f8a28e22a0ca33090e28ba226c4d70282199c0ba80830319111e1938272876b194452b422f8722278a0f3ca0721aa27a2050c0a1145608bc05085db00da079c0de874d23aa28a41da8429a1661c6a1dac78713fa0cb46da8a21097a27b2139c3570fd236cc3f8422f814228ac0ca85db014228a411781e50526009c80d422f8bb601b4050814d09f610a40f381bd23aa268450e89fd065a05046da8e011442287c226845108363c920f3ca0d01431d3403691d50142298451b8a4d037a482c0f389f9097a20d43ce84bb1485079e050806d037a26bc8ea815f0b0a290c07289e70f9e2712050c5db00da475411e81bd076a1a741ab80a1146a26b44fb832703ce0df41768a091386080c4f283911481079e27087a50f3a1f9a050d1d50d3a111c1ab84e109f6028411783b30c1e3804417883509ca3e6441c879d205a214437281e709f908be4d189a50b061c5a050d1d50d3a111c8ea80a10f0e0cb41ab84e10f7a1f246da82d50caa195c2a5914d06fa37642a0879f0b4a3e6428e885103ae09cc04f822e8f9327fc50189e91402160c25e4787934e26743e4899a888f193433a91f9108a1cb405089f701362822050c4e123f2210c3ce84fd108a1cb441e883106ae1af4196854b229a0df438b81930e7e02843c3844713e20bb45014717934e12f44cd469d89c247545078717106a1e7425d8a10876b13842ed806d23aa0ed434e8dd70cce125c24a865f02a61ef451a89ad148216043f484ba8f7b1ef44d4469d828236ac27091d50c9a1ff48fc8235107a210c418879d0d3a28d43f3c4bb14811a760af8141068e152c8a6860f0b76366440a8262876b176c03691d5032a267c1da81e50d390ed603683b50c9a375c333865f02a6267c50789fb1422106c07543b589c2283c4fd8a1106ba0ed425d47bd89f63d343b188310a96183c1d947179426286425e89ea8bb71d34513874d00da47540de920b075e1c3c2ed85dd8e2e29745198a3f0b06177238bc4871426292c2ad89f08e1f297c2438a4c8bb706f41d7870f0756199c24b84950b021e7c2ed470f837a1c3c3268dd71446199a387c3af0916211439685db8bb6295c24386ef1425)) (q (ReplayFast.packedGroup 6 0x8429c843b0e923f9c0ba858281a308c489b829c804342342b9844f00620d9c118833d1fb2097c06880c50f860a743a48fe703fe00842c184ab0b490a761188fc5040a0aa414e806c8b0713cc373847e8ad3444414f426584620cf413245578b76165a087c6c1021d154e2798dfc8a8310ec3434281842e3eb2021c1e30e161edc2e890c100860a043418121007514ae01d83a90b1a0f1228dc4cf232d01ee0bb808b00f5078e2798dfd0d02078c254c0430501078e0f190c0891b0c5c11a82eb0cf600ca17bc2270b1a0872140c2eb0532082403641f583d21c920a8c4f306fe0cf411387e503da401c0f0820d050207d203dc08103160bdc0364047867a07240bb818d008e01ec843802503d20542132cfd904ca097a0fac1f508fd11b62a98260889f1b0c29c8544884308c419e91451fb1019620a836704620cf42ca8fc5012e089c002827b040e01943398fcb00661ff419186050d6910561b380310462184c19e908d0ae6035c7e18fc10be20c6c08486c504be034406281ff0f86081404b8199831a066403640d7a11a15cc1b3803104621c1c309833d05be14547e18fc10be20c6c362859704be0124342844f0406035a1e6cb2d109229a21e5c1c100210ebe27084e3165d0e7e2ca809721a20f141d58aa71d0a260c14c806d085a3f5a1cdc4ab045d0e36295859a86f7146c3b142f5806210a48808f210d69029e118820306ce00c40178707067a0b7c06b85911e42029c3dd40d7a1a2420406b8323004a440486e42df86ce08c419e8fd90466029e05385d2833306643bb4261a22e098215dc1e91ac23eb2157c82b073509e67e78c110b2a389c2ab87fc8467098c2aa825c81ef08c407b907d003209741318203228508be254908f064507d621d908f1b7a00ca0bec7fd0c1236f201fc17d007e0b7a0dcc33306622a7a096c3cd01ca04b2008c0111429060e66c84871985033619c80cc8303039422640d389ea05c40dd40cd8a3620f2047c4cf011d01ce27985c70b9a091c24d90288087060c0be806c805726444c38f331301007e1d7822f0e1d004600f84fb03a600ac0c08231068205c40af84f5037607d487d801080570044021827909f6007c0c086eb03a605c427a82f501fa19cc0668a27037211dc21d802b0d0614e434180fd0ce608cc03280d28057193490d86870e1e01cc2c28a5105e210644e08097005508ce7588eac837313ec00f818100221bac021827901fa19cc0668713144e055c32682f503a615d41d580d30b9e14e47e982970cf601cc2c282f10e6e2702069c15f0682034c0dc906b046600fc0fb8bad0065034e79c806d01a2034a066c0cd0ffa18d491586b884f313ec00f81810dd6074c0b8818102be0d0427d8c4f08f610ec13c80fd0ce6289c1d48dd70a7200cc0fb82330a02373a13ccc4f087605c423d88470e221acc35b86350ad600cc090c0fd0ce5010e27d801f030200440e986eb00860ddc3d3817102be0bd41a081210cee19f429c8a27055e0e3411a826304be03144168278855f1c54373867303cd04861bb86c102e210841d382af0e29010e20a81d2802313ec00f81d302e206040af84f5002210d40a490b108ee15d4021837303763ce400c82791e85010e008804309f6007c0e9817109ea42c4326921b009e294452d4043803e13ec0c081d30f4e05c427a90b1086a11dc2ba80d906820aec83581212106010c06f42bb9e861e9a039c7870e1e12348fc4053946e106c521402b8aea15a41e34011879613ec21682bb009e13ec00f81d3030205c40af84f50376051401581ad08c60dec7938f2f144e04640468f0900a60044039437b8302007c27d81d302e2057c27a81bb028a0dcc79c834105ea08c45d687150e260dec1ccc08d03190dee0b8843d0842125c25386e70cfa0f0c2dc839485770f2c00f921b0a820aec2c1870e857713ec00f81d303023a841bd412183a605c40af84f505ea0d0484987150e26461c3d382af0cee19f41e1906b21060e7c367863b02420e6415d87fa873f41ac8ff849708ee0eac01f846c855f05c41a08a7d0cbe11ec6eb85710b6e0abc1cf91fe879713ec00f818103a605c40af84f5079608c41b981bb1e72051471a8ccc879713ec00f81810796486c518858314b50f2e73c81d305ea1b04170866d0f4e136453e83cb055217b440b81451b55078637381e080d710d423a806b21611bae21a81491ff10e363d383a701be444c835838c88c346ac04b84608c0715ac23d44158f4e0f2e83591130cda29f40b8808308f6375c2b880f9007e16dc052846c873f0aec119407180e21ad20f3c4d307290786339849a8303285400f84fb03a628f437b801f09f61ef40c084cf07961bac0f087eb0eae3e3c094919683c3137c90d84bb146106063de89f3147a1bdc21a801f2436180c3e287e90fd61fc47f687570e5a3e3c04d81e70252038477a81e1073e10540c08a34882b137c1e6841b08291f1626f84bb14b20606193866714660bcc30b855f0a8e27fc1ab8181146d180e3de89f3147a1bdc21a801f2436467c3e287eb0fe21cb404d86028f8b296426f84bb0cce28c23dec01f13290f2e35f86f7086a065c27a84cf09620f2c51e87a701c20784627839f05f2013c3e346f78dee46a23c3c997090e264a37bc01f09f6074c37b82e1003e28f44f98995148e402c3aa87571072) (ReplayFast.packedGroup 6 0xaec08b8216889f1c743aa44478f4615fa220c32d04d2026c3cf8f990a3a1104428809f0cae1c8428f42d7989243520fac2d70ab207d2210c2ed031d105626191ea882319443d443d5879215ac1e04119823204d21e5c61705e603721cfc6ff22e10e5e33686e0870b054c3c24381896e45321bfc23700510dae5e3857f15250da613f8adc86cb133c366845e8643106c558404b8836012a188c23704f10bfe18b830905910bf60f482bb0ab20b2a17bc4dd09be348a17ac517065a36d428e824310910b7e0f28321014d0b4619683570dde18043d0883910621a548fc406d80da143a15cc7070aa104be7d9882f1f323d3409788508563133c8d18382853b0ca419389c68537137c2708cbe84f30db483a426588362c5212cc0ed04a303bc014413786ea13cc8bd85ed0c661bcc33b85ef0d7e08c41a480730786136c66a407386920dd41188d9f00e61274000831d0b76031c7c986dd035207dc31482a880e70dd41188073219a3e4c06381f7026d004e19c84b50025093e3f5816b1a5d08be86d9002843b01dc119420d883633d2105ca590fc6274a100c4df1fca05aa0ffc4df09c22c5a0f6c1e900ee37b423682ba83d70fb42bf8bc283c7266405c89d883c3137c0b541b99e6634ba0d7c435088d066625a865a831f0d6c30c417d899a1f2a0b5c4b50975054637c82b0827b0d048ac412182d61fb2087c3650e5104260088a4e820319a43ff40fb8cc60b4207bc33908a50376195854681af0d5428940d18672170a062c3730a31029e1a082fe80f70d4c1ab835515dd01b63ae911a80cb32c402cc41b1975012e1af818080930e5c1be40478bf61fc2021c0771f5900be55784fc804f28b42df89ce8043283c20d8a10803f080402580490809006e8e981b90c950046008833d003e0d9c1c08011003e08c427d80310036009c0178021006e1c2c1019026806f13cc13d8dfc805f05dc10881c903820d9c10781fb085214e420a84111fb1009e00f80110036084401881c106ce08c419e84fb004e01b43b2802f0e160f0c7ec825f1dd2080c0249052805f072401881c1067a083c07b80d6804f004400f801b0392486c01881c1067a184c27986fd0d2e37f43b78027009e0a6c27e81090fd602c43ab8787034e00da00dc01f002213ec00d8043005e00c40e0836704620cf438582b900421afc8138fd920320e14774804702ea3f0c25281e0805f072401881c10e0e00bc8d780dd086a01640cd84a51f961f0c033847680b307040179019235e0724018836704620cf402385cf02fa0164774825d0842094403282f480b33f0c02c829f212211d2023c36704620cf47ec85450ed63ba2017c1c900620d9c118833d211a10547e08fc30ae610bc0178539021204f412f80c503fe087c3e182050331010e00d8011003e00c40e08231067a13ec0e4842d009e010c385804704ca46bc3bc8a570d9a0974346824e808f0cf48468fc11f86063c084859700f5010e01881c106ce08c419e87070086099480c8779063a08cc2a0825c80871c1c1b3823105be105428a80a70e91006e00886fd0c26007c0e08367046213ec00d8021235e010c0cd84ab063a3f2c3e18ee900ce160a021c011038240640e484f3003e00c41b38231067a08bc2e0860908f244040c2882501b9006e008801f067a006c03685c08037004400f80310dfa07240e080270c26013c90d84fd0fd620c4023804309e6006c0709019035e18246d1401b8022007c01886fd039207040138613009e486c27e87eb1062011c02184f3211a0b7c373801b216244040804043809e486c008801f06ce08c419e84fb09b2010c1ad844d01c2423416f8f3701a2155c00040d1845e043a03dc36704620cf47ec854500364692036c0010aae0c72034c7eb005720c401540479356266c8ba89ac80870fec3e48a08807f278c7998a3e803f007c4df402ba2821d6a00fc0111cda004419e801f20e6289401f81c1012e4434188836b0056055c89b8aa7008607a4375922502be16846eb806c8087055c00881c901ba3bd476f8185078a19e423d403f944a004419e801f20e6184c13c838106d20484015c9a913c2296c51e84171461007e0088e6d005600fc03d802b144a00fc758801106ca13ec0f180470086007a023c3650b2a19d411381eb095100fe51280970056289400884fb007e03f4339839f05721c2c3db852b008e07a40f3820d05ed011e3db9191154e08748428e04807f0dfc553833d09e62cdc8038151041a164c110803f01a100de3be89f680570f2c07d806900220cf4015836509f6082c5128037044e164c2ca803f0aa61c2c0bb848d04be16ec1e180010ec900fe22785f4806f0824105833d06ca00140f681eb006e00fc246829d064600cc14c802907aa02bc12c85b9008e1a5c07e402b805601a604b8a2480572894553804f09f610b41e5802700220cf41e3856d0442087403481c92436145423d818d09fa1ee416b864d02521fa43f586fd1f321d5c01581a1242e0bf48fe89f88ad315b41e145418ad20942280c54108f5113e11a8d80853b0d943b241e18462422414f847909560c8a068c1e105c500868468573006208c419e80210e163f0415c8fc30f6e409c7ec825f0c8e080c89b8205018a087c073880c8043423419e8021041e1dbc14d82990a020422010c33d06ce423406885730462))) (q (q (ReplayFast.packedGroup 6 0x22623e8d6f0c9101fe044807f005103d674081e906923fac36b828507d6125424e86291b7a1bd4379856f0065038e35f86d11f4203bc07a402381c607741a48023019617447db81bf0439038e01180e3026207740ab86fd19a504c60e68cd68047073401140e3837e0e540ee834901c6071c0fd8847019617443db815720763edc30786f91a722ca455e825318d5038e1ca81fb164e136419581dd0692032c2e88fb701c632546938c2d048e31a46f68b5a81c70cac0ee815706f21c4c1a480cb0ba23edc1ec8b03047a0e2460e88d717f6123427582f10bca0ad406b879f0f42054c7cc87570366038c1f88c21097e47ac0d08131000e43ca1f8c4f305f10e2619581dd0692032c2e88fb7071237b45ad82471a490e260ee8349019617447db838885f30be48584395837e0e540ee81fb02ae1be46a943959a9e13640fd8b2703ba055c34883790e26040c61581dd02ae1a441bc87130206174406583891bda2e621c4c32b1a4a091c1798c668413108c3c941fb86f2008a0fccf9903f6214410480e103f23ed401442fb907a1d8c26442d781da465214cc2990276452215ec4bf0d4907760ee81cd19a50aae21a82ab0ce2189c76f42ad884620ca04ac095084604520eec44105f6324c1568d53057a345c2698bed06f2071c55d81dd18ce0fc472785c50b96351416b82f11a9e2e6431887fd1cf21ad42c5803285af2fb415682fb1926071c55d8d5303ba319c7278d45011e34dc25f835706524014748879f048214720eec2d71a9e0bb42d38d4509da0ca44b1900501ae1e7c3d08159107214743ab8789091608b4115900b03ba1e3c69b42ad855a2fb419482bd1a2e0bec649844109a6114c1a881c71576301c0ef8d4f0f3e1e847cc875710aa35140f3838918ce0bbc69b42fb8a260ab20eac39503aa17142e5862705520bea229c2ed05e2319c2868d4e888306fc59342ad855a30aa1f8c34524420fc220ac423231d0f9e3268802872b22c40ea88090c7217bc17d43078df241e430d862f20da0c1c18290310b8a047c01986f10ace1aba0f3c1e70b8a172c338849b0c5218320f3c4d323fe22c40f3863b0bde193a1c4c4f3086a3bd409481a1091e06c40a990b10cee19c4155c63902fd077e1ba86f920f2077c155830707120aa411c803287131be4310903083bf14a42f781de858b172c0f342bd86f20f6401142b5835a309c1238d20803f0d2c26b9167003d0ab613f8bec84a7086c8058bfb0a0a3222123c4ad08bd01ce1878039862e0a5c18d4025846e0ba2011cd1719a606fc59381c70072008c0128073047a08c44b18d5115762e6419684c10406324c2498db501621b2c2fb8fad0b7a1104633413d808604e409e407380e62aea012c0390dbe008c38884ab1732071c55d84c31aa230ac272844f1c0245340d38e7d0c1e0f9c09483b118ce0ab47a4402399a62e640e381bf00720244123825304062c9c55d8c9309da130c1958023004a319c17683b9036a035a011c0231a9d00963188205008600941d8425f82be010a012c025031d094e0df81c717da2c9c55d80b90406124c6494247837e00e410ecb2718560e4469241fb862e0e220fbc6f9058906a61a4823104be3edc1ba86c11b3e07dc0d485ef0bda091c24e839483eb0cc415a41018df204020f6c09104a61f92021c2310085063e09c8145005100e66698039037e071c55d84c300e6354c5938d2509d607d4615851319260dd43608d5103f6063c63383411b3e2e6410281ec831f0cac17690d301ae063c69b8153081e35120fdcd4f0a2a102416d834118cd07d66928d5109863ccc7cc879f0ec620c48a687950b76417c63341b582a639120d7c66f06ea08c40fd82eb05520c1c14c821c80e72fb403a8d50807300e4669403d82a6038423c86e722ad00e626c8d53037e114c5938d2500721be400481511a6e319c80587551f323ccc615810322e2324c15e8d44807306fc5938d2509d61afc6a7803906ea040c28a8c9304620d541a4832b0d7e0df42cf80d708da1e8405881531a8a1d5c7db823309e601cc2e38c670936402c8588d368073353c5938d250692130c6158f3301ca1d8c7cc87570f3e10542ce80b1025207d45cc828118ce0bcc805803d1a6e324c267828b036a3fac36c8d450b8e1734313803b09e606bc01c403d8692402c69b84cf1fd61b642e385cd0c4e00f417d41f586920cac22f82f3173207d463341518df20b0431885c702a21aca162c3750f6612548bd86f30bda054201cc039058914561188c3916b6367c021c2050085040e118837506921b4408180ef0ac63edc3b282110785114e0df845317da2c9c692857f0eaa3e647998c2b0a2a353c8b88101227114562bf87551f323ccc61583750a26324c42a8d4522fe2e642f68633056234dc1778c670d263412158c4350561144e1018b9889b70aa48bd4453837e1be45f68b271a9e02e422983550b3e0bc45cc8203192513660e38aba82033b2c3378645093e12542f785ed020200cc31686b10da912ee17991c08957114c5f6428183d20a02254c2f10a2112967d78c06891b2fec616846d15d511d61a481f488db0bc40c7445fa3760df41a98aea83b3075c0ec875088a730ac13f8cd28827185c19985de85b743d43a5402389da0d5432882f122ba20fc422878d0e5a008c16d42178672104a08bc1e91f5a) (ReplayFast.packedGroup 6 0x34ba20bcaab1586105c558455380d218c40b1827f17be0e445f94393838e1ed42d1406996220e4c2b38a6904fe2b745968341162a01a40f04393962209fc56e8151165e066458a4369850a053407a80f706d2154c73c8569072615ac1a0856f174229d45c0802b0e6115be04881ed0fca15b429c456ba3a60e7413f8a8317e22f845ef8f330ec61d5c41887f90a9515a673c83450c62100c17285cb0b8a00cc3fe86b50b1233cc1c88d0a8aa70a140a6855301e9159e0e383928ac7039451e45579a3e0e4469f4121868618c417285cb0b8a1ff473c80330242180c35a436981ee154c5348557165a0da413f8add0196045c568436980220da22abc84702b1154e0e380f7072700442d140f79616138c07b8cb1142a071c54d839319b6004c2a3cf990aa10e4e658863102c6337420b8cba81ef2c2c2a38a9b072603dc2a8cf33197503de66d833909721d8c3ab883101ee1fe43644547838e28521c9c403056b33741c88cba836b2a541c88aa0830320bc41a8f990e5606c40da8e7c82c71be40b140f58a8e05340e382b509c60d7c07a8ccb1572351c4ab84b9065606042a98d488303351c2438ddd1a6103d60a682b50a8e071c07a818107260cac25c835f0aae34b469582d11a5e33cc75080930aa2322a2abc32b09720d7c79980e50ec63e648e28757083647ac7c780b10252158c30085571dea346a2b1cd55103e045c5cf4557890e158a1c9c35f15822afc19686011f323ccc5584181829a0d7c66d8cd9153612dc2438cc30cce01940c08cba81eb0ad40a68547038e0e4c2ab84b90ace34ac1c88f3304fe355c3b18bef0eae03d45cf4567890e023c2b1cd1f07223ccc69f8f991d421e7c2f28c8c8aaf2afc243808f1569124e25c84b315690e4e66c8487011e330a1b5c36b19390ad61428b23050a05342a381c709f60ad438a8b0b06a62cac5348b2d09720b445978e3b160a0bc42f280dd23921e843d2860f16361d5c3ce84351cfa04a441283819622078458a42b5850a023c0fccb2b090e2c6a0acc3691615053603b8bf6826b1d5c08c40778aae01da07dc6ab070d02e6380839280ef11d414280b901f607e40a6807b00ee04d424983410d8e13ec38882b50ac62ff209ac1f9186602e4142847501f607e40a6807700f6159c0e38a8b09f61b1c3888493065a36d42a583810c1e16ec35986b903da193410c909b0e7e3d140aa815911521d5409a456789260d04363801109f61c4415ac2b51845124e24986c709f61c445fe84811852158e863901b0b2a10a2249c493038e2a2c24984e306820334068874b00561d8c7c682d50dc62d2460c846b81220ec62ca87e480ef07e41428475017203ec0a68aef00ee2b9c6fa81e9159501de24981c714ce033424091f915d22b94326815f1bae01dc08b8aca829b0d045719189181a0ec460283a50c6e441c5fc814d073a10d45448c010b02004a1d8cc0d13b6071c54480cd22de0d0425b802b0ec61fac42884fd080e300a0fcc475017203ec0fc846b0762071c0af866d151630546eb8077022e2d1a249c48102110ec6084848103f3308c0a4863707622d1a07dc47501b2124c23a80b9050a03ec6048c230eda11ac611815f038e2a2c0688c07175e01d428b8c3318363e647a28b471f1a2ff4048815303f215660a2818c89270a1457640fb81b22bb43b68c2301f611ae2408c2881f730240e38ea106aa0cb40c986bb175e2a2c5fe851701a2301c7cc8f8d05a61d4412182411b9502e623a82850ab202e46188151038e2bb460480fb151630cc24983e902523e3c3aa8f9910723e34245846b1851124e5fe8e4f185103ee2718151038e211c07d8a8b065630cc60d8bfd04e605ac60f40b988ea036414284750ac62bb46188c090ad2159c6148a8b0ad603ec5d78c1b17fa30cc05c849281f718c41a282930e3619d47b382c701f61ad22b5c631068a0b942e585c51cf21ff435a80330b162d1a2b4c6310df2058c61485678902308a2b1c1c70ab30a1480e876d08ea1ed44f2447588ea155e0e689e08aa30bc429f4475985e0a1423a8aed09c612dc2a888d918122a2c1aa832d0aa718042438f991f1a06cc08c87570ebe1e8441b85eb0e95046602b8119034115460e389e08a8f04243b6452b89c63e6441c8f451f1a06cc8b78e9107720554203852a88eb11d42a2cc2f090a30a223acc31011e20ea07ac09108ea0bf43f280f50c5215a22a0c0cb022914ae01a83bc8a3f0cd42be451989a60ae214fc60b053d14560458fd6846b1b040cb8ac9046a1d02282c291217a29f2272c1f123ad13660d3884901621dc2142c1bf050913266518485194d130e2f18cba850b07041428a14898306dc85740f79986332c07b8cda897f20c43ab8339034e39f436580b1025216ec79e44ad90621c62142c1bf050912ae1a082b4891f138426f8ab2891b108c082447d84fe2fc223cc0af05d10e5613f8a82850b0e54229828488c30fc4527445f84fe2752229c3f10211110621a81710e5e118462743f1890a295a1f5c341032e0dbc14984251b7236f40c3439593e60a140848389937e07a46fa83718902291a15ac63722d6441c35c86b3052e3fba142c3790ed903de26680f684a71f441378ede848b131435d8517001609147484247899a1e0a10ec3710cde07ee0b4884e83bb411c1e883f71de605f2098c36d1ba1)) (q (ReplayFast.packedGroup 6 0x7f608e83451df607f46ef8207017507f61b9819705d215dc11b83a283c704741a2837306fe18ec31482a90aa5062e2408cfa81b713ec0e080250f5e05140628b6f02ca04740c2818b03c61c5406f82a90c56181c6ef82ff104a480c17480db015d078e0b2811d030a05b427d87af028a03145b781971fa6377c165871501be42f434583c51449062e0128165023a070427d8e3d0f5d059607880f3031e33320a2c16f041e047466680f1031d035613d871501bd01161498274804b06f4012829301aa0514101818b042210940b282cb008a37841248f9e82cb062c0b78211084a1f04124839914490356012829301aa051670c80d902730dc452740d5804a05bc062818d02922912062c1710ab20922012c02503c603140e081e304c503162ec84fb009e10b402dc05b1eed009606a81e303820094062826318222892062c0d5004a0c84062818b059601140b240c583c603540e08025064213ec0a281651ac20b2c09c87110ad603120b2c1fd14760f6c35a4145804a05141848373031a333476d402581aa078c31b81650496293c2408a21012e165411381ef06e6065c00282bf20120b0c19180250319092e0b88249028a092a0b2c4fb01aa0594527863709022e2a131c4fb0e2105961b981711e7209240a28399031a10f44ee8497094e053e0b283f481ab053c06a8ddf06ba09260af80d281ab053c0f18263149e0bdc1c98da70292121421d843f049202041d284fd0832035451240819b4e0ba4014808123550e961ef80b1074910fe0f1843b02920bdc00b808b23ba02c41d284fd0832463c512443b896e12e456243a58a4a1faa1c9c1e3029e2914131c37309ea05c479c815f0882034c2d091cd028a022c0f783991e8611fc21d86411dfe089a0a7c14f04c60d764148a4484c7053c1b981711e72057c0698145031a0e646d782ca829f098c20c835d1b4e05240a789b701ab3fe481f849f01aa463c0c4808d03750d760f191cd148a0dcc27a81711e72057c06981450725098e0f1835d029e293c17b85f904c613f20a7cda7029e034a1c9c3991e8611f21aecd9506e605c479c815f01e203cc069818f0732289a0f1c6bf068a078c149820f10b208dc108818f0aad078e0f18631137e377c1a2835d01b60e4c27d835d03c626fc21686310642293c1d2848114410e9604b8fd68727369c1d2814922d609240dd9203062e11e21aec1e30c6226fc1a282c505ca17145128ddf06420dcc0cb85950ae6081c35a813902ce10fa190c4f502e2057c0dd8145201e0b2a131c7e91072158a0f1c1c109f61c4c0f18a4f137e098c34484fb009e10b47bc8e3f08ce3db2131c34509a61b6431482c50db6171429a42138426063a0f1c4f502e2057c0dd814503c6092e045818c83c7070427a815f02e206ec0a283731e7213ec38987e1068a1afc0cb854d009e10b406d8b1d1d8a3b0478a8263175a0c8c144854f091e0e4c27e81e313121fa4190835d0482092c3a8454f9ea23e447568bb50ada3de434d8f728a9b13ec389834509a61b6c36c85c50c5202ec2bc81711d5a11ea131c3171e76063201cc6c106ea367c1a080cb00720c742e04039868208c406580ed059a098c1198039005103ee19d80fa8a4704a42b3407f87aa0f242cc854f0a9a20ca026c0ed00fe108c08a80ef009a00a2076c23701da0f4c05f80ae8a43108c823403981de00e2171c5ef0cfa0b8a162c5210a460b122b9c207040a00cc0148237175913061a2861a85ef138417b4249898209222b7c4191fae2892280c6350a010b0637c82c08a03140415480de88d33cbc2348f6c86130c5c1848f668ad7431435945018c6a189435385008ad307c4154437f8e920dfc18b8f6686ff0dfc3a444e5862e13941114567866a12e40d045258eae486c29289948ac726d421989c48aaf0dcc0cb844b01760b222a9ce3d14f914960d3921113ad14061548a7c894709ec6b58bb488fb140423b441786763ea2166c23106820b321efc2371f69053e21a814e87b71494290868e8763004c01f81cd149d0c86542848714fd00fe0a68321002600fc0e684b5009628f21c9caa9090e2ab201fc013039a00fa1bdcac307222ac207ac4871a0d00fe518814d00260c840e4803f06f61bac4ca855706be138c2b181b301ee03d21bdc013064205340e4803f0a32023c52b84870aad00fe27984a30c261bac4ca8369148e03dc243803e86d335542438d3c8643004c14282d3839a26a215dcb150bc62cba0b1c0f71e65045e008898b143201d44e440f786720dea07aca4107222982034c391193d00ae4e8848713a9004e07a814d050a01a45278ccb16460d4c0c984e301ee345425a81171a921aec196827f17ce0d040e38ab900263e6438e802b03663e346a587a104d6054c1f28c070ea20b4c64841178c62071c55c832b04fe2f9c0a88d4b089e068c5c880b1057503de07b8d49038e2ae413f8be70196045c5c840f7908e09fc5f3406981ea053414280f706d201a40b1856707260424557832107b6014404983b107bb2e0420d8b7687b70d0427191c509fa03943f5802b1a590c86555832107ba2ac21c9c285029a03d41b4816301ee159c1c980688237046c3a8439389c60e5413f847d17b62f7c1ed801285fb0c84555416381ee01a4318808f02c620041c98553082e0f7c1c8844f05fa2e021efcd1d07be) (q (ReplayFast.packedGroup 6 0x2ee02281c9030501360e48a14805701340158045033a071c4df820301760ca41f6806d14ad02ee0268045038e26fc10181c7028207248d880bb012e06340a983b52135013602281c70e1d00ae02281c700550116012804d15ba01340228a82819b12047278bc080e32f942408bea808b0334038804d004a047c5e58045097201c402684e309fa10644e98b41031f02447eb8bd4808b0d54022863109c613ec3f487eb1f321d5c0d981b11f1e03840a9812907de063417f830f03a604d60488e3081ab013c27e407183de0136012804d14d2009402680cd01aa063c09a807103af2c6c2408b2280e318c40eb8b2f16222c3c2bf875515a220e42ca807083af07fc5874135809a009458580cd01aa047e1b387070a15046e1698b0a81ab009402681f881a31214591404d819a034408f804d156a04d4022832909c612cc56183ed04e6393c27e8ab9154a07fc17e404d823e03440668269009a011406a8c8d023634fa06ac04509c609a424080d50236075a022c3450d7e01141f441d78c62324464181ff190e15fc5ae87550b2a20e46fc86b482371af425c83550652064c07a87550f3e484490091bb048204a41f782890f360c0c422876909160b547c640f589c612e413984fd06aa14ac0eb851c81ab342c6a581ff1a3a15fc3ab824e809b047c19480d109c603341a286bf009a34ec69f8a470e8a10447c68cf9191a054c04980450319013608f80d1019a0d1435f80d5090e120407a8d571a8e013464b829302ee080c02283991dcd01360af809312d212e41aa832909c609a413984fd0a561d5490892010afe02c40948d19031a0134076811b173d047e08f8a9b039a265208fc11f1986078e0e68a46823f12e406884e3019a047c24081e3039a332c65281ff00b332c42bf87570fd6016427e41ff9cf218c41a282c505ca17143fe81e78b1e1ad20f1ca5b142a078c52782b90afe125c24a8ffc83c7285428c8a30823f121c0c181cd14ad0346066818f026a03340c780d106aa047c69d84851a623a840f38c8d0952344208fc4b9019a063c27184870902351c0f38d190afe1d5c3f5871681a3033408f80d0831f0dd437c86310a1a077c16084950dea1eb435c40d181a2073466140d181a2284a08fc4b906ea138c066811f039a063c37c86310a1a077c1608bd9092a019437a84fd05521fac2aa87570a3e0b2a0c7c0cd023e07340c1411f890e120452786a914ad034637e8416819b034408f80d1150607fc0c780d103c6274c5f0835506f2138c27d80cd090e2fbc5f98bd50916193409841ff81a207fc541421f8b2220820ffc18f01a2078c0f78be101ee12047c6815304922f9a0f7cbe1090e2fba0c5c9d100561204527818b1395078e06889d3039a2f2a0c7c0d117e106064bf86bd0059034601280d114d203440128b2d01a2009458d802501a2060427d8487135207343888b2b161e073401281ff019a2c2c5978ad122ba165480a4181963607e42408b2303162c3a068c0d1158206040c780d1156e13ec19b8995039a1c4454d8aa515862ad42408ab903c60fb46da92150c1e304453a418f81a206045528ab50316120455c418181a204d655f8487156904c604983b30302457a068cab70442034409a818f1a7a120419a84e304d2336c6968a5912de35246ac8d0906aa057c0f18093193209cc0b584fd1a3614ac0768755242248040588129009a06345d0811b83de1f0a068c135031e087c0688cc30a2e34fc17a813119190346150848101a20a4c1b681e31a96374428b40d189c6034407b80cd00ea0cd40c9822706aa145c7c6837d0366015c08d8181012602445b6411b8d760cd42fb88490c22090c08d422789f61c446588ca519ba31f465d8423091645bc4288f4d05aa101c7a84221956e04d40c781cd14b2073410fca470d76033407b84e3032628f452d916f10a2103420384fd0fd21fac3cb8757089248020c7c18f1a7a1204684818b1a91063e10f8221044e145c7cc8f8d02a60f94124818f1a622154646418f80ea120468a8cff01da024c0c68b91040a063a124c66d031642cc23d422799861204652818b199508865238481149e062c512421f839a184c09c4135826a0da410f84fb0e16105c11081830a2e355c41c82f509160f9c64b4221890e330c1688d3e826b04d410fc21f1a7612046a3421f890e1214698413586ea13ec75084f32352073438a917f0de617b424d8369026a325c103c487191904d619a84e305420d6c0c185171f3206c40d981351a7603d43498b9e826b143c24387a1129204d20fec41703a504c6149813083c719d4401418b9cf219b43e88d9b0551059e20c8105009d059625b84b9150d0516240848517c5036e41884bf0c1e036a08fc02515b9036e2fb921514c903561bc8025203903165c78487174d02ee63b848718fd022e0ad80d6810334d458c8481090a393c6474045841e063c0cd8310804b06fc01280450e9e020404580f101e6063c16580bb0b6a1ad4335821e817701140128165011702043a78373023a05b40c282cb05fe1d246f3827d0bda088408f86b4810318942804045837a009405d81c109f6373407880c5068a01142518097011609240408a4f090a062a062c1c1004a13ec06a40bb837a009406d8345028a03140b2811d02ce05b40c281e303fa29f42f785ed0176155c16582970ad1) (ReplayFast.packedGroup 6 0x1bc15080250762120403b802b01b20332037c06f00e20a840128077013202a413f82a1004a06d403b40a9854200941d8848100ee01141af84dd179e02a408685f70c1e09fc150802500ee00ac05c839101b232da05cc829199102a6150802500ee09fc1508025008a01dc67183911979026602282a1005600941d8833b01320a4c8b58481039a264c19d829322d6292c07d8a4c81330a8401283b109020cec0388045005601dc0f1916b05120734114835f0326026435d83370ef61d8c0904099a3e23262038c2a1004a00ac1d880d9015101be05c802a808b0a8401283b100ee00ac0228071090202ec04c806f019b09fc66140bb8c620d1426086f90806143416086b9092a1eb437a830f23ee3d9c6b9827f1941026603882a1004a0ec403b802b008a120406c827f017631da038c2a1004a0ec4240807100de2f82038c2a1004a0ec4240802b00e213045f0407180560a8401283b101b2118c0668070808b0a8401580250762118c15c849d092a146438385270c621afc35986b924561eb429980990bae14bc2d8810f0d1d00ae06d82a1004a0a14015807704fe0114585402b854200941d88107090a046c21d802a82370a8401283b1090a011403b81c708be3362015c2a1004a0ec42428045020e01dc01584630236051452b827f023e2a720a2c48504fe337a08fc4c900ea1234659411b854200941d88485020e01dc1af802b0292110c26e88b717ea2a1419c810d0bed041e6ee802a81b70a84012814b0761023e2428a16808b0734150802507e20ec2015c2a1004a01dc1d88463008a00ac13f8cc0805707340154045854200940a283b080570a8401283b108c62912012c02b01b2023c012811f038e29a4015811f038e023c01284b9008a059408d810702d62cc4592807509ba2c4c06d87eb03171ce427e416b8056047c08d8107011e0094068411b811e00945958165008a047c08d808f004a12e40e38b050bca1e843ab88310a920f320b2c045023600ac08f808f029200945708adf15b205ac083816482d7137c19584b9237e2b540c590050aba10d43d2860f104a1e740b58ad683172b7c0b2c48515b5046e04780250235023e01580d9011d046603284fc821b20bc41a8f990e56089a047c11f038e07bc53a802b0542047c0e3808f03e20464037816523a6110c0c5810d0445062e6aa84851a910596541816523a60d5427182a10292110c22e860f03161b240868211105d062e0c58be8823307c404781ef054200ac08f81c7088601148e98119040a1e7c3d08f990eae07e41f68855157107e61118c991aaa11b46a4411983e20a84015811f038e01148e98355011e138c221816517e207e47c681b3021a04645428485150104661aa84e303fe046430088d0840b29d45cf85e516b907c6047802b023e071c0e684e3040a01bc2ed820b09fa08840f88419020a0192105c02b023e07340e3820500de2f2c2ed87eb1062336c90a860f0fc62a6c25f8cb0840b023c015811f038e0734271820503e212e4022820b09fa088420c8075020a32cc2428cae83e32a742428a98811f07bc150802b023e071c221808f020e07c48e98b411742043453a8223896e0d542718517042307fc215410d82921d7c41b88b70a95041e0af814906da083c0bb8803042211740c6867b0c7e04340428107044600cc014827d0b6602ba0f8c2a10056047c0e381cd011e176c21a84e30292110c5e58cdb066e07c441788351f321cac63e8a9b06b6089e0d881ff9f321aec0c981b303b204620f8d2150fc6183c4128cb083df00ac08f81c7039a052427d809103de07c4101822706aa474c1218241031a054c7c68f9903fd09060fe879f1f320902121c35503f209066c28f8c844f176c2718205041613f420c818d02a60884113882f1f3206c41ad8c79090a31fa113c3370fc61c646584221999e121466f420b8fd23e6463e8855199508165e68485179107c60e681490c7a1f847a38445059e37c417f8713061e0a5c14a81f105520c6c16b825083df047c048802b038e05240478203031a054c0f7835523a63e347cc879f03f207f40ffc6010a2e2afa0fecac1193217946aa41f99f321e7c8e981f90c022fba0fcca8717ea17945e241ef823e073401581c7011e07bc27d8715086a138c0a485db09fa2f2c66d833703f2209403241f98c1e18fc31586c9105e3e640d88f4d06b6320427984da83df138c3f48f991f1a06c41ad8c7c835718dc22e411f8056036408f412190aa281208fc02b023e0484230418b890a2fd20a5c48517dd04862688149232d047e4df80450056009427d81210e161c5408f84608243009427d81fc823f047c37585d8823f052419d82e3023e04846f882c9240607c414b82a90b91048631f862b055200cc89085b9040a3f7a08fc4e50c560bfa022cddd005701140e38025005626a2067cc810177393c2408cc8805701140e3802b027102a62408be0805713ec0128045005602a40e380bb1a26033a05dc15f02820d0c0a584d50175033e271804f09fa1fac418820b1461030e2408cc2817706ac06180cf0f86017c0c640a98282135c7678405038e18c432183ef24420bfc18782970aaa02a405d81211dae0c6a05dc4f9063100ae02281c7008a00ac05d811f137e29140a08ea10652138c5138097031a054c06b858505e2295a08fc1c70315))))) (q (q (q (ReplayFast.packedGroup 6 0x306c1018c86818700940618c5d03c2317a051cb1d0146138c01d82fd09f902e602080b9019a034c5f084b909c6402c24387570fd613f420c8b41031e2fba078c0911fad034e02080b9019a034c13f8c2306560d545c58091040614fc1768c8c81b7080c64640d389720d54271900b21a6121c24087550eae1e843f5827f013613f406980db103e30c45fe86551851036e06d8b9f01bf080c64b40db83be2e841018c98801f1d0c40e800e81a7138c7cc81b31072034c60f8f0f1865034e2718f99036620e406986e5205a101c64540d384aa326a066c02518c212e427180c309fa1064243802518b231b40498fd716a1030e19584b9004a1fa43f58f990eae3e340d0815302521d1c5a840b981722ad40518045090e02b43d08831097a2afc0ef8ac081732ad40518041017202ee1bd8a8a8173010401d84e3096613f41aa80ad0f3e3e6441c81b315863c3c55840ad813600da01dc7f10e5a026c01d405b83c22c42020c017014a005c020805b1636402c3ab87a101362b441018b04814b0564576408da0162ec2030c57f0ace32b40998c4280b7005c5344041804a2bea01dc045006f29d410183ec8037215461d4019841e0db40fd8028802f070405c81bd006e006c00b81bf003213ec216804f0bb200ec3fa871500b500ee00b81bf009e13ec216804101e600dc07880e700360064527850500c2029404682e908d21c5401d845c814b03cc052406189ba005c5578019037e13ec0db84fd08d21fac3f887150e5a1d3c030403b807609bc53e40a581e2039c6664041837e006427d87a7149e137408e816f002e006c557842d009e13f43f587f10e5a0104030c757004a27b41b5809b1409006e0df801709f600642168037099e006c02080f101e6039c28d84590186463a020c7a7015a047200ec4851a0d006e0df8a24802f070401b81bf003206f401280170fea02943d340178172009400d8019037e00dc27d801d05220d341bb84f70d82010408e80f101e6039c22e803b0dd202ec00b8f70807709bc088401d89ee29f43d7826f0152117409d81850375006e0df876d0032006c148837709ee00dc00e811d01e203cc073845d0c72189c1548239007639d40308ff9078a030e21c83d680c3006401b801d023a03cc07880e708ba18e431382a9004a006c06f8061037e13ec21784911ff1007600d80190d8213dc0cb8037099a00740b78b6f1df605b401384a70aee2cd205dcdcf1ff102e60df876c808313340cb816d0246009c2258323094e08dc07382e908ba19e4779912f07e601048c540ad82da06248c7401b837e02b43b6801914fa047401b80f301e2039c00d40ad803229f401b81bf030a006c3b64027899a12c41e98246803717bc2f6803b08b900660e080c3006e00640df8a4f037a02b45578025003613d40b890b10c9a02ec05c871f00420d5c8fc883d107220c43658027083627344f7898f032209dc15382448173030c01b8019037e293c0de80ad09ea05c4858864d01762abc5288117141d02b601b84cf003206fc527843509ea05c423b90b10aea19340de80c301761384012921b019a02b475e8eb101a60d3c1b9908500421b8c22d829d017215ec41e40ad89ea05c48588197086a11dc26786bf08de019c05680e70a35033690d8435233e013c9138a048187070406d40a5819a030c21a84f502e211dc03380f91dbe0f4c05286e9225d036e01b81bf0032293c066876c81a705c475e834f23f9033621a84f502e211dc1b98f3900ce03c412340c3886a13d40b88477216215d40cb86bf04760f4401d817e817706fc52d40ab8ee61db2038c203168100660df81c10eda06fc03887731409005e2668019002e051c123818d094e0104046814e80e306fc0e0807114b6026450a40a9828e1172051c025151902261768244810718bc04982ad08460f542e5831e806f06f405d80a3037e009406181c10f4e00dc24380890106285a044c1c10f4e00940448a16806f02a40df80c301461e9c0128037050a020c80587570f42121c4f1835304fe48644ea40378152030c0df80a30f4e0094044832b00e2402c3ac87570f161e8404d803706fa0c040fa8a070406270201bc2f3006e281a044c1c10d520d34066408382e207041bb82e10cda17f4041834d189e02ac044839b0a0e0eea066c3770e9e1f4433680ab0736313a061c1bf0902293a051c0a3017706fc52340a3837e028c0e08a14814702a40c884b3037e0cac05d8285201604cc3aa87590eae20e43c587a10fd6026c2408a4f02e2030c35e84e106ae47e486a84fd0a7619342b08c4f08621e5c2d583ff14020dbc17582890ea2028c13685e71022204c39187dd047e19842ff82b681870de48f140bb815206fc3b984b30902293c05d84e100e2402c09987550eae0ee441c87eb05da0bcc8fc84fd140e193420c817b01a626fc28a8a248177009405d87570f42030c04d8a0a818700944fc40bba01627e205cc98504fe261a054c1bf13290266219875d013501de17682f3152101c601289f280df13a46964045872a2a2a015c43319950096150802500de00ac142804480df0734150802500560a144d4404582b201da015c07100de01140a0802b004a06ac15083b100ee09fc0614071808a071c1508025076212040228141005606ac4e8406f83920116022802b00de036455b406f80e2) (ReplayFast.packedGroup 6 0x26a427189f30902293c309899514b6402c0668a3c804f073400cc019004d007e0678cd0803304444e98111003e009400c89f3022e1e943ce81e11479045e13f809b0232278200fc01f022228c204bc34b0c3501ae8f286c90c3a330a00fc01f004f044450a401f803e04444e9401f8032009c00f81112351009e01381431de9009e0888461003f00640ca80970d82045c279866d003e10d40358026803f044400f8a59096e044400c802513e6291c30e855f0eda04664df82030a05045e08b8025003204444f9876d137e080c27183290a06411417680d6812f044404b8a4f003200944f98a5b0eda1d3400f8117022200641fd8a59148e187425e855f105e40b42814097803e045c27181110032296c3b68e4f0a0640b43f48a59096e26fc27e8a25012e15ba00fc0190222009400f89bf144a165462d41178222005c4d44111838e0062087cc4d090a311a083ccc7090e337a080cce31992434c62840fb988a121c62640f986c60d7c60640f5829a402c60240f382d20a62074cb1b0fde2c3a073c0930829006600b84fb0032074a066c7550eae030c904404b996a012c60540c997fe329c799876122e901a60348bfe81873e6441c8790817f471413891f28173303c676839119c902a625a804a80b32bcc0f08af4808b156c60b404189723e3c8f581290162003408a807d010a062401482990872049c18783170e91006600c804500b2010454d8c0900c332c425c804b1975010602c80450032010454d80831996018401d8ca480c30ad46044059808a138c00c804100c212e45e5805901da020c66580a51949020e2428cd9194a020c2468cda811305cc0c6406180322a6a022c0171616006602080610032011425c8089175e02a45f980b917b6012c5ef40b981722f9c01d8bd4817312145f78bd5060e12345f840a9975e0e445ef40898082018400c8045011202e406180bf007602a2061c463017e123413f8545060e30c205fc27f1829022604480b984fe307c60d82010afd02262668089015201c40528423017e0f4c1fa40a984fe30a2044c48500e2123413f8c2f010630c2038cd0b19e60e4460a403b8126108c1e086c1086a13cc05283ab0037066c013401980c20d542718041004a09a400c803b0656006c5dc88cd17b602245f3807117e61a5c5e182ed0136035c2cf879f0f4a055405b8f990f3a06cc0f083bc80e300945dc8269017201c2044c02517721084038c0711785006e1aa801b0186032404480e701521a5c68a80cd1a8d039e07380f304061a5c5c8408986aa064c176809b011214443d08d1b1a2a1d5c7c780df8252146a064c0c304d203241aa82ed0172144468e401b804a006c21080df01d2039c079820316ee01d45d040f3990e01d464c40e9890a03d41018b9e81cf040405440df804a006c21080c98152080c5bb8447174502a66438c8b040207aa00dcc5d0afe1d545a88f990406006a01dc019004a2a34555803b003b0784558401980c201040738019003a2fc42468bd4803b00945dc80ed01e602a45f380a517a9006607380610082037c0798019003a35242468cfe803b133421a869704a63fe422b81290c1e159c5cd87570f4207f200cc0ed01d21214210801d091a108c0ee8d55193203243378018803b108425c80ed09c6342400e8c83042a19bc10e84fd0032083c20c8147064903ce18382ab01e6024c2118e3f078103d62428421192d03ce00e8cfe81bf03b407980f501be12340528d4881eb03cc07680e906560d5406f8093010602946a382f30a7d037e07680df01d103ce07680e9090a02a406f8093091a108c1e48d550b2a2e8206fc2691a1602e4641820316d902a624280ed099a09a427d80a90126108c04183d507921c4c6ab81790172037c2cc40a9890a12e413483551a1633cc68380b90c5e320c05480190c9a47e48fe909b0e7e20f42008465233103a601280e918ca029462c40e9890a31b462c848d010631ba073c0610082009454680e701d22ae415582531582156c55f40e9890a2afc552809308463f5c53a40e780c203b40208ac301ce2ae40528aa481cf393c01b40a58126108c77a83c10756039a030c017014a010400b802515f62b745348061162215fc3ab80a38fd60e02030c061165a02362468b0e80c3018459184b905562cbc0468b2b05e61bb41dc408d810612bc21481290d322c12030c4851656020c587404180c2010400b8cc3004a2a6c5858c4b1812402c2a3875480c3010400b80a3198615940128a9b00c21d5c3f58b0b09c60462030c0610119028e02080a31985036e7cc88390eea3d32051c0410aca005c54d8b0b09c6121c2408269004a312c5e58183065e402c86987550eae336c7cc87eb03be13f466e836310a2028c7a6400f865612e41aa84e320161d543ab844f1f3220e407a87eb1f1a06cc37284fd09020a0c02b8407001e1dfa069c1a51e650336179851081730cac04d80f50f3d0226195828b0111022e176808a814720e402b81930d7a1b9437184070ac202e43a880a30a3a0a3c3a940b9845608b407440a383261af428e8751051a0582020c0410172028c06180cd17b62f8480587570fd607845ef40cd808202e405180c306aa0334688827f0a222e2c61182ed01b5033658e80a30186138c80587570f421fac13f809b09fa03341ee8c1f0406322a066c1e107ba)) (q (ReplayFast.packedGroup 6 0x12e405a8b2e8153009c00c81bf046217cc054810301672c5458280b300b502a600e848705e606fc25c8b2f16360f8c1dc80df1645015e68c8d55020a434c69d4019839a033c00c8d2b023e046402b8019002a009c0548d190902032c69d81490fdd033e00c8c6d0032033c66c80191a56007402b80190972009c0728141015247146aa8d1908321e4a067c019185d030e19887eb131a1fc202bc0c30033073400c84850232312c00c814d00ae121408c835f09c60054049802701f231740658423022a038409781b31f32033c637412f802a108c3c9802681f302a462f4061890e2bda02bc019037e121402b4019839a03e409780150032007424380930192330c0308485028a108c01d8105199d051627184b9009601947fa8fb280c3009c104801d01260324030412f839a005407c801d01260324604404b809632f2064c355019103e60e68015037e2bb458584871636007425c835324321e843ab921702521e943ce82f31d2202c43f78380803307340978019029a121408c8c710722317a00cc12f01f2051466e812f01f212140a2801d09f61c4c01380f9097200640ab814780ca1e642618c08828b007400a8093019104be0978135090a004a09ac1bf15f504be0978135037e2c2a09ac135003a0f2c09dc1bf165904d609a812f828a04bc1b0813a828b06fc03d413589f61c4c0138157003a12e409a829b00ca13f43f48839025e1b94261813b837e2b8a09ad2190f4a1e740df8380825f06fc5864019825e0e4447e8019197904be4698019181503261798542808b2bf41688afe802b341c02280150276073405d80c9194a138c00e84b906560d546848487019e04347cc85f71f1a1a8c25281fe819302ec652801d090e0cc4013837504620d5417980c9025e150c07081348277005402280bb09c6009c118801d0972040c00085f300a213f43f8872d039a31046038ca48193138c1aa84ba808b341c05d801d002a05140e681470542011409d8c4102960324654414b86be0cc4271855b2382039467a4145839a05140a3c485023231620a2cc15194a02ec1af801d090e0cc401384e3002a12e433f82f3090a1e9406b91c10f3a054c07284fd19e213cc67782f900a10506195835f09c63ccc072876304ee4702064c0c9193d04ee243812f1942121434b8ca2825f156c2428cfd0d2e340a022c04517fd04ae6778c130152339a093c35b06aa31fa092cc4b0bca30ea091cc7d19860acc2678365237904860df8e3b01a1030e0df8b2a802b07346858d0709f61c4c0618027037e007425c8ca5161e0cac03682d106ae320c68480e30029030e0e68d0b1a0e3f2427d8713003a009c05d848502320056242891f194a316400c80151a12055c67440bb837e2c3a05bc4e1097214c205acb0b05a22cb203bc0e315f501ce7d98cda80af0ec457d4015882212e4242832b09c21af40c882f321aa3a441dc80d723821e7c05a80b70256015c3ef81d9002901265998dc915fd00de1b086bd0a5900760e681c7153601cc0df8a69003a2b0403b8037155601240928a8a815b12dc35d835509c6064c19391c509fa09ac3f587f10ef620c43968e01054a46ea024cab103c21fc439680ac806f0c9c01b8a8b156212dc7998763154a20c42118048806f156c55f84e3064e02ec55a801b1572022c01b40bb804e12dc240861d1572157c55287d10cda0fb46eb8177035d01de0df8a6900e600745608ac3017612dc2718327004e01dc27e82fd1562106425b80c3105e012638c84bd156900760df8a6900e6009c27d8349003a12d42498aab01961edc2e881571f6e099c0908a8a803b009c00e8049151604840928aaa82430d540ab86f915622afc2f48f32803b2b0c05d8327046217cc555801d00ef1fa4139876707d901261aa84e3064e08c40fb81030be601dc17e804880e701cc0918aab024e01cc0908ac1096e2a34013812f157e0b4409d8ac2825f009c546812f02771b041ba8d9f008629d2097c027151a0b7c1f68123155601cc0908ac1065a2b0c139801c824701cc0908ac1096e2a340138123023204bc2428abe825f009c53a846b1549048e065832d068208c401c8fb7063a097456185bb000a453413c8db507d90486546802702422aac0918127829a04960548ab08247009c00080e315860fb47278ab904be0fb47278ab910161fa400e41218682032c2e888471f6e2afc242811880e706fc53440018d820dd40638d9f035209642dd85cd00e600047d1406780ce0f0200dc6c109e610d420781750036091a07cc35501f1031e06382cc807f118c01f411f854211d208ec19705cd005e11e801682330a841d84117824a0a7a088c35905b1033e1968600819b13b43a24075820a106427e87eb0eae20c408c4027804e005c4e940199fe604ba00bc019004e005c08884b909c6013c27e87eb0eae15fc51840198032009c0888075019e295c52c8667022d00660138017022201d4067801914ae047452d84850972138c51e8a4f019a148c77a411d899a187c08bc485149d018e04980a50782018c1e4407f884601fa03ac017022212e406784e3004e045c03a816709fa1fac518811b8eae20c4266811989b2085a08bc0cf0032453c0138a58822300640e480271329005e00b80271351033e0678027148d033e0678027234d033e0138019039200642598017004a) (q (ReplayFast.packedGroup 6 0x10420c80490126039c0338114809301c40044041804e032c00e84e3097213f43f487eb1f321d5c7c68f8f02a604a40c68113207d00ee00480010076010420c805107ba024c024405798a6106c62a4041804e08c4271801d0972471427e80e10fd21fac7cc87571f1a47ac7c78153016204a40c6811300ae02bc0204057894e126422c403b8012015c01f84190002009c27d871100a212ac0498059009200ea02cc14d01f2317201dc057007e0d5400e80590126150c5bb841b170a2df45c380db0075016605c841b16cd00fe271801d097213f43f487eb1f321d5c7c68f8f02a604a40c68733012200fc5b840578002009c1a4903b0ba2004c00e84b909c613f40288093083200041ee80498b2a38fc1e34013800218bc009801c808f024c211804582fa14841fb83d50c461a7a01ecd1f184613a469f403b8eaa20bc7e88f8e801306fc5858009007a011401382310be6032c00e81bf0176024c21181150076075c57d80c702be0962022c027046217cc09d801d037e023201ec01d004e00240df803d008a2c5402d87eb1f7a0d0458d90d315f50116051803f8eae20c446a8f8e807b00f40df8b15004e00740df805b16361fac3ab900b15a204f457d403d837e2cb40df8b15000218bc00e81bf00b6004e3f587570f623e3a004c013037e2c2c0138001001213fc00e8b0f007600745968afb091a00fc0eb403b965a434c2468b1a8013007400084b9004e2bb41a98b1500b61fac3ab8ad123d63e3c058812905022bec061900b165a2c6c37c8008802706fc58581bf075e009c01d80cb003a01ec57682bb165e1b9441e8757007a3e3c09a801302521204074403d89722bb415d8b2f23e6106406580bd0d3a2cb201dc01d037e2c2c25c8aed05762cbc8f982651621006665c8481196d00563f880c30e5a026c5af4005854600da000c1cd007a00040138019002a0074002803b07b2108c01c8044807700047c5800119b2007401d84b909c613f43f587570fd23e6400a80439f1a1cd47c74005807a000400e8027003206fc00a809300860f64065842301da025408a80ef008a031c002802902be02046a3404580ae31b2021c0010076009c00c8231003a010c7c5836d016e355a01ec1cd007a009c00c82310be6010e000803b024e138c00e84b91f1613f466c803b0fd23e6400e84e30362054c3f58757002a024c7228f8e807b009c00c82310be6000401d801d0972040c1b686d11f16038405b91c519c100060e6803b09c6007401380190972000401e8043008a0d0401c806509fa1fac7de8cda808b000402280430076007400a8cdb090e011c21181051985011e27184b900ca13f43f587f110621cb47d98124808b010c00c8027007a000401d801d002a13ec00287151c76011421180951981011662584b909c6019427e87eb106201ca021c03b003a009c00c801501260d542a182f10086011c00e80150126011401d4043803a0054049803b004e00641aa80c90002138c101800500aa194c5aa403d800200f40218cdd0076007425c803d0002010c63e835b004e005404986510e7e47f407084190a820192021c01d0076009c00c8015012612e41aa80c90a860bc40218047827a2d72021cc3d05a230fa01ec001003a00ec013801904620054049836d0406001401e804300fe019427184b909fa02dc3f58c511f72338a021c1010086121c6224043897208bc083403d897203245ab82d116a9000600e803b004e006411884b9069217cc02183750002040c0238065009230d4087835b01d613cc09b839b007a1132024c01d007612e42718019004e010c11885f3008e019427e87eb0f121d5c081800106920cc4243877d242e02c4094831d04ba3edc2e081db022e048a023c0270032010c0818015000200ec00e8093008b0d54064854305e230ea021c027003208c42f980450076138c00e84b90086019427e87e9107231f488d8cdc8087007400a809300760d542a182f1008a010c10340458086011401d84e3003a009c00c820301c61b4407080fb06560d540d980cd0189010e02280270692007401d8019002a13ec26785e10e263fac2e38315008631c462584111875011600e803b002a024c24380c91986007400a8093004e006401d80c9046217cc1a484fb099e1c4c7f586d90b8e183c18a80430662138c25c806509fa1fac3ab8789034602c412e81db056631f2021c0930da215e408583c0807707340df8b2b037e2c2c01d8027003206fc00e8043008a01841a08005008e17943d08fbd2395011e2438b00800b0d0411880a7000a16b43694045803a00ec0138019037e08c42f980450206000402c804715e10116021801d0076009c00c81bf008a0cac582806d090e2c82022c1bf00ed010e01d8027003206fc11880150126007405480450d820dd402480b3018e05246cf825900863b6c0c640b395fa2bc424685e5207a0162024c045004e06fc34b80b3090a2be2022c01d004e06fc25c8045068202cc02485e516120b4458340498f3e1e8441c8fbd0092446c58340b3818e03cc12c86d3014d02a601d8027003206fc054800115f502a627d87130fc22bea01dc1bf161606fc00e84b909f60bcc24380a9016a1c54090803b163e1efc58040958126032c076807f00c6025201dc0a9016a13ec38a8121037e0054068803b016502d6054801d037e) (ReplayFast.packedGroup 6 0x466d83391f7a0d040358c4a8003000400980930012138c00e84b90006019427e87eb0eae003c0138007046206741a481f7002a128406382df18fa007c0758e7902be054c12c818d0252067c05882331f6e209c10983c2802b0024271801d0972000c03284fd0fd61d5c3f48839001e009c0038767198631f4805802b101604f4625400f8002009c009800f0196011a007c0030012138c00e84b9002a019400740158006336c00484e3003a12e4001806509fa1fac3ab80070002009c0fb862f002a036422e880718a100560008027069240ec003800909c6007425c84fd0fd220e47cc80130462000c1b191fd016e1d9c7a6864d061e31f40a99033005611ec1d483c2801b330c2408cca800f003400380030012007400080130126108c00a8cdb197630240b18cc2802b009c27f815709a61edc0508cdd01fa1ab43108673078e00cc1d4801907223022009c0031949003601380070196000402380010012001c00180691956006c001801d0106332a003c003000e019400e80030012138c25c84fd0fd21fac7cc87570aa203d2003c003003a002400084b9004e001c006804b00ca007400484e30972003e27e81f30fd500361a4861b19b9001e0018009003a12e41b181468007002400e80010972009c007800307b2032c27f80130072001c20c800d0ec63e643ab879f1f1e301c00a811b04ee071463040158252106481f8d3d026631ba006c37504620d542718f8d0366054c070800d22ad001e271801d0972009c00b91c509fa03843f487eb0fe201147cc87570e5a3e348f58f8f180e00d404e841f0e7a001c47582ed00aa23da009c017003a0024007800307b2009c00084ff00261064065835509c6005401480930a86045407081b30ec61d5c7c7802d04ee07146e38c60805b04a469e8ba102660a0463740298052305200ac009002e0074007800307b2009c00084ff002610640658015008200a66848cf302823ccc62c8dc70ec5005620c81051861004e1aa832b09c612e40c891c509fa1fa43f58f990eae3e348f58f8f006a027420f873d000e00b435d88dd1e662502001c00100b6009c000800306ea08c4271801d097213ec8e284fd01c21fa43f591571f321d5c7c691eb1f1e054c05881290e66109c006c115012201f40d78e308007000c00e800d002a004c024802900ae0464240812a8053434c0954015801a1064000805101260f742ca83c71c7e1a5c553400d8006138c00e84b909f6471427e803f01c21fa43f58f990eae3e348f58f8f02a602c40948733002a3ccc5c08427001900563f587571f1e053402281331849000e000802702a21be4001801389c6007425c8043007613f2001c0270692138c00e84b909f6109c02891c509fa03843f587571ea247ac7c780b1022a024404290ed00060162007c00906aa00742718027002e13ec0098015046200dc1ec80cb0be61c4401e84190052024c2a1811501c206cc3b187571f1e04a43998061001e03dc13b8c6080c3032c049811501de03b406387c3231d003e0ce84731a7a003c6374029804e005c00e83d9046217cc01e8419000203b4065806100c6024403e8085044a00a41fb85cf00ce057c9024067855e0e34324406386aa138c00e811501c206cc07b8cf880c3009c11885f31a1100f61aa832b09c612e40c891c509fa1fa43f580451f321d5c7c691eb1f1e027401a841f0e7a060400340378012138c00e8001097200f40498043006e13f2021c7e90fd63e643ab8042807b0054009800909c6007400084b909f600f42138051238a13f407087e90fd601143ab91eb01620454048920f1a1a10a44054049841a33aa022c7eb0eae3e3c3f48f991f1a20c41aa832b09c612e406185f708a207fa01ec0270462138c00e8001097213ec1a4842700a2471427e80e10fd61b443ab91eb1f1e02c40948fb704ba0454048807d010a1d243509142802b004c0048015008a1064024809300c200540228419004e032c1aa801d09c6045407081b30ed2210c01e8c3100de356201ec769108600f43b140618126009c06581ad0002055c2e884d30f6e0fe405086210d5a0f441e98033078e0eb407f8114807b071401e404587b20d5400e832b09c612e40c88017238a13f43f487eb1f321d5c7c691eb1f1e027401a841f0e7a001c01686bd12e9005600a803b80b6000201bc4191fae0f7200ac01d09c612e427e87e90fd63e643ab8f8d1f1e054c0948733003a12e427184fd0fd61d5c8f580b10fe21cb46038f8f0fd23e648e280e109f6109c08a8091002a053405f81b8802b0cac0c8813305462e3c01b8b44802700240008027007610d4022801301960e7407680a50852005420c806100fa091a030c0ed086a04540778246802b009c11885f307b20d54271801d0972005c8e284fd0fd21fac7cc875702363e348f58f8f02a602740948035031a107c048873d002a23ac003405b88320f740788050808b00ec0048001004e13ec00980fd0ce60c3402287110d6e1acc311858f00e1004e004803b00b6024c009804508c60004221869109f612243ec87d70e76201438883dd00f2161c2ca8f0a80b7014400940458bba0002009c4e3003a12e427e8013007d0106049804480770024013803b0196016c0768041083201840498063022901865b682031a1633fc7278c8280b7009c01d80cb0012)))) (q (q (ReplayFast.packedGroup 6 0x6a00cc76306aa06743d080530362054c41e8379009e0bec371801913c219341fe8a04805b054c0068e3b140a006433686b708f600b4859404d809a014e2758a3c809b0d54221801d098a0ce40868149116e17da010c4c5067200340108a5b0dfe1c0c52b8a150812007402987a10a1e28144df82030eda01340438149148d014e006802114b61bfc52b84c50e062854204801d067201463ab8831034e1b2c1268dc713a50086363800d00421c24027c033148e434c00e8a15009e274c4df876d05ea080c502404f8682013c3a582db0f3e1c744f0404f86c613b46e3883d0ec60bec3718f4d13c20b5416f8a0480672854262800d0066293c7278a0501b2007402787550f3e20bc90b8fd1180d013e38e902d13c1008636f8a59098a0ce4006870d14ae013c5238033149e177c2098e4f0c1e00844078a04809f0ce48699127003a20bc4188839070e4474502404da1a6007400686ff0e06295c50a8e5306aa472409482f1137e021c502404b8096007409e80168097026c01b8203002d01260088f330075011e0e38024802b008c00a4045837e00fa021c43509961afc277825707060ac425885af0616126c18a85d50ae21eaa010c1d1004100060008e4a8047000401140418002351201fc001164d00f60008bec807700046924039800234da01bc001192500d60008d4e80670d8c276853d107a1d8c24581b10c9a0e1200ec01d13e500c626587050a1100be10c90111c0100b62ca81cf137d00ae1ba90e88053000466980278002073c0118d510002073c0df8abb1a8a2c9c0008c670842324c00085130002349463380d3185500960008aba80430004633401d8002073c633401b84061db200bc001173100560008d5080230004615400f839600360008a52800b00046a9400399a6000600a8017097200dc0008025000a08c40018021001a10cc41e875723d602c47d689be801b000401280050462000c008800d001e281200bc003002d00560008025000a000c0188a14801f0d041f588591e0a1092006c001000600940028031001d000600189f30006003400b80010042120452c801d148d00060068017003629640138005000231ec0e089a88003003400b801b14b2008426e8001142a0d5c0618014803b133425c802109ba01d200bc00113290036001800d067e00141b390c3002d0036001801d006e00340108099140900360148037003a00ac19884b909c20014013802100220034267862f1faa00b408e811708b604a40d0804f231900b64fd8e4f133d00ae000898a803b000c0138349002e0074267903b0c5e02842e3818721ae079c5124029811e0082007d01d0003000c0148195000a009c01081bd039200ac0168001005e0d5c007899b135a37040f284b7133a196412d91fc801f00040108e4f0066003c2814033804200047278005032a009c0e4802b006607942408a02806712044f8402f93d6267c0f28e4f13f500060168005004e07240158021037a065400089f914c226bc6e081e5096e282c0ad805301d500b601381c900561ed44f9402b804200ac017802d001e0264281400f804e0d1c00780c102861344019402d8042026400284811406080c4dd402b805e009c0de8021005600b44cf402f805e008426e8027037a0d1c0008a61135e0ccc2408a4d09a207240a1800f143603040458a0b006703cc09f805f011100be0268615037a26a4013800508e247a4010801b0132137402784fd0fd240b450240298006005a010c02700060422002c00313c200d40198037004200a41428327006e0d8427080270006042490d80050072120401d802f0186062a017d21b06c226442f184e90f3200bc41e403b932628e42f180bc807300a41428037000a000c013810907c600f2002c0032436138401c800501a900e64c88199131d00861b08027000600e4084921b1422262c24285e30f3210640108105007500f60848a5914ae12047ea8a468077000c0138a19142e3f5401c400583220c9c1b087e90fd61fc43ab872d242e00141be40398006009c0158108806f000c00d4035838200a2019c1bd0053000c014402f883212b2016ce4f068e003c060814313f603cc0ae808907ae2832014c9a913c2006c00fc3911479006e0008a5a803326542f28a56802b013c01740018006009c00081090712005a000c9f300320004013801f00360a840148015005a00d43a78a59004e042424084b909ba291c5028351006500d601682a10036009c00c8001002a29640138109090212e426e8a4713c20d4c019c167018613f2016c019000200b44ca401586ee1be4711834903ee0e9c3328014803f000c00f802d800606f4013801d005200442058a4f09ba00b44d4804f096e13f43f8872d064e1fac41886cb0d921aec11e819306aa02b48e291bb054a1dec04f85a90e461e04143402d803a006c04b8a58803b007409c4029800600a2015c481142500a600c8a14803f006480e401d8022009a00dc0270032000422940198006009c19e90f9002f114c013401589ee08d2009c1870d6d003e26891b28013291c1778a04800f21540ad82ed05160442001c1cd0003003c01380070462000c00e80090002032c2f980130126108c08a80e1002a00e466d8cc321a6312a00accdb19ba214407b8cc28003003c013800700060024271801d0972019427e87eb1062) (ReplayFast.packedGroup 5 0xa8400a8001033a131401381bf007e102486980350072103c0a98009006e0bb400a832d0041000600280010022001c011801f0e22071c00a8003037e00fc0048037004a104401a82f5002600f47a2879f009500060038001037e00fc072803a800309a40008007008a3bac0024009803e00ac0078047002a008c015803f003e000c1aa8009003a067486983cb005200e401a871b0cea1a5c859838f026100260038047003e000c149802b007e0d54016800d001200142768f4d10a2122c37281530c9a0ff41388010801b001c00a883d10720032016c007005a0052004c007003e000c00a8293037e3a840e3803f008200941aa800907ca054c425802d8ec63e64006c4550a2e0d0401e4009800e00540e38025098a06fc01f8ea10082139c00f800306aa0cb414982a1006a0034221810d0bee005c30782030e6e0022015c1bf000d008606b84eb0075007e0e6800680371d8c024400f801e074a00cc341052e18941634013898a0d5c1d080dd0f42183c418802f0d7100360e7848300710026008827f0079001e00389a903860032003c00d03a2006c0068a15064e001c52d84ed001e26540048a5705e60f8c06b8537057a293c0a9864d0f0a291a004c00d00122964382800914b2003c4ca800714b61af450a8355003600340098a0505da169c527841d148e086c307801922a2274a00cc2ed05161972009c00d0012296426580ab079e0284294856d00250026007899500322852003c01b001a13c40038a4f0012295c37f839f072e19b40e58c85132a0c4c3b6801f14b2434c52384c7086a1eac8ce83b6803f003437f8c85060a0e7c4f084f1099600c47f580a108320132004c007149e28541aa801b001a003c4ca83cb14b21bec71d80430011001e0068a1506aa006c0078995000e295c1e582f305ba120c52c8a05148e1bec02e89d30eda07542888a30800f003400d83bf0dfe28141c5864d0056001c4f0401b804200b452d801b14ae003c4ca8411140a26fc101801e805b00340e881cb142a2654019800d003a074450a802d09e2006c52b84cb0df60d1421b8feb0c7a18ec4f08a470906293c28484190b46013600686fb09e2055c2e38a31093604b451e403380322962016c00d005a074450a402d801a0074019802d14b100ce26583e0805b00b4006401b803a00343938a5900362854016c1cb0032265200fc01f13c1008650a801b83a2003200cc01906aa0de4010800d21a60f2c5238a570066296c2788ecb140a026c21087a10a7a293a00cc4c506720074028801d06aa0de4010819d001a1d8c3d0804d148e014c0d8801914b600b482283bf14ae394c4df8129010e)) (q (ReplayFast.packedGroup 2 0x94002801d002a008c0018011002e09fc048803d043e07b41a081e90fca012400c858b0ec614e43ab8d6504c1003e00f81c7007e0094002801d002a000c0008009006e0bc401a80170122087c006801104fe00f46e3801a801b00540048037027a00f428b8f9910aa01043e88e790551001600f80470006) (q (ReplayFast.packedGroup 1 0x7c001832d001200dc1a8800f000200d4287800b1d221e841268dc70079000600b80010022071c01f8025000a0074048821f0019004600f81c7007e) (ReplayFast.packedGroup 0 0x7039e001c0df8015038e00942628005003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32907 : (runProg 6 (evenMask 217) (s32907,get4 s32907 0) p32907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h36 h44 h56 h64 h76 h80 h83 h92 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s32907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z934 u81 81),(R (R Z4841 u8 8) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1981,Z5533,Z1981,Z1981⟩,⟨Z2916,Z6218,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z175 76),Z4172,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5096,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u44 Z2243 44),Z5662,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3044,(R Z6558 u98 98),Z3044,Z3044⟩⟩,⟨⟨Z380,Z4527,Z380,Z380⟩,⟨(R u29 Z1473 29),Z5251,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u80 Z2471 80),(R Z5776 u36 36),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3297,(R Z6712 u64 64),Z3297,Z3297⟩⟩,⟨⟨Z557,(R Z4751 u8 8),Z557,Z557⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6006,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,⟨Z3546,Z7844,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u83 Z1019 83),(R (R Z4861 u8 8) u36 36),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z2067,Z5567,Z2067,Z2067⟩,⟨Z2973,Z6274,Z2973,Z2973⟩⟩,⟨⟨(R u1 Z207 1),Z4248,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1307,Z5147,Z1307,Z1307⟩,⟨(R u109 Z2319 109),(R Z5710 u36 36),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,Z6590,Z3067,Z3067⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4576 u36 36) u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),Z5297,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),(R Z5823 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3323,Z7207,Z3323,Z3323⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4774 u8 8) u36 36),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1786 u36 36),(R (R (R Z5413 u20 20) u56 56) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2680 u120 120),Z6040,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1098 24),(R (R Z4881 u8 8) u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2133,(R Z5598 u36 36),Z2133,Z2133⟩,⟨Z2993,Z6378,Z2993,Z2993⟩⟩,⟨⟨Z281,(R (R (R Z4297 u20 20) u56 56) u120 120),Z281,Z281⟩,⟨Z1352,(R (R Z5188 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u45 Z2337 45),Z5732,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6625 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4641 u103 103),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1531 93),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),Z5851,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,Z7543,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4796 u8 8) u20 20),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5447,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2756 u56 56),Z6090,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4027 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),(R Z4903 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z5634 u56 56) u120 120),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3023,(R Z6516 u92 92),Z3023,Z3023⟩⟩,⟨⟨Z300,Z4427,Z300,Z300⟩,⟨(R u83 Z1401 83),Z5220,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u45 Z2385 45),Z5751,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),Z6680,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4691,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1568 29),(R Z5362 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2586 49),Z5958,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3460,(R Z7745 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R Z4822 u8 8) u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1937,(R (R Z5490 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2801,Z6156,Z2801,Z2801⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3811,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u83 Z970 83),(R Z4847 u8 8),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1989,(R (R Z5538 u56 56) u120 120),Z1989,Z1989⟩,⟨(R u113 Z2934 113),Z6226,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z180,Z4184,Z180,Z180⟩,⟨Z1254,Z5104,Z1254,Z1254⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z5682 u103 103),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨Z3048,(R Z6564 u98 98),Z3048,Z3048⟩⟩,⟨⟨Z386,Z4543,Z386,Z386⟩,⟨(R u93 Z1486 93),Z5257,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u108 108),(R (R (R Z5784 u36 36) u56 56) u120 120),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3309,(R Z6862 u64 64),Z3309,Z3309⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4756 u8 8),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5397 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2662,Z6014,Z2662,Z2662⟩,Z3564⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3861,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u29 Z1044 29),(R (R Z4866 u8 8) u36 36),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2078 u103 103),(R (R Z5573 u56 56) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2979,(R Z6290 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z227 65),(R Z4257 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z5158,Z1321,Z1321⟩,⟨(R u109 Z2323 109),(R Z5715 u36 36),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R Z6598 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z459,(R Z4587 u36 36),Z459,Z459⟩,⟨(R u29 Z1502 29),Z5306,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),(R Z5831 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,Z7285,Z3335,Z3335⟩⟩,⟨⟨Z715,(R (R (R Z4780 u8 8) u56 56) u120 120),Z715,Z715⟩,⟨Z1799,(R Z5417 u20 20),Z1799,Z1799⟩,⟨(R u49 Z2688 49),(R Z6060 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3985 u8 8) u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1108 24),(R Z4886 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z2140 44),Z5603,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2997,Z6386,Z2997,Z2997⟩⟩,⟨⟨Z286,(R Z4331 u36 36),Z286,Z286⟩,⟨(R Z1356 u92 92),(R Z5193 u20 20),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2357 109),Z5737,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),Z6656,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4657 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1535 93),(R Z5339 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),(R (R Z5858 u56 56) u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3413,(R (R (R Z7696 u64 64) u92 92) u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4802 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5458,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2770,Z6102,Z2770,Z2770⟩,Z3684⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z4039 u8 8),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1148,(R (R Z5069 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u44 Z2198 44),Z5644,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3029,(R Z6528 u92 92),Z3029,Z3029⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4456 u56 56) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u83 Z1406 83),Z5229,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u45 Z2396 45),(R (R (R Z5757 u36 36) u56 56) u120 120),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3244,Z6684,Z3244,Z3244⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4709 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1582 93),(R (R Z5375 u20 20) u36 36),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),Z5966,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,(R (R Z7765 u64 64) u98 98),Z3465,Z3465⟩⟩,⟨⟨Z920,(R Z4826 u8 8),Z920,Z920⟩,⟨Z1946,Z5497,Z1946,Z1946⟩,⟨(R Z2811 u56 56),Z6180,(R Z2811 u56 56),(R Z2811 u56 56)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u83 Z980 83),(R (R Z4851 u8 8) u103 103),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1995,(R (R Z5543 u36 36) u103 103),Z1995,Z1995⟩,⟨Z2952,(R Z6252 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z184 76),(R Z4216 u36 36),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1278,Z5135,Z1278,Z1278⟩,⟨(R u45 Z2303 45),(R (R Z5694 u56 56) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3052,Z6570,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z394 80),(R Z4556 u36 36),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1490 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2493 49),(R (R Z5798 u56 56) u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3314 u120 120),(R (R Z6991 u64 64) u92 92),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4760 u8 8) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1729,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1729,Z1729⟩,⟨Z2669,Z6022,Z2669,Z2669⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4872 u8 8) u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2083,(R (R Z5582 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2985,(R Z6362 u98 98),Z2985,Z2985⟩⟩,⟨⟨Z247,(R Z4265 u20 20),Z247,Z247⟩,⟨Z1328,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1328,Z1328⟩,⟨(R u109 Z2328 109),(R (R Z5721 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3100 u92 92),Z6610,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z477,Z4600,Z477,Z477⟩,⟨(R u29 Z1506 29),Z5310,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2516 113),(R (R Z5839 u56 56) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,Z7390,Z3351,Z3351⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4784 u8 8) u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1814 u103 103),Z5432,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),Z6068,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3992 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R Z4891 u8 8),Z1128,Z1128⟩,⟨(R u44 Z2152 44),Z5607,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3006,(R Z6400 u64 64),Z3006,Z3006⟩⟩,⟨⟨Z292,Z4357,Z292,Z292⟩,⟨Z1360,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2362 109),Z5742,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3197,Z6664,Z3197,Z3197⟩⟩,⟨⟨Z510,Z4664,Z510,Z510⟩,⟨(R u29 Z1554 29),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),(R (R Z5864 u56 56) u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3427,(R (R Z7711 u64 64) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4806 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u109 Z1905 109),(R Z5464 u36 36),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R Z6130 u98 98),Z2780,Z2780⟩,Z3725⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4124,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1158 24),(R Z5082 u20 20),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2232,(R (R Z5649 u56 56) u120 120),Z2232,Z2232⟩,⟨Z3033,(R Z6538 u98 98),Z3033,Z3033⟩⟩,⟨⟨Z340,(R Z4476 u36 36),Z340,Z340⟩,⟨Z1420,Z5235,Z1420,Z1420⟩,⟨(R u109 Z2411 109),(R (R Z5762 u36 36) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3259,Z6692,Z3259,Z3259⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4715 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1592 93),(R (R Z5380 u20 20) u36 36),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2613 113),(R Z5988 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3491,Z7805,Z3491,Z3491⟩⟩,⟨⟨Z924,(R Z4831 u8 8),Z924,Z924⟩,⟨Z1966,(R (R Z5504 u56 56) u120 120),Z1966,Z1966⟩,⟨(R (R Z2834 u103 103) u120 120),Z6198,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 (R Z985 u81 81) 83),(R Z4857 u8 8),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z2030,(R Z5550 u36 36),Z2030,Z2030⟩,⟨Z2962,Z6262,Z2962,Z2962⟩⟩,⟨⟨Z190,Z4232,Z190,Z190⟩,⟨(R u93 Z1292 93),Z5142,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2315 109),(R (R Z5703 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3060 44),Z6582,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4567 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),Z5292,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),(R (R Z5811 u56 56) u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3318,Z7087,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4767 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1735 u36 36),(R (R (R Z5408 u20 20) u56 56) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2676 u120 120),Z6030,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R (R Z4876 u8 8) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),Z5593,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2989,Z6369,Z2989,Z2989⟩⟩,⟨⟨Z267,(R Z4288 u20 20),Z267,Z267⟩,⟨Z1341,(R (R Z5179 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u45 Z2333 45),(R Z5726 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6618,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4624 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1510 29),(R (R Z5317 u20 20) u36 36),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),Z5846,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,Z7531,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4790 u8 8) u20 20),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1851,(R (R Z5439 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2731,Z6082,Z2731,Z2731⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4016 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,(R (R (R Z4899 u8 8) u56 56) u120 120),Z1140,Z1140⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R (R Z5613 u36 36) u56 56) u120 120),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3018,(R Z6500 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z296,(R (R Z4405 u56 56) u120 120),Z296,Z296⟩,⟨(R Z1381 u19 19),(R Z5214 u103 103),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2381,(R (R Z5747 u56 56) u120 120),Z2381,Z2381⟩,⟨Z3207,(R Z6672 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z529,(R (R Z4680 u56 56) u120 120),Z529,Z529⟩,⟨(R u29 Z1564 29),(R Z5357 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R (R Z5871 u56 56) u120 120),Z2575,Z2575⟩,⟨Z3454,(R (R Z7729 u64 64) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4812 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1924,Z5474,Z1924,Z1924⟩,⟨(R Z2784 u120 120),Z6146,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3732⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R Z4152 u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R u83 Z1191 83),(R Z5086 u20 20),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z2238 u108 108),Z5657,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3038,(R Z6550 u98 98),Z3038,Z3038⟩⟩,⟨⟨(R Z349 u103 103),Z4508,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5241,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2433 u103 103),(R (R (R Z5770 u36 36) u56 56) u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3291,Z6704,Z3291,Z3291⟩⟩,⟨⟨Z550,(R (R Z4720 u56 56) u120 120),Z550,Z550⟩,⟨Z1606,(R Z5387 u20 20),Z1606,Z1606⟩,⟨(R u113 (R u83 Z2617 83) 113),Z5994,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3519,(R Z7817 u64 64),Z3519,Z3519⟩⟩,⟨⟨(R Z930 u81 81),(R Z4837 u8 8),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1974,Z5521,Z1974,Z1974⟩,⟨(R (R Z2838 u103 103) u120 120),Z6210,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u83 Z967 83),(R Z4842 u8 8),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1983,(R Z5534 u103 103),Z1983,Z1983⟩,⟨(R u113 Z2921 113),Z6220,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4175 u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R Z5098 u56 56) u120 120),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u44 Z2245 44),(R (R (R Z5668 u36 36) u56 56) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3045,(R Z6560 u98 98),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z381 80),Z4531,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1483 29),Z5253,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2476 80),(R Z5777 u36 36),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3300,Z6798,Z3300,Z3300⟩⟩,⟨⟨Z558,(R (R Z4752 u8 8) u20 20),Z558,Z558⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5394 u20 20) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2652 u20 20) u36 36),Z6008,(R (R Z2652 u20 20) u36 36),(R (R Z2652 u20 20) u36 36)⟩,⟨Z3547,Z7846,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3855,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u83 Z1025 83),(R (R Z4862 u8 8) u36 36),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z2069,(R (R Z5568 u56 56) u120 120),Z2069,Z2069⟩,⟨Z2975,Z6278,Z2975,Z2975⟩⟩,⟨⟨(R u1 Z213 1),Z4252,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1310,(R Z5148 u36 36),Z1310,Z1310⟩,⟨(R u109 Z2320 109),(R Z5711 u36 36),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3068 44),Z6592,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4579 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),(R Z5827 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3324,(R (R Z7247 u64 64) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z695 u16 16),(R Z4775 u8 8),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1787 u36 36),(R (R (R Z5414 u20 20) u56 56) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2681,Z6046,Z2681,Z2681⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1099 24),(R (R Z4882 u8 8) u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2136,Z5599,Z2136,Z2136⟩,⟨Z2994,Z6380,Z2994,Z2994⟩⟩,⟨⟨Z282,(R (R (R Z4300 u20 20) u56 56) u120 120),Z282,Z282⟩,⟨Z1353,(R (R Z5189 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u45 Z2338 45),(R (R Z5734 u56 56) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6626 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4648 u103 103),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1532 93),(R Z5325 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2528 49),Z5852,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3382,Z7544,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4797 u8 8) u20 20),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1867 u98 98),(R (R Z5450 u56 56) u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2757 u56 56),Z6092,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4032 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),(R Z5057 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2189,Z5635,Z2189,Z2189⟩,⟨Z3024,(R Z6518 u92 92),Z3024,Z3024⟩⟩,⟨⟨Z315,(R Z4432 u36 36),Z315,Z315⟩,⟨Z1402,Z5224,Z1402,Z1402⟩,⟨(R u45 Z2386 45),Z5752,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),Z6681,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4693 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1569 29),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2587 49),Z5960,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3462,(R (R Z7747 u64 64) u98 98),Z3462,Z3462⟩⟩,⟨⟨(R Z906 u20 20),(R Z4823 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1940,Z5491,Z1940,Z1940⟩,⟨Z2807,Z6158,Z2807,Z2807⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u83 Z971 83),(R Z4848 u8 8),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1990,Z5540,Z1990,Z1990⟩,⟨(R u113 Z2939 113),Z6228,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4188,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u29 Z1255 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3049,(R (R Z6566 u64 64) u98 98),Z3049,Z3049⟩⟩,⟨⟨(R u80 Z388 80),Z4548,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1487 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z5785 u36 36) u56 56) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3311 u120 120),(R Z6873 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4757 u8 8),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2663,Z6016,Z2663,Z2663⟩,Z3566⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u29 Z1050 29),(R (R Z4867 u8 8) u36 36),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5577 u56 56) u120 120),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2982,(R Z6292 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z232 65),(R Z4261 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,(R (R Z5161 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u109 Z2324 109),(R Z5716 u36 36),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3083,(R Z6600 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z465,(R Z4588 u36 36),Z465,Z465⟩,⟨(R u29 Z1503 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,Z7312,Z3337,Z3337⟩⟩,⟨⟨Z722,(R Z4781 u8 8),Z722,Z722⟩,⟨Z1800,Z5418,Z1800,Z1800⟩,⟨(R u49 Z2693 49),(R Z6062 u98 98),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3987 u8 8) u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1109 24),(R Z4887 u8 8),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u44 Z2147 44),(R (R Z5604 u56 56) u120 120),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2998,Z6390,Z2998,Z2998⟩⟩,⟨⟨Z289,(R Z4332 u36 36),Z289,Z289⟩,⟨(R Z1357 u92 92),(R Z5194 u20 20),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2358 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),Z6658,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z502,(R (R Z4659 u56 56) u120 120),Z502,Z502⟩,⟨(R u93 Z1536 93),(R (R Z5342 u20 20) u36 36),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2532 49),(R (R Z5859 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3417,(R (R Z7704 u64 64) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4803 u8 8) u36 36),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1871,(R (R Z5460 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2777,Z6106,Z2777,Z2777⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4040 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1151 24),(R Z5073 u20 20),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 Z2199 44),Z5646,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3030,(R (R Z6532 u64 64) u92 92),Z3030,Z3030⟩⟩,⟨⟨Z326,Z4461,Z326,Z326⟩,⟨(R Z1409 u92 92),Z5230,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2397 45),(R Z5759 u36 36),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3254,(R Z6686 u64 64),Z3254,Z3254⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4711 u56 56) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1583 93),(R (R Z5376 u20 20) u36 36),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2604 113),Z5974,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,(R (R Z7768 u64 64) u98 98),Z3467,Z3467⟩⟩,⟨⟨Z921,(R Z4827 u8 8),Z921,Z921⟩,⟨Z1948,Z5498,Z1948,Z1948⟩,⟨(R Z2812 u56 56),(R Z6192 u92 92),(R Z2812 u56 56),(R Z2812 u56 56)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3822,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u83 Z981 83),(R Z4852 u8 8),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1996,(R Z5544 u36 36),Z1996,Z1996⟩,⟨Z2953,(R Z6255 u98 98),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z185 76),Z4220,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1281 93),(R Z5138 u36 36),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2312 45),(R (R Z5698 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3054,Z6572,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4560 u36 36) u103 103),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1491 93),Z5282,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2495 49),Z5800,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3315 u120 120),(R (R Z7000 u64 64) u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4761 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1730,(R Z5405 u20 20),Z1730,Z1730⟩,⟨Z2670,Z6024,Z2670,Z2670⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R Z4873 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2084 45),(R (R Z5583 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2986,(R Z6364 u98 98),Z2986,Z2986⟩⟩,⟨⟨Z255,(R (R Z4276 u20 20) u36 36),Z255,Z255⟩,⟨Z1329,(R Z5171 u103 103),Z1329,Z1329⟩,⟨(R u45 Z2330 45),Z5722,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6612,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z478,(R (R Z4608 u56 56) u120 120),Z478,Z478⟩,⟨(R u29 Z1507 29),Z5312,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),Z5840,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,(R Z7514 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4786 u8 8) u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1815,(R Z5433 u36 36),Z1815,Z1815⟩,⟨(R u113 Z2719 113),Z6070,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4004 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1131,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1131,Z1131⟩,⟨Z2156,(R Z5608 u36 36),Z2156,Z2156⟩,⟨Z3009,(R (R Z6494 u92 92) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z293,Z4377,Z293,Z293⟩,⟨Z1363,(R Z5207 u20 20),Z1363,Z1363⟩,⟨(R u109 Z2363 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3202,Z6666,Z3202,Z3202⟩⟩,⟨⟨Z512,Z4668,Z512,Z512⟩,⟨(R u29 Z1555 29),(R Z5349 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),(R (R Z5865 u56 56) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3430,(R (R Z7722 u64 64) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z827 80),(R (R (R Z4809 u8 8) u56 56) u120 120),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u109 Z1906 109),(R Z5467 u36 36),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),Z6134,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3726⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R Z4128 u20 20),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1164,(R Z5083 u20 20),Z1164,Z1164⟩,⟨Z2235,Z5652,Z2235,Z2235⟩,⟨Z3034,(R Z6540 u98 98),Z3034,Z3034⟩⟩,⟨⟨Z343,Z4487,Z343,Z343⟩,⟨Z1426,Z5238,Z1426,Z1426⟩,⟨(R u109 Z2420 109),(R (R (R (R Z5764 u36 36) u56 56) u103 103) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,Z6694,Z3260,Z3260⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4716 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1593 93),(R Z5383 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z5990 u98 98),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3493,(R Z7807 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z925,(R (R (R Z4834 u8 8) u56 56) u120 120),Z925,Z925⟩,⟨(R Z1971 u98 98),(R (R Z5505 u56 56) u120 120),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2835 u120 120),Z6200,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 (R Z986 u81 81) 83),(R Z4858 u8 8),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z2032,(R (R Z5555 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2964,Z6264,Z2964,Z2964⟩⟩,⟨⟨Z194,(R (R Z4239 u56 56) u120 120),Z194,Z194⟩,⟨(R u93 Z1293 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2316 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3061,Z6584,Z3061,Z3061⟩⟩,⟨⟨(R u1 Z420 1),(R Z4568 u36 36),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1495 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2499 49),(R (R Z5812 u56 56) u120 120),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3319,(R (R Z7127 u64 64) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4771 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1736 u36 36),(R Z5409 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2677 u120 120),Z6034,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1091 u81 81),(R (R Z4877 u8 8) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z2121 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z6370,Z2990,Z2990⟩⟩,⟨⟨(R Z270 u8 8),(R Z4289 u20 20),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1342,(R (R Z5183 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u45 Z2334 45),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6620,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4628 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1527 93),(R Z5318 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),(R (R Z5847 u56 56) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z7540,Z3359,Z3359⟩⟩,⟨⟨Z776,(R (R Z4792 u8 8) u20 20),Z776,Z776⟩,⟨Z1854,Z5440,Z1854,Z1854⟩,⟨Z2734,Z6084,Z2734,Z2734⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4020 u8 8) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1141,(R (R (R Z4900 u8 8) u56 56) u120 120),Z1141,Z1141⟩,⟨(R Z2185 u108 108),(R Z5614 u36 36),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3020,(R Z6504 u92 92),Z3020,Z3020⟩⟩,⟨⟨Z297,(R (R Z4408 u56 56) u120 120),Z297,Z297⟩,⟨(R Z1382 u19 19),Z5216,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2382,(R (R Z5748 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3208,Z6674,Z3208,Z3208⟩⟩,⟨⟨Z531,Z4683,Z531,Z531⟩,⟨(R u29 Z1565 29),(R Z5358 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),Z5935,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3455,(R (R Z7731 u64 64) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z883,(R Z4815 u8 8),Z883,Z883⟩,⟨Z1927,(R (R Z5477 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2785,Z6148,Z2785,Z2785⟩,Z3733⟩⟩,⟨⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z4156,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R u83 Z1193 83),(R Z5087 u20 20),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R Z2239 u108 108),Z5658,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3041,(R Z6552 u98 98),Z3041,Z3041⟩⟩,⟨⟨(R Z350 u103 103),Z4512,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5243 u56 56) u120 120),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2435,(R Z5771 u36 36),Z2435,Z2435⟩,⟨Z3293,(R Z6706 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z551,Z4724,Z551,Z551⟩,⟨(R u24 Z1611 24),(R Z5388 u20 20),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨Z2628,Z5996,Z2628,Z2628⟩,⟨Z3521,Z7835,Z3521,Z3521⟩⟩,⟨⟨(R Z931 u81 81),(R Z4838 u8 8),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1975 u98 98),Z5527,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2839 u103 103),Z6212,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u83 Z968 83),(R (R (R Z4845 u8 8) u56 56) u120 120),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1984,Z5535,Z1984,Z1984⟩,⟨(R u113 Z2928 113),Z6222,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4176 u56 56) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),Z5099,(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u44 Z2248 44),(R Z5669 u36 36),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3046,(R Z6562 u98 98),Z3046,Z3046⟩⟩,⟨⟨Z383,(R (R Z4539 u56 56) u120 120),Z383,Z383⟩,⟨(R u93 Z1484 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2477 80),(R (R (R Z5779 u36 36) u56 56) u120 120),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3302,(R (R Z6838 u64 64) u92 92),Z3302,Z3302⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4753 u8 8),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5395 u20 20) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u56 56),Z6010,(R (R (R Z2653 u20 20) u36 36) u56 56),(R (R (R Z2653 u20 20) u36 36) u56 56)⟩,⟨Z3550,(R Z7848 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3856,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u120 120),Z1031,Z1031⟩,⟨Z2071,Z5570,Z2071,Z2071⟩,⟨Z2976,Z6284,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z221 65),(R Z4255 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1311,(R (R (R Z5153 u36 36) u56 56) u120 120),Z1311,Z1311⟩,⟨(R u109 Z2321 109),(R (R (R Z5713 u36 36) u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3072 44),Z6594,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4580 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,Z5300,Z1500,Z1500⟩,⟨(R u113 Z2508 113),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,(R Z7249 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4776 u8 8) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1788 u36 36),(R Z5415 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2682 49),Z6048,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z4883 u8 8),Z1105,Z1105⟩,⟨(R u44 Z2138 44),Z5601,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2995,Z6382,Z2995,Z2995⟩⟩,⟨⟨Z283,(R Z4308 u20 20),Z283,Z283⟩,⟨(R Z1354 u92 92),Z5190,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2339 45),Z5735,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6627 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z499 76),Z4651,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1533 93),(R Z5333 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),(R (R Z5853 u56 56) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3385,(R Z7545 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4798 u8 8) u20 20),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5452,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2768,Z6096,Z2768,Z2768⟩,Z3675⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R (R Z4035 u8 8) u56 56) u120 120),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1146,Z5058,Z1146,Z1146⟩,⟨(R u44 Z2193 44),(R (R Z5639 u56 56) u120 120),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3026,(R Z6524 u92 92),Z3026,Z3026⟩⟩,⟨⟨Z320,Z4447,Z320,Z320⟩,⟨(R u83 Z1403 83),(R Z5225 u36 36),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u45 Z2394 45),(R (R Z5753 u36 36) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),Z6682,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z538,(R (R Z4695 u56 56) u120 120),Z538,Z538⟩,⟨(R u93 Z1580 93),(R (R Z5373 u20 20) u36 36),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2589 49),Z5962,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3463,(R (R Z7758 u64 64) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R Z907 u20 20),(R Z4824 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1941,Z5493,Z1941,Z1941⟩,⟨(R Z2808 u56 56),Z6172,(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3816,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u83 Z972 83),(R (R Z4849 u8 8) u36 36),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1993,Z5541,Z1993,Z1993⟩,⟨Z2942,(R Z6232 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z182 76),Z4208,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1260 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R (R Z5689 u56 56) u120 120),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨Z3050,(R (R Z6567 u64 64) u98 98),Z3050,Z3050⟩⟩,⟨⟨(R u80 Z390 80),Z4551,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1488 93),Z5267,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),(R Z5788 u36 36),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3312 u120 120),Z6876,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4758 u8 8) u36 36),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5401 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,Z6018,Z2664,Z2664⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1051 29),(R (R Z4868 u8 8) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5578,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2983,(R Z6358 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z233 65),(R Z4263 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1323,Z5162,Z1323,Z1323⟩,⟨(R u109 Z2325 109),Z5718,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3089,Z6606,Z3089,Z3089⟩⟩,⟨⟨Z466,(R Z4592 u103 103),Z466,Z466⟩,⟨(R u29 Z1504 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,(R (R Z7352 u64 64) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z724,(R Z4782 u8 8),Z724,Z724⟩,⟨Z1801,Z5422,Z1801,Z1801⟩,⟨(R u113 Z2708 113),(R Z6064 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3633⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z3988 u8 8) u20 20),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u24 Z1111 24),(R Z4888 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2150 44),Z5605,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2999,Z6392,Z2999,Z2999⟩⟩,⟨⟨Z290,(R (R Z4353 u56 56) u120 120),Z290,Z290⟩,⟨Z1358,(R Z5196 u20 20),Z1358,Z1358⟩,⟨(R u109 Z2360 109),Z5740,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3195,Z6660,Z3195,Z3195⟩⟩,⟨⟨Z504,(R (R Z4660 u56 56) u120 120),Z504,Z504⟩,⟨Z1552,(R Z5345 u20 20),Z1552,Z1552⟩,⟨(R u113 Z2549 113),Z5861,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3422,(R Z7706 u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4804 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u45 Z1873 45),Z5461,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2778,Z6114,Z2778,Z2778⟩,Z3690⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z4047 u8 8),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u24 Z1152 24),(R Z5075 u20 20),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2209,(R (R Z5647 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3031,(R Z6534 u98 98),Z3031,Z3031⟩⟩,⟨⟨Z329,Z4463,Z329,Z329⟩,⟨Z1414,(R (R Z5231 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2398 45),(R Z5760 u36 36),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3255,(R Z6688 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4712 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1590 93),(R (R (R (R Z5378 u20 20) u36 36) u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z5976,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3488,(R Z7775 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z922,(R (R Z4828 u8 8) u36 36),Z922,Z922⟩,⟨Z1960,(R (R Z5499 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2828,(R Z6194 u98 98),Z2828,Z2828⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u83 (R Z983 u81 81) 83),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1999,(R (R (R Z5547 u36 36) u56 56) u120 120),Z1999,Z1999⟩,⟨Z2958,(R Z6256 u98 98),Z2958,Z2958⟩⟩,⟨⟨Z186,(R Z4224 u103 103),Z186,Z186⟩,⟨(R u93 Z1286 93),(R Z5140 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2313 109),Z5699,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 Z3055 44),Z6578,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4563 u36 36),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1492 93),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2496 49),(R (R Z5803 u56 56) u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3316 u120 120),(R Z7015 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4764 u8 8) u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1733 u36 36),(R Z5406 u20 20),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2674,(R Z6026 u64 64),Z2674,Z2674⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R Z4874 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2110 109),Z5587,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2987,Z6366,Z2987,Z2987⟩⟩,⟨⟨Z256,(R Z4280 u20 20),Z256,Z256⟩,⟨Z1330,(R (R Z5174 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u45 Z2331 45),Z5723,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6614,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z483 u12 12),Z4612,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1508 29),(R Z5313 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z5842,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3353,(R (R Z7521 u64 64) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z750,(R (R Z4787 u8 8) u20 20),Z750,Z750⟩,⟨(R Z1817 u103 103),Z5434,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),Z6078,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4009 u8 8) u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,(R Z4895 u8 8),Z1138,Z1138⟩,⟨Z2181,(R (R Z5609 u36 36) u103 103),Z2181,Z2181⟩,⟨Z3012,(R (R Z6496 u92 92) u98 98),Z3012,Z3012⟩⟩,⟨⟨Z294,(R Z4392 u103 103),Z294,Z294⟩,⟨Z1370,Z5210,Z1370,Z1370⟩,⟨(R u109 Z2364 109),Z5744,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3205,Z6668,Z3205,Z3205⟩⟩,⟨⟨Z524,Z4671,Z524,Z524⟩,⟨(R u29 Z1556 29),(R Z5350 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),(R (R Z5869 u56 56) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,(R Z7725 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4810 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1917 109),(R (R (R Z5469 u36 36) u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2782 u120 120),Z6136,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3729⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z4140,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u83 Z1186 83),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R Z2236 u108 108),(R Z5653 u36 36),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3035,(R Z6546 u98 98),Z3035,Z3035⟩⟩,⟨⟨Z347,Z4491,Z347,Z347⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5239 u103 103),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2421 109),(R (R Z5766 u36 36) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3261,(R Z6698 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4717 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1594 93),(R Z5384 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2615 113),(R Z5991 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3495,Z7810,Z3495,Z3495⟩⟩,⟨⟨Z926,(R Z4835 u8 8),Z926,Z926⟩,⟨(R Z1972 u98 98),Z5506,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6202,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u83 (R Z988 u81 81) 83),(R (R Z4859 u8 8) u36 36),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),(R Z5561 u103 103),(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨Z2965,Z6270,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4240 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z5145,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2317 109),(R Z5708 u36 36),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3062 44),Z6586,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4572 u36 36),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1496 93),Z5295,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2502 49),(R (R Z5813 u56 56) u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3320,(R (R Z7136 u64 64) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z671,(R Z4772 u8 8),Z671,Z671⟩,⟨Z1737,(R Z5410 u20 20),Z1737,Z1737⟩,⟨Z2678,Z6036,Z2678,Z2678⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z1095,Z1095⟩,⟨(R u109 Z2122 109),Z5596,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,Z6371,Z2991,Z2991⟩⟩,⟨⟨Z276,(R Z4292 u20 20),Z276,Z276⟩,⟨Z1343,Z5186,Z1343,Z1343⟩,⟨(R u45 Z2335 45),(R Z5730 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6622,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z495,(R (R (R Z4636 u56 56) u103 103) u120 120),Z495,Z495⟩,⟨(R u93 Z1528 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),(R (R Z5848 u56 56) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3372,Z7541,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4793 u8 8) u20 20),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1863,Z5441,Z1863,Z1863⟩,⟨Z2742,Z6086,Z2742,Z2742⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4023 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1142 u88 88),(R Z4901 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z5621 u56 56) u120 120),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3021,(R Z6512 u92 92),Z3021,Z3021⟩⟩,⟨⟨Z298,Z4413,Z298,Z298⟩,⟨Z1383,(R (R Z5218 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2383 45),(R (R Z5749 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,Z6676,Z3209,Z3209⟩⟩,⟨⟨(R Z533 u12 12),Z4684,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1566 29),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2577 49),Z5954,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3456,(R (R Z7732 u64 64) u92 92),Z3456,Z3456⟩⟩,⟨⟨Z900,(R (R Z4818 u8 8) u103 103),Z900,Z900⟩,⟨Z1930,(R Z5482 u103 103),Z1930,Z1930⟩,⟨(R Z2786 u120 120),Z6150,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4164,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1198 u88 88),Z5093,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2240 u108 108),(R (R Z5659 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3042,(R Z6554 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R Z351 u103 103),(R Z4521 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1468 29),Z5245,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5772 u36 36),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3294,(R Z6708 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z554,Z4727,Z554,Z554⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5391 u20 20) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2649 u36 36) u56 56),Z5998,(R (R Z2649 u36 36) u56 56),(R (R Z2649 u36 36) u56 56)⟩,⟨Z3525,(R Z7841 u64 64),Z3525,Z3525⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4839 u8 8) u36 36),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1976 u98 98),(R (R Z5528 u56 56) u120 120),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2893,Z6214,Z2893,Z2893⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3800,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u83 Z969 83),(R Z4846 u8 8),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1987,Z5536,Z1987,Z1987⟩,⟨(R u113 Z2933 113),Z6224,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z179,Z4180,Z179,Z179⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z5100,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u44 Z2254 44),(R (R Z5676 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3047,(R Z6563 u98 98),Z3047,Z3047⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4540 u56 56) u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1485 93),Z5256,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2481 80),(R (R (R Z5783 u36 36) u56 56) u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3303,(R (R Z6847 u64 64) u98 98),Z3303,Z3303⟩⟩,⟨⟨(R u76 Z593 76),(R Z4754 u8 8),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5396 u20 20) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2654 u20 20) u36 36) u56 56),Z6012,(R (R (R Z2654 u20 20) u36 36) u56 56),(R (R (R Z2654 u20 20) u36 36) u56 56)⟩,⟨Z3555,(R Z7852 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4865 u8 8) u36 36),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5572,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2978,Z6286,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z226 65),(R Z4256 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1317,(R Z5154 u36 36),Z1317,Z1317⟩,⟨(R u109 Z2322 109),(R Z5714 u36 36),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3079,Z6596,Z3079,Z3079⟩⟩,⟨⟨Z455,(R Z4584 u36 36),Z455,Z455⟩,⟨(R u29 Z1501 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),(R Z5829 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R Z7271 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z714,(R Z4777 u8 8),Z714,Z714⟩,⟨(R Z1789 u36 36),(R Z5416 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2687 49),(R Z6058 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3984 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1107 24),(R (R (R Z4885 u8 8) u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z2139 44),Z5602,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2996,Z6384,Z2996,Z2996⟩⟩,⟨⟨Z285,(R Z4312 u20 20),Z285,Z285⟩,⟨(R Z1355 u92 92),Z5192,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2356 109),Z5736,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,Z6654,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z500 76),Z4652,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1534 93),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),(R (R Z5857 u56 56) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3390,Z7559,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4800 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R Z1869 u108 108),(R Z5454 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2769,(R Z6098 u64 64),Z2769,Z2769⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4036 u8 8) u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z5059,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2197 44),(R (R Z5643 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3028,(R Z6526 u92 92),Z3028,Z3028⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4455 u56 56) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u83 Z1404 83),Z5228,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u45 Z2395 45),(R Z5754 u36 36),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3242,Z6683,Z3242,Z3242⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4696 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1581 93),(R (R (R Z5374 u20 20) u36 36) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),Z5964,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,(R Z7761 u98 98),Z3464,Z3464⟩⟩,⟨⟨Z908,(R Z4825 u8 8),Z908,Z908⟩,⟨Z1943,(R (R Z5495 u56 56) u120 120),Z1943,Z1943⟩,⟨(R Z2810 u56 56),Z6178,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u83 Z979 83),(R Z4850 u8 8),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1994,(R Z5542 u36 36),Z1994,Z1994⟩,⟨Z2946,Z6238,Z2946,Z2946⟩⟩,⟨⟨Z183,Z4211,Z183,Z183⟩,⟨(R u29 Z1261 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2297 45),Z5690,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,(R (R Z6568 u64 64) u98 98),Z3051,Z3051⟩⟩,⟨⟨Z392,(R Z4553 u36 36),Z392,Z392⟩,⟨(R u93 Z1489 93),(R (R (R Z5273 u36 36) u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3313,Z6951,Z3313,Z3313⟩⟩,⟨⟨Z618,(R Z4759 u8 8),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5402 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,Z6020,Z2668,Z2668⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1065,(R Z4869 u8 8),Z1065,Z1065⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5581 u56 56) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2984,(R Z6360 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z244,(R Z4264 u20 20),Z244,Z244⟩,⟨Z1327,Z5163,Z1327,Z1327⟩,⟨(R u109 Z2326 109),Z5719,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u108 108),Z6608,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z476,Z4596,Z476,Z476⟩,⟨(R u29 Z1505 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3341,(R Z7376 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z746 u16 16),(R Z4783 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1811,(R (R Z5427 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2713 113),Z6066,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R Z3991 u8 8),Z88,Z88⟩,⟨Z1114,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1114,Z1114⟩,⟨(R u44 Z2151 44),Z5606,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3005,(R Z6398 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z291,(R (R Z4356 u56 56) u120 120),Z291,Z291⟩,⟨(R Z1359 u92 92),(R Z5202 u20 20),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2361 109),Z5741,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3196,Z6662,Z3196,Z3196⟩⟩,⟨⟨Z505,Z4663,Z505,Z505⟩,⟨Z1553,(R Z5347 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R (R Z5863 u56 56) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3424,(R Z7709 u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4805 u8 8) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1894,Z5462,Z1894,Z1894⟩,⟨Z2779,(R Z6126 u92 92),Z2779,Z2779⟩,Z3691⟩⟩,⟨⟨⟨Z141,(R Z4048 u8 8),Z141,Z141⟩,⟨(R u24 Z1157 24),(R Z5076 u20 20),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2229,(R (R Z5648 u56 56) u120 120),Z2229,Z2229⟩,⟨Z3032,(R Z6536 u98 98),Z3032,Z3032⟩⟩,⟨⟨Z332,Z4467,Z332,Z332⟩,⟨Z1417,Z5234,Z1417,Z1417⟩,⟨(R u109 Z2409 109),(R (R Z5761 u36 36) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3258,Z6690,Z3258,Z3258⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4713 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1591 93),(R (R Z5379 u20 20) u36 36),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),(R Z5986 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3489,Z7789,Z3489,Z3489⟩⟩,⟨⟨Z923,(R Z4829 u8 8),Z923,Z923⟩,⟨Z1964,(R (R Z5503 u56 56) u120 120),Z1964,Z1964⟩,⟨Z2831,(R Z6196 u98 98),Z2831,Z2831⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u83 (R Z984 u81 81) 83),(R Z4856 u8 8),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z2001,(R Z5549 u36 36),Z2001,Z2001⟩,⟨Z2959,Z6260,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z187 76),Z4228,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1287 93),Z5141,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2314 109),(R (R Z5702 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3056,Z6580,Z3056,Z3056⟩⟩,⟨⟨Z406,(R Z4564 u36 36),Z406,Z406⟩,⟨(R u93 Z1493 93),(R Z5291 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),(R (R Z5807 u56 56) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3317,Z7029,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4765 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1734 u36 36),(R Z5407 u20 20),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2675 u120 120),(R Z6028 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R Z4875 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2115 109),(R Z5588 u36 36),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2988,Z6368,Z2988,Z2988⟩⟩,⟨⟨Z265,(R (R Z4284 u20 20) u103 103),Z265,Z265⟩,⟨Z1332,Z5176,Z1332,Z1332⟩,⟨(R u45 Z2332 45),(R Z5725 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6616,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z486 76),Z4620,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1509 29),(R Z5314 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,(R (R Z5843 u56 56) u120 120),Z2522,Z2522⟩,⟨Z3355,(R Z7523 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4789 u8 8) u20 20) u36 36),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1850,Z5436,Z1850,Z1850⟩,⟨(R u113 Z2726 113),Z6080,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4012 u8 8) u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1139,(R (R (R Z4898 u8 8) u56 56) u120 120),Z1139,Z1139⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5611 u36 36),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3017,(R Z6498 u92 92),Z3017,Z3017⟩⟩,⟨⟨Z295,Z4401,Z295,Z295⟩,⟨Z1376,Z5213,Z1376,Z1376⟩,⟨(R u109 Z2365 109),Z5746,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3206,(R Z6670 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z525,(R (R Z4677 u56 56) u120 120),Z525,Z525⟩,⟨(R u29 Z1557 29),(R Z5351 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),(R (R Z5870 u56 56) u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,(R (R Z7726 u64 64) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4811 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1920 u103 103),(R Z5473 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2783 u120 120),Z6138,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3730⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4144,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1190,(R Z5085 u20 20),Z1190,Z1190⟩,⟨(R Z2237 u108 108),Z5656,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3037,(R Z6548 u98 98),Z3037,Z3037⟩⟩,⟨⟨(R Z348 u103 103),Z4505,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5240,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2424 109),(R Z5768 u36 36),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,Z6702,Z3263,Z3263⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4719 u56 56) u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1595 93),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z5992 u98 98),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3496,(R Z7811 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z927,(R Z4836 u8 8),Z927,Z927⟩,⟨(R Z1973 u98 98),(R (R Z5517 u56 56) u120 120),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6204,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u83 Z1018 83),(R (R (R Z4860 u8 8) u36 36) u103 103),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z5562 u56 56) u103 103) u120 120),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨Z2970,Z6272,Z2970,Z2970⟩⟩,⟨⟨(R u1 Z206 1),Z4244,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1304 u81 81),Z5146,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2318 109),(R (R Z5709 u36 36) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3066 44),Z6588,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4573 u36 36) u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),Z5296,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3321,Z7165,Z3321,Z3321⟩⟩,⟨⟨(R Z693 u16 16),(R Z4773 u8 8),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1765,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1765,Z1765⟩,⟨(R Z2679 u120 120),Z6038,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1096 24),(R (R Z4880 u8 8) u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z2128 109),Z5597,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2992,Z6372,Z2992,Z2992⟩⟩,⟨⟨Z277,(R Z4296 u20 20),Z277,Z277⟩,⟨Z1351,(R (R Z5187 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u45 Z2336 45),(R Z5731 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6624,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4640 u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1530 93),(R Z5320 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2526 49),(R (R Z5849 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,Z7542,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5444 u36 36),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2754,Z6088,Z2754,Z2754⟩,Z3649⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z4024 u8 8),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R Z1143 u88 88),(R Z4902 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2187 u98 98),(R (R (R Z5628 u56 56) u103 103) u120 120),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3022,(R Z6514 u92 92),Z3022,Z3022⟩⟩,⟨⟨Z299,Z4423,Z299,Z299⟩,⟨(R u83 Z1400 83),Z5219,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u45 Z2384 45),Z5750,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3211,Z6678,Z3211,Z3211⟩⟩,⟨⟨(R Z534 u12 12),Z4688,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1567 29),(R Z5361 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),Z5956,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3458,(R (R Z7740 u64 64) u98 98),Z3458,Z3458⟩⟩,⟨⟨Z901,(R Z4819 u8 8),Z901,Z901⟩,⟨Z1936,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1936,Z1936⟩,⟨Z2787,Z6154,Z2787,Z2787⟩,Z3737⟩⟩,⟨⟨⟨Z174,Z4168,Z174,Z174⟩,⟨(R u24 Z1203 24),Z5095,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2241,Z5660,Z2241,Z2241⟩,⟨Z3043,(R Z6556 u98 98),Z3043,Z3043⟩⟩,⟨⟨(R Z352 u103 103),(R Z4523 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1469 29),Z5246,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u80 Z2470 80),(R (R (R Z5775 u36 36) u56 56) u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3296,(R Z6710 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z555,Z4729,Z555,Z555⟩,⟨(R u80 Z1642 80),(R (R Z5392 u20 20) u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2650 u20 20) u56 56),Z6000,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3545,(R Z7842 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R Z933 u81 81),(R Z4840 u8 8),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1980,(R Z5532 u36 36),Z1980,Z1980⟩,⟨(R u49 Z2895 49),Z6216,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32907 ok32907)
